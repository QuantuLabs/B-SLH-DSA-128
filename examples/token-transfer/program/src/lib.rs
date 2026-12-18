//! Example wallet: moves SOL or SPL tokens out of a PDA on one B-SLH-DSA-128 signature, in one transaction.
//!
//! State, the PDA of `"wallet" ∥ set ∥ public key`, 42 bytes: public key (32) ∥ set (1) ∥ bump (1) ∥ nonce (u64 LE).
//! Set byte 0 is `B34_37C` and 1 is `B32_37`, as in the verify program.
//!
//! Instruction data starts with a tag:
//! - 0 `init`: set ∥ public key. Accounts: payer (signer, writable), state (writable), System program.
//! - 1 SOL: amount (u64 LE) ∥ signature. Accounts: state (writable), destination (writable).
//! - 2 SPL Token `Transfer`: amount ∥ signature. Accounts: state (writable), source (writable),
//!   destination (writable), Token program.
//! - 3 SPL Token `TransferChecked`: amount ∥ decimals ∥ signature. Accounts: state (writable), source
//!   (writable), mint, destination (writable), Token program.
//!
//! The signature, under an empty context and the set recorded in the state, is over the 32-byte message
//! `SHA-256(DOMAIN ∥ program id ∥ state ∥ nonce ∥ tag ∥ source ∥ destination ∥ [mint] ∥ amount ∥ [decimals])`,
//! the source of a SOL transfer being the state. A success increments the nonce.
#![cfg_attr(target_os = "solana", no_std)]

use pinocchio::{
    cpi::{Seed, Signer},
    error::ProgramError,
    sysvars::{rent::Rent, Sysvar},
    AccountView, Address, ProgramResult,
};
use pinocchio_system::instructions::{Allocate, Assign, Transfer as Pay};
use pinocchio_token::instructions::{Transfer, TransferChecked};
pub use slh_dsa_fv::sets::ALL as SETS;
use slh_dsa_fv::verify;
use solana_sha256_hasher::hashv;

#[cfg(target_os = "solana")]
mod entry {
    pinocchio::program_entrypoint!(super::process, 5);
    pinocchio::nostd_panic_handler!();
}
pinocchio::no_allocator!();

pub const DOMAIN: &[u8] = b"slh-dsa-fv token-transfer sample";
pub const SEED: &[u8] = b"wallet";
pub const STATE_LEN: usize = 42;
pub const INVALID_SIGNATURE: u32 = 1;

pub fn process(program_id: &Address, accounts: &[AccountView], data: &[u8]) -> ProgramResult {
    match data.split_first() {
        Some((0, rest)) => init(program_id, accounts, rest),
        Some((&tag, rest)) if tag <= 3 => transfer(program_id, accounts, tag, rest),
        _ => Err(ProgramError::InvalidInstructionData),
    }
}

fn init(program_id: &Address, accounts: &[AccountView], data: &[u8]) -> ProgramResult {
    let [payer, state, _system] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let (set, pk) = match data {
        [set, pk @ ..] if pk.len() == 32 && (*set as usize) < SETS.len() => (*set, pk),
        _ => return Err(ProgramError::InvalidInstructionData),
    };
    let (address, bump) = Address::find_program_address(&[SEED, &[set], pk], program_id);
    if state.address() != &address {
        return Err(ProgramError::InvalidSeeds);
    }
    let need = Rent::get()?.try_minimum_balance(STATE_LEN)?;
    if state.lamports() < need {
        Pay { from: payer, to: state, lamports: need - state.lamports() }.invoke()?;
    }
    let (set_seed, bump_seed) = ([set], [bump]);
    let seeds = [Seed::from(SEED), Seed::from(&set_seed), Seed::from(pk), Seed::from(&bump_seed)];
    Allocate { account: state, space: STATE_LEN as u64 }.invoke_signed(&[Signer::from(&seeds)])?;
    Assign { account: state, owner: program_id }.invoke_signed(&[Signer::from(&seeds)])?;
    let mut d = state.try_borrow_mut()?;
    d[..32].copy_from_slice(pk);
    d[32] = set;
    d[33] = bump;
    Ok(())
}

fn transfer(program_id: &Address, accounts: &[AccountView], tag: u8, data: &[u8]) -> ProgramResult {
    let head = if tag == 3 { 9 } else { 8 };
    if data.len() < head {
        return Err(ProgramError::InvalidInstructionData);
    }
    let (fields, sig) = data.split_at(head);
    let amount = u64::from_le_bytes(fields[..8].try_into().unwrap());
    let (state, source, mint, destination) = match (tag, accounts) {
        (1, [state, destination]) => (state, state, None, destination),
        (2, [state, source, destination, _token]) => (state, source, None, destination),
        (3, [state, source, mint, destination, _token]) => (state, source, Some(mint), destination),
        _ => return Err(ProgramError::NotEnoughAccountKeys),
    };
    if !state.owned_by(program_id) || state.data_len() != STATE_LEN {
        return Err(ProgramError::InvalidAccountData);
    }
    let mut st = state.try_borrow_mut()?;
    let pk: [u8; 32] = st[..32].try_into().unwrap();
    let (set, bump) = (st[32], st[33]);
    let nonce = u64::from_le_bytes(st[34..42].try_into().unwrap());
    let (nonce_le, tag_byte) = (nonce.to_le_bytes(), [tag]);
    let parts = [
        DOMAIN,
        program_id.as_ref(),
        state.address().as_ref(),
        &nonce_le,
        &tag_byte,
        source.address().as_ref(),
        destination.address().as_ref(),
        mint.map_or(fields, |m| m.address().as_ref()),
        fields,
    ];
    let message = hashv(&parts[..if mint.is_some() { 9 } else { 8 }]).to_bytes();
    if !verify_recorded(set, &pk, &message, sig)? {
        return Err(ProgramError::Custom(INVALID_SIGNATURE));
    }
    st[34..42].copy_from_slice(&nonce.checked_add(1).ok_or(ProgramError::ArithmeticOverflow)?.to_le_bytes());
    drop(st);

    let (set_seed, bump_seed) = ([set], [bump]);
    let seeds = [Seed::from(SEED), Seed::from(&set_seed), Seed::from(&pk), Seed::from(&bump_seed)];
    let signer = [Signer::from(&seeds)];
    match mint {
        _ if tag == 1 => {
            let left = state.lamports().checked_sub(amount).filter(|l| *l > 0).ok_or(ProgramError::InsufficientFunds)?;
            state.set_lamports(left);
            destination.set_lamports(destination.lamports().checked_add(amount).ok_or(ProgramError::ArithmeticOverflow)?);
            Ok(())
        }
        None => Transfer { from: source, to: destination, authority: state, amount }.invoke_signed(&signer),
        Some(mint) => {
            TransferChecked { from: source, mint, to: destination, authority: state, amount, decimals: fields[8] }
                .invoke_signed(&signer)
        }
    }
}

#[inline(never)]
fn verify_set<const I: usize>(pk: &[u8; 32], msg: &[u8; 32], sig: &[u8]) -> bool {
    verify(SETS[I].1, pk, &[], msg, sig)
}

/// Verifies under the set recorded with the key.
fn verify_recorded(set: u8, pk: &[u8; 32], msg: &[u8; 32], sig: &[u8]) -> Result<bool, ProgramError> {
    #[cfg(all(feature = "measure", target_os = "solana"))]
    // SAFETY: the syscall takes no arguments.
    unsafe {
        pinocchio::syscalls::sol_log_compute_units_()
    };
    let ok = match set {
        0 => verify_set::<0>(pk, msg, sig),
        1 => verify_set::<1>(pk, msg, sig),
        _ => return Err(ProgramError::InvalidAccountData),
    };
    #[cfg(all(feature = "measure", target_os = "solana"))]
    // SAFETY: the syscall takes no arguments.
    unsafe {
        pinocchio::syscalls::sol_log_compute_units_()
    };
    Ok(ok)
}
