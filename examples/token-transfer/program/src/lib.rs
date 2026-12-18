//! Sample wallet: moves SOL or SPL tokens out of a PDA on a B-SLH-DSA-128 signature, in one transaction.
//!
//! State, the PDA of `"wallet" ∥ set ∥ public key`, 42 bytes: public key (32) ∥ set (1) ∥ bump (1) ∥ nonce (u64 LE).
//!
//! Instruction data starts with a tag:
//! - 0 `init`: set ∥ public key. Accounts: payer (signer, writable), state (writable), System program.
//! - 1, 4, 7, SOL: amount (u64 LE) ∥ signature. Accounts: state (writable), destination (writable).
//! - 2, 5, 8, SPL Token `Transfer`: amount ∥ signature. Accounts: state (writable), source (writable),
//!   destination (writable), Token program.
//! - 3, 6, 9, SPL Token `TransferChecked`: amount ∥ decimals ∥ signature. Accounts: state (writable), source
//!   (writable), mint, destination (writable), Token program.
//!
//! Tags 1 to 3 verify the signature in this program. Tags 4 to 6 call the verify program `VERIFIER` (one more
//! account: that program). Tags 7 to 9 carry no signature and require, just before them in the transaction,
//! a `VERIFIER` instruction for the same set, key and message (one more account: the instructions sysvar).
//!
//! The signature, under an empty context, is over the 32-byte message
//! `SHA-256(DOMAIN ∥ program id ∥ state ∥ nonce ∥ tag ∥ source ∥ destination ∥ [mint] ∥ amount ∥ [decimals])`,
//! the source of a SOL transfer being the state. A success increments the nonce.
#![cfg_attr(target_os = "solana", no_std)]

use pinocchio::{
    cpi::{invoke, Seed, Signer},
    error::ProgramError,
    instruction::InstructionView,
    sysvars::{instructions::Instructions, rent::Rent, Sysvar},
    AccountView, Address, ProgramResult,
};
use pinocchio_system::instructions::{Allocate, Assign, Transfer as Pay};
use pinocchio_token::instructions::{Transfer, TransferChecked};
use slh_dsa_fv::{sets::B34_37C, verify, Params};
use solana_sha256_hasher::hashv;

#[cfg(target_os = "solana")]
mod entry {
    pinocchio::program_entrypoint!(super::process, 8);
    pinocchio::nostd_panic_handler!();
}
pinocchio::no_allocator!();

pub const DOMAIN: &[u8] = b"slh-dsa-fv token-transfer sample";
pub const SEED: &[u8] = b"wallet";
pub const STATE_LEN: usize = 42;
pub const INVALID_SIGNATURE: u32 = 1;
/// The verify program of `program/`.
pub const VERIFIER: Address = Address::new_from_array([0x5f; 32]);

pub const COMPACT: Params = Params {
    layers: 2,
    tree_heights: [13, 23],
    tree_quat: [0, 0],
    fors_trees: 7,
    fors_height: 16,
    fors_quat: 0,
    zero_bits: 20,
    wots_bits: 4,
    wots_chains: 32,
    wots_steps: 136,
};
const _: () = assert!(B34_37C.signature_len() == 3692 && COMPACT.is_valid() && COMPACT.signature_len() == 3532);
const _: () = assert!(COMPACT.hash_calls() == 424);

/// Parameter sets by state set byte.
pub const SETS: [(&str, &Params); 2] = [("B34_37C", &B34_37C), ("COMPACT", &COMPACT)];
/// Set byte of `VERIFIER` for each set; `VERIFIER` has no compact set.
pub const VERIFIER_SET: [Option<u8>; 2] = [Some(7), None];
/// Largest `VERIFIER` instruction this program builds.
const CALL: usize = 4096;

pub fn process(program_id: &Address, accounts: &[AccountView], data: &[u8]) -> ProgramResult {
    match data.split_first() {
        Some((0, rest)) => init(program_id, accounts, rest),
        Some((&tag, rest)) if tag <= 9 => transfer(program_id, accounts, tag, rest),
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
    let (kind, path) = ((tag - 1) % 3, (tag - 1) / 3);
    let head = if kind == 2 { 9 } else { 8 };
    if data.len() < head {
        return Err(ProgramError::InvalidInstructionData);
    }
    let (fields, sig) = data.split_at(head);
    let amount = u64::from_le_bytes(fields[..8].try_into().unwrap());
    let n = [2, 4, 5][kind as usize];
    if accounts.len() != n + (path > 0) as usize {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let state = &accounts[0];
    let (source, mint, destination) = match kind {
        0 => (state, None, &accounts[1]),
        1 => (&accounts[1], None, &accounts[2]),
        _ => (&accounts[1], Some(&accounts[2]), &accounts[3]),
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
    let ok = match path {
        0 => verify_here(set, &pk, &message, sig),
        1 => {
            verify_by_call(set, &pk, &message, sig)?;
            true
        }
        _ => sig.is_empty() && verify_before(set, &pk, &message, &accounts[n])?,
    };
    if !ok {
        return Err(ProgramError::Custom(INVALID_SIGNATURE));
    }
    st[34..42].copy_from_slice(&nonce.checked_add(1).ok_or(ProgramError::ArithmeticOverflow)?.to_le_bytes());
    drop(st);

    let (set_seed, bump_seed) = ([set], [bump]);
    let seeds = [Seed::from(SEED), Seed::from(&set_seed), Seed::from(&pk), Seed::from(&bump_seed)];
    let signer = [Signer::from(&seeds)];
    match mint {
        _ if kind == 0 => {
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
fn verify_b34_37c(pk: &[u8; 32], msg: &[u8; 32], sig: &[u8]) -> bool {
    verify(&B34_37C, pk, &[], msg, sig)
}

#[inline(never)]
fn verify_compact(pk: &[u8; 32], msg: &[u8; 32], sig: &[u8]) -> bool {
    verify(&COMPACT, pk, &[], msg, sig)
}

fn verify_here(set: u8, pk: &[u8; 32], msg: &[u8; 32], sig: &[u8]) -> bool {
    #[cfg(all(feature = "measure", target_os = "solana"))]
    // SAFETY: the syscall takes no arguments.
    unsafe {
        pinocchio::syscalls::sol_log_compute_units_()
    };
    let ok = match set {
        0 => verify_b34_37c(pk, msg, sig),
        _ => verify_compact(pk, msg, sig),
    };
    #[cfg(all(feature = "measure", target_os = "solana"))]
    // SAFETY: the syscall takes no arguments.
    unsafe {
        pinocchio::syscalls::sol_log_compute_units_()
    };
    ok
}

fn verify_by_call(set: u8, pk: &[u8; 32], msg: &[u8; 32], sig: &[u8]) -> ProgramResult {
    let id = VERIFIER_SET[set as usize].ok_or(ProgramError::InvalidAccountData)?;
    let len = 66 + sig.len();
    if len > CALL {
        return Err(ProgramError::InvalidInstructionData);
    }
    // SAFETY: the program has no allocator and takes the heap once per instruction, here.
    let buf = unsafe { allocate_unchecked::<[u8; CALL]>(0) };
    buf[0] = id;
    buf[1] = 0;
    buf[2..34].copy_from_slice(pk);
    buf[34..66].copy_from_slice(msg);
    buf[66..len].copy_from_slice(sig);
    invoke::<0>(&InstructionView { program_id: &VERIFIER, accounts: &[], data: &buf[..len] }, &[])
}

fn verify_before(set: u8, pk: &[u8; 32], msg: &[u8; 32], sysvar: &AccountView) -> Result<bool, ProgramError> {
    let id = VERIFIER_SET[set as usize].ok_or(ProgramError::InvalidAccountData)?;
    let instructions = Instructions::try_from(sysvar)?;
    let Ok(prev) = instructions.get_instruction_relative(-1) else {
        return Ok(false);
    };
    let d = prev.get_instruction_data();
    Ok(prev.get_program_id() == &VERIFIER
        && d.len() > 66
        && d[0] == id
        && d[1] == 0
        && d[2..34] == pk[..]
        && d[34..66] == msg[..])
}
