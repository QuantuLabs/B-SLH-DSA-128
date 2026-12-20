//! Example wallet: moves SOL, SPL Token or Token-2022 tokens out of a PDA on one B-SLH-DSA-128 signature, in one
//! transaction.
//!
//! State, the PDA of `"wallet" ∥ set ∥ public key`, 42 bytes: public key (32) ∥ set (1) ∥ bump (1) ∥ nonce (u64 LE).
//! Set byte 0 is `B_SLH_DSA_128` and 1 is `B32_37`, as in the verify program.
//!
//! Instruction data starts with a tag:
//! - 0 `init`: set ∥ public key. Accounts: payer (signer, writable), state (writable), System program.
//! - 1 SOL: amount (u64 LE) ∥ memo ∥ signature. Accounts: state (writable), destination (writable).
//! - 2 `Transfer`: amount ∥ memo ∥ signature. Accounts: state (writable), source (writable), destination (writable),
//!   token program.
//! - 3 `TransferChecked`: amount ∥ decimals ∥ memo ∥ signature. Accounts: state (writable), source (writable), mint,
//!   destination (writable), token program.
//! - 4 Token-2022 `TransferCheckedWithFee`: amount ∥ decimals ∥ fee (u64 LE) ∥ memo ∥ signature. Accounts as for 3.
//!
//! The token program is SPL Token or Token-2022. The memo may be empty. When it is not, the next account is the SPL Memo
//! program, which receives the memo just before the transfer, as Token-2022 requires for a destination that requires
//! incoming memos. The accounts after these go to the token program after the authority, never as signers: a
//! transfer-hook program and the accounts it reads. The state goes to the token program only as the authority,
//! read-only.
//!
//! The signature ends the instruction data. Under the context `CONTEXT` and the set recorded in the state, it is over
//! the 32-byte message `SHA-256(DOMAIN ∥ program id ∥ state ∥ nonce ∥ tag ∥ source ∥ destination ∥ [token program] ∥
//! [mint] ∥ amount ∥ [decimals] ∥ [fee] ∥ memo)`, the source of a SOL transfer being the state. A success increments
//! the nonce.
#![cfg_attr(target_os = "solana", no_std)]

use pinocchio::{
    cpi::{invoke, invoke_signed_with_bounds, Seed, Signer},
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    sysvars::{rent::Rent, Sysvar},
    AccountView, Address, ProgramResult,
};
use pinocchio_system::instructions::{Allocate, Assign, Transfer as Pay};
pub use b_slh_dsa_128::sets::ALL as SETS;
use b_slh_dsa_128::verify;
use solana_sha256_hasher::hashv;

#[cfg(target_os = "solana")]
mod entry {
    pinocchio::program_entrypoint!(super::process, { super::MAX_ACCOUNTS });
    pinocchio::nostd_panic_handler!();
}
pinocchio::no_allocator!();

pub const DOMAIN: &[u8] = b"b-slh-dsa-128 token-transfer sample";
/// Signing context of every request.
pub const CONTEXT: &[u8] = b"token-transfer sample";
pub const SEED: &[u8] = b"wallet";
pub const STATE_LEN: usize = 42;
/// Custom error of a refused request, a code that neither token program uses.
pub const INVALID_SIGNATURE: u32 = 0x10000;
pub const TOKEN: Address = pinocchio_token::ID;
pub const TOKEN_2022: Address = Address::from_str_const("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
pub const MEMO: Address = Address::from_str_const("MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr");
/// Accounts read from an instruction; more are ignored.
pub const MAX_ACCOUNTS: usize = 10;
const SIGNATURE_LEN: [usize; 2] = [SETS[0].1.signature_len(), SETS[1].1.signature_len()];

pub fn process(program_id: &Address, accounts: &[AccountView], data: &[u8]) -> ProgramResult {
    match data.split_first() {
        Some((0, rest)) => init(program_id, accounts, rest),
        Some((&tag, rest)) if tag <= 4 => transfer(program_id, accounts, tag, rest),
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
    let (state, source, mint, destination, token, rest) = match (tag, accounts) {
        (1, [state, destination, rest @ ..]) => (state, state, None, destination, None, rest),
        (2, [state, source, destination, token, rest @ ..]) => (state, source, None, destination, Some(token), rest),
        (3 | 4, [state, source, mint, destination, token, rest @ ..]) => {
            (state, source, Some(mint), destination, Some(token), rest)
        }
        _ => return Err(ProgramError::NotEnoughAccountKeys),
    };
    if token.is_some_and(|t| t.address() != &TOKEN && t.address() != &TOKEN_2022) {
        return Err(ProgramError::IncorrectProgramId);
    }
    if !state.owned_by(program_id) || state.data_len() != STATE_LEN {
        return Err(ProgramError::InvalidAccountData);
    }
    let mut st = state.try_borrow_mut()?;
    let pk: [u8; 32] = st[..32].try_into().unwrap();
    let (set, bump) = (st[32], st[33]);
    let nonce = u64::from_le_bytes(st[34..42].try_into().unwrap());
    let fixed = [8, 8, 9, 17][tag as usize - 1];
    let sig_len = *SIGNATURE_LEN.get(set as usize).ok_or(ProgramError::InvalidAccountData)?;
    let signed = data.len().checked_sub(sig_len).filter(|n| *n >= fixed).ok_or(ProgramError::InvalidInstructionData)?;
    let (signed, sig) = data.split_at(signed);
    let (fields, memo) = signed.split_at(fixed);
    let amount = u64::from_le_bytes(fields[..8].try_into().unwrap());
    let extra = match rest {
        _ if memo.is_empty() => rest,
        [memo_program, extra @ ..] if memo_program.address() == &MEMO => extra,
        _ => return Err(ProgramError::IncorrectProgramId),
    };
    let (nonce_le, tag_byte) = (nonce.to_le_bytes(), [tag]);
    let mut parts = [
        DOMAIN,
        program_id.as_ref(),
        state.address().as_ref(),
        &nonce_le,
        &tag_byte,
        source.address().as_ref(),
        destination.address().as_ref(),
        signed,
        signed,
        signed,
    ];
    let mut n = 7;
    for a in [token, mint].into_iter().flatten() {
        parts[n] = a.address().as_ref();
        n += 1;
    }
    let message = hashv(&parts[..n + 1]).to_bytes();
    if !verify_recorded(set, &pk, &message, sig)? {
        return Err(ProgramError::Custom(INVALID_SIGNATURE));
    }
    st[34..42].copy_from_slice(&nonce.checked_add(1).ok_or(ProgramError::ArithmeticOverflow)?.to_le_bytes());
    drop(st);

    if !memo.is_empty() {
        invoke::<0>(&InstructionView { program_id: &MEMO, accounts: &[], data: memo }, &[])?;
    }
    let Some(token) = token else {
        let left = state.lamports().checked_sub(amount).filter(|l| *l > 0).ok_or(ProgramError::InsufficientFunds)?;
        state.set_lamports(left);
        destination.set_lamports(destination.lamports().checked_add(amount).ok_or(ProgramError::ArithmeticOverflow)?);
        return Ok(());
    };
    let (op, op_len) = match tag {
        2 => ([3, 0], 1),
        3 => ([12, 0], 1),
        _ => ([26, 1], 2),
    };
    // The operation, then the fields and the bytes after them, of which the token program gets the first `fixed`.
    let mut ix_data = [0; 19];
    ix_data[..2].copy_from_slice(&op);
    ix_data[op_len..][..17].copy_from_slice(&data[..17]);
    let head: &[&AccountView] = match mint {
        Some(mint) => &[source, mint, destination],
        None => &[source, destination],
    };
    let count = head.len() + 1 + extra.len();
    if count > MAX_ACCOUNTS {
        return Err(ProgramError::InvalidArgument);
    }
    let mut views = [state; MAX_ACCOUNTS];
    let mut metas = [const { InstructionAccount::readonly(&TOKEN) }; MAX_ACCOUNTS];
    for (i, &a) in head.iter().enumerate() {
        if a == state {
            return Err(ProgramError::InvalidArgument);
        }
        (views[i], metas[i]) = (a, InstructionAccount::new(a.address(), mint.is_none() || i != 1, false));
    }
    metas[head.len()] = InstructionAccount::readonly_signer(state.address());
    for (i, a) in extra.iter().enumerate() {
        if a == state {
            return Err(ProgramError::InvalidArgument);
        }
        let i = head.len() + 1 + i;
        (views[i], metas[i]) = (a, InstructionAccount::new(a.address(), a.is_writable(), false));
    }
    let ix = InstructionView { program_id: token.address(), accounts: &metas[..count], data: &ix_data[..op_len + fixed] };
    let (set_seed, bump_seed) = ([set], [bump]);
    let seeds = [Seed::from(SEED), Seed::from(&set_seed), Seed::from(&pk), Seed::from(&bump_seed)];
    invoke_signed_with_bounds::<MAX_ACCOUNTS>(&ix, &views[..count], &[Signer::from(&seeds)])
}

#[inline(never)]
fn verify_set<const I: usize>(pk: &[u8; 32], msg: &[u8; 32], sig: &[u8]) -> bool {
    verify(SETS[I].1, pk, CONTEXT, msg, sig)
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
