//! Verifies one B-SLH-DSA-128 signature per instruction.
//!
//! Instruction data: `len(ctx) (1) ∥ ctx ∥ public key (32) ∥ message (32) ∥ signature`.
//! With one account, the signature is that account's data and the instruction data ends after the message.
#![cfg_attr(target_os = "solana", no_std)]

use pinocchio::{
    entrypoint::lazy::{InstructionContext, MaybeAccount},
    error::ProgramError,
    ProgramResult,
};
use b_slh_dsa_128::{sets::B_SLH_DSA_128, verify};

#[cfg(target_os = "solana")]
mod entry {
    pinocchio::lazy_program_entrypoint!(super::process);
    pinocchio::no_allocator!();
    pinocchio::nostd_panic_handler!();
}

const INVALID_SIGNATURE: u32 = 1;

#[inline(never)]
fn verify_set(pk_msg: &[u8; 64], ctx: &[u8], sig: &[u8]) -> bool {
    let pk: &[u8; 32] = pk_msg[..32].try_into().unwrap();
    verify(&B_SLH_DSA_128, pk, ctx, &pk_msg[32..], sig)
}

#[inline(always)]
fn dispatch(pk_msg: &[u8; 64], ctx: &[u8], sig: &[u8]) -> ProgramResult {
    if verify_set(pk_msg, ctx, sig) {
        Ok(())
    } else {
        Err(ProgramError::Custom(INVALID_SIGNATURE))
    }
}

pub fn process(mut context: InstructionContext) -> ProgramResult {
    let account = match context.remaining() {
        0 => None,
        1 => match context.next_account()? {
            MaybeAccount::Account(account) => Some(account),
            MaybeAccount::Duplicated(_) => return Err(ProgramError::InvalidInstructionData),
        },
        _ => return Err(ProgramError::InvalidInstructionData),
    };
    let data = context.instruction_data()?;
    if data.len() < 65 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let head = 65 + data[0] as usize;
    if data.len() < head || (account.is_some() && data.len() != head) {
        return Err(ProgramError::InvalidInstructionData);
    }
    let ctx = &data[1..head - 64];
    let pk_msg: &[u8; 64] = data[head - 64..head].try_into().unwrap();
    match account {
        Some(account) => dispatch(pk_msg, ctx, &account.try_borrow()?),
        None => dispatch(pk_msg, ctx, &data[head..]),
    }
}
