//! Verifies one SLH-DSA-128B signature per instruction.
//!
//! Instruction data: `set (1) ∥ len(ctx) (1) ∥ ctx ∥ public key (32) ∥ message (32) ∥ signature`.
//! With one account, the signature is that account's data and the instruction data ends after the message.
//! Set byte 0 selects `B34_37C`, 1 selects `B32_37`; any other value is invalid instruction data.
#![cfg_attr(target_os = "solana", no_std)]

use pinocchio::{
    entrypoint::lazy::{InstructionContext, MaybeAccount},
    error::ProgramError,
    ProgramResult,
};
use slh_dsa_fv::{sets::*, verify};

#[cfg(target_os = "solana")]
mod entry {
    pinocchio::lazy_program_entrypoint!(super::process);
    pinocchio::no_allocator!();
    pinocchio::nostd_panic_handler!();
}

const INVALID_SIGNATURE: u32 = 1;

#[inline(never)]
fn verify_b34_37c(pk_msg: &[u8; 64], ctx: &[u8], sig: &[u8]) -> bool {
    let pk: &[u8; 32] = pk_msg[..32].try_into().unwrap();
    verify(&B34_37C, pk, ctx, &pk_msg[32..], sig)
}

#[inline(never)]
fn verify_b32_37(pk_msg: &[u8; 64], ctx: &[u8], sig: &[u8]) -> bool {
    let pk: &[u8; 32] = pk_msg[..32].try_into().unwrap();
    verify(&B32_37, pk, ctx, &pk_msg[32..], sig)
}

#[inline(always)]
fn dispatch(set: u8, pk_msg: &[u8; 64], ctx: &[u8], sig: &[u8]) -> ProgramResult {
    let ok = match set {
        0 => verify_b34_37c(pk_msg, ctx, sig),
        1 => verify_b32_37(pk_msg, ctx, sig),
        _ => return Err(ProgramError::InvalidInstructionData),
    };
    if ok {
        Ok(())
    } else {
        Err(ProgramError::Custom(INVALID_SIGNATURE))
    }
}

#[cold]
#[inline(never)]
fn process_staged(mut context: InstructionContext) -> ProgramResult {
    if context.remaining() != 1 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let account = match context.next_account()? {
        MaybeAccount::Account(account) => account,
        MaybeAccount::Duplicated(_) => return Err(ProgramError::InvalidInstructionData),
    };
    let data = context.instruction_data()?;
    if data.len() < 66 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let head = 66 + data[1] as usize;
    if data.len() != head {
        return Err(ProgramError::InvalidInstructionData);
    }
    let ctx = &data[2..head - 64];
    let pk_msg: &[u8; 64] = data[head - 64..head].try_into().unwrap();
    let staged = account.try_borrow()?;
    dispatch(data[0], pk_msg, ctx, &staged)
}

pub fn process(context: InstructionContext) -> ProgramResult {
    if context.remaining() != 0 {
        return process_staged(context);
    }
    let data = context.instruction_data()?;
    if data.len() < 66 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let head = 66 + data[1] as usize;
    if data.len() < head {
        return Err(ProgramError::InvalidInstructionData);
    }
    let ctx = &data[2..head - 64];
    let pk_msg: &[u8; 64] = data[head - 64..head].try_into().unwrap();
    dispatch(data[0], pk_msg, ctx, &data[head..])
}
