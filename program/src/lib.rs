//! Verifies one SLH-DSA-128B signature per instruction.
//!
//! Instruction data: `set (1) ∥ len(ctx) (1) ∥ ctx ∥ public key (32) ∥ message (32) ∥ signature`.
//! With one account, the signature is that account's data and the instruction data ends after the message.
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
fn verify_b24_a(pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    verify(&B24_A, pk, ctx, msg, sig)
}

#[inline(never)]
fn verify_b28_a(pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    verify(&B28_A, pk, ctx, msg, sig)
}

#[inline(never)]
fn verify_b32_d1(pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    verify(&B32_D1, pk, ctx, msg, sig)
}

#[inline(never)]
fn verify_b32_a(pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    verify(&B32_A, pk, ctx, msg, sig)
}

#[inline(never)]
fn verify_b32_f(pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    verify(&B32_F, pk, ctx, msg, sig)
}

#[inline(never)]
fn verify_b34_37a(pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    verify(&B34_37A, pk, ctx, msg, sig)
}

#[inline(never)]
fn verify_b34_37b(pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    verify(&B34_37B, pk, ctx, msg, sig)
}

#[inline(never)]
fn verify_b34_37c(pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    verify(&B34_37C, pk, ctx, msg, sig)
}

#[inline(never)]
fn verify_b34_35(pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    verify(&B34_35, pk, ctx, msg, sig)
}

#[inline(never)]
fn verify_b34_33(pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    verify(&B34_33, pk, ctx, msg, sig)
}

#[inline(never)]
fn verify_b32_37(pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    verify(&B32_37, pk, ctx, msg, sig)
}

#[inline(never)]
fn verify_b32_35(pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    verify(&B32_35, pk, ctx, msg, sig)
}

#[inline(never)]
fn verify_b32_33(pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    verify(&B32_33, pk, ctx, msg, sig)
}

#[inline(never)]
fn verify_b34_37d(pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    verify(&B34_37D, pk, ctx, msg, sig)
}

#[inline(never)]
fn verify_b34_37e(pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    verify(&B34_37E, pk, ctx, msg, sig)
}

#[inline(never)]
fn verify_b34_35b(pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    verify(&B34_35B, pk, ctx, msg, sig)
}

#[inline(never)]
fn verify_b34_32(pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    verify(&B34_32, pk, ctx, msg, sig)
}

#[inline(never)]
fn verify_b32_31(pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    verify(&B32_31, pk, ctx, msg, sig)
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
    if data.len() < 2 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let head = 2 + data[1] as usize + 64;
    if data.len() < head || (account.is_some() && data.len() != head) {
        return Err(ProgramError::InvalidInstructionData);
    }
    let ctx = &data[2..head - 64];
    let pk: &[u8; 32] = data[head - 64..head - 32].try_into().unwrap();
    let msg = &data[head - 32..head];
    let staged;
    let sig = match &account {
        Some(account) => {
            staged = account.try_borrow()?;
            &*staged
        }
        None => &data[head..],
    };
    let ok = match data[0] {
        0 => verify_b24_a(pk, ctx, msg, sig),
        1 => verify_b28_a(pk, ctx, msg, sig),
        2 => verify_b32_d1(pk, ctx, msg, sig),
        3 => verify_b32_a(pk, ctx, msg, sig),
        4 => verify_b32_f(pk, ctx, msg, sig),
        5 => verify_b34_37a(pk, ctx, msg, sig),
        6 => verify_b34_37b(pk, ctx, msg, sig),
        7 => verify_b34_37c(pk, ctx, msg, sig),
        8 => verify_b34_35(pk, ctx, msg, sig),
        9 => verify_b34_33(pk, ctx, msg, sig),
        10 => verify_b32_37(pk, ctx, msg, sig),
        11 => verify_b32_35(pk, ctx, msg, sig),
        12 => verify_b32_33(pk, ctx, msg, sig),
        13 => verify_b34_37d(pk, ctx, msg, sig),
        14 => verify_b34_37e(pk, ctx, msg, sig),
        15 => verify_b34_35b(pk, ctx, msg, sig),
        16 => verify_b34_32(pk, ctx, msg, sig),
        17 => verify_b32_31(pk, ctx, msg, sig),
        _ => return Err(ProgramError::InvalidInstructionData),
    };
    if ok {
        Ok(())
    } else {
        Err(ProgramError::Custom(INVALID_SIGNATURE))
    }
}
