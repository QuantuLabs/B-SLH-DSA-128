//! Verifies one SLH-DSA-FV signature per instruction.
//!
//! Instruction data: `set (1) ∥ public key (32) ∥ message (32) ∥ signature`.
//! With one account, the signature is that account's data and the instruction data ends after the message.
#![cfg_attr(target_os = "solana", no_std)]

use pinocchio::{
    entrypoint::lazy::{InstructionContext, MaybeAccount},
    error::ProgramError,
    ProgramResult,
};
use slh_dsa_fv::{sets::*, verify, FV_128_4K, FV_128_8K};

#[cfg(target_os = "solana")]
mod entry {
    pinocchio::lazy_program_entrypoint!(super::process);
    pinocchio::no_allocator!();
    pinocchio::nostd_panic_handler!();
}

const HEAD: usize = 1 + 32 + 32;
const INVALID_SIGNATURE: u32 = 1;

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
    if data.len() < HEAD || (account.is_some() && data.len() != HEAD) {
        return Err(ProgramError::InvalidInstructionData);
    }
    let pk: &[u8; 32] = data[1..33].try_into().unwrap();
    let msg = &data[33..HEAD];
    let staged;
    let sig = match &account {
        Some(account) => {
            staged = account.try_borrow()?;
            &*staged
        }
        None => &data[HEAD..],
    };
    let ok = match data[0] {
        0 => verify(&FV_128_4K, pk, b"", msg, sig),
        1 => verify(&FV_128_8K, pk, b"", msg, sig),
        2 => verify(&Q28_B, pk, b"", msg, sig),
        3 => verify(&Q28_C, pk, b"", msg, sig),
        4 => verify(&Q24_A, pk, b"", msg, sig),
        5 => verify(&Q24_B, pk, b"", msg, sig),
        6 => verify(&Q24_C, pk, b"", msg, sig),
        _ => return Err(ProgramError::InvalidInstructionData),
    };
    if ok {
        Ok(())
    } else {
        Err(ProgramError::Custom(INVALID_SIGNATURE))
    }
}
