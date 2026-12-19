//! Transfer hook of the token-transfer example: accepts every transfer. Token-2022 invokes it with `Execute` on each
//! transfer of a mint whose transfer-hook extension names this program. It reads no extra account, so a transfer
//! needs no validation account.
#![cfg_attr(target_os = "solana", no_std)]

use pinocchio::{error::ProgramError, AccountView, Address, ProgramResult};

#[cfg(target_os = "solana")]
mod entry {
    pinocchio::program_entrypoint!(super::process);
    pinocchio::nostd_panic_handler!();
}
pinocchio::no_allocator!();

/// `Execute` of the transfer-hook interface: the first 8 bytes of SHA-256("spl-transfer-hook-interface:execute").
pub const EXECUTE: [u8; 8] = [105, 37, 101, 197, 75, 251, 102, 26];

pub fn process(_: &Address, _: &[AccountView], data: &[u8]) -> ProgramResult {
    match data.split_at_checked(8) {
        Some((d, amount)) if d == EXECUTE && amount.len() == 8 => Ok(()),
        _ => Err(ProgramError::InvalidInstructionData),
    }
}
