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

#[cfg(test)]
mod tests {
    use super::*;
    use pinocchio::{
        account::{RuntimeAccount, MAX_PERMITTED_DATA_INCREASE},
        entrypoint::NON_DUP_MARKER,
        Address,
    };

    const BPF_ALIGN_OF_U128: usize = 8;

    enum TestAccount<'a> {
        Account(&'a [u8]),
        Duplicated(u8),
    }

    /// Serializes accounts and instruction data in the SVM loader layout and invokes `process`.
    fn run_process(accounts: &[TestAccount<'_>], data: &[u8]) -> ProgramResult {
        let mut raw: Vec<u8> = Vec::new();
        raw.extend_from_slice(&(accounts.len() as u64).to_le_bytes());
        for acct in accounts {
            match *acct {
                TestAccount::Account(acct_data) => {
                    let header = RuntimeAccount {
                        borrow_state: NON_DUP_MARKER,
                        is_signer: 0,
                        is_writable: 0,
                        executable: 0,
                        resize_delta: 0,
                        address: Address::new_from_array([0u8; 32]),
                        owner: Address::new_from_array([0u8; 32]),
                        lamports: 0,
                        data_len: acct_data.len() as u64,
                    };
                    // SAFETY: `RuntimeAccount` is `#[repr(C)]` POD of fixed size with no padding traps.
                    let hdr_bytes = unsafe {
                        core::slice::from_raw_parts(
                            (&header as *const RuntimeAccount).cast::<u8>(),
                            core::mem::size_of::<RuntimeAccount>(),
                        )
                    };
                    raw.extend_from_slice(hdr_bytes);
                    raw.extend_from_slice(acct_data);
                    raw.resize(raw.len() + MAX_PERMITTED_DATA_INCREASE, 0);
                    let rem = raw.len() % BPF_ALIGN_OF_U128;
                    if rem != 0 {
                        raw.resize(raw.len() + (BPF_ALIGN_OF_U128 - rem), 0);
                    }
                    raw.extend_from_slice(&0u64.to_le_bytes()); // rent_epoch
                }
                TestAccount::Duplicated(idx) => {
                    raw.extend_from_slice(&[idx, 0, 0, 0, 0, 0, 0, 0]);
                }
            }
        }
        raw.extend_from_slice(&(data.len() as u64).to_le_bytes());
        raw.extend_from_slice(data);
        raw.extend_from_slice(&[0u8; 32]); // program_id

        // Copy into an 8-byte-aligned backing buffer.
        let words = raw.len().div_ceil(8);
        let mut aligned = vec![0u64; words];
        // SAFETY: `aligned` has `words * 8 >= raw.len()` writable bytes and 8-byte alignment.
        unsafe {
            let ptr = aligned.as_mut_ptr().cast::<u8>();
            core::ptr::copy_nonoverlapping(raw.as_ptr(), ptr, raw.len());
            process(InstructionContext::new_unchecked(ptr))
        }
    }

    fn decode_hex(s: &str) -> Vec<u8> {
        assert_eq!(s.len() % 2, 0);
        (0..s.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
            .collect()
    }

    fn json_hex_field(line: &str, key: &str) -> Vec<u8> {
        let pat = format!("\"{key}\":\"");
        let start = line.find(&pat).unwrap() + pat.len();
        let rest = &line[start..];
        let end = rest.find('"').unwrap();
        decode_hex(&rest[..end])
    }

    fn b_slh_dsa_128_vector() -> (Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>) {
        let content = include_str!("../../vectors/vectors.jsonl");
        let line = content
            .lines()
            .find(|l| l.contains("\"set\":\"B_SLH_DSA_128\""))
            .expect("B-SLH-DSA-128 vector present");
        (
            json_hex_field(line, "pk"),
            json_hex_field(line, "ctx"),
            json_hex_field(line, "msg"),
            json_hex_field(line, "sig"),
        )
    }

    fn build_head(ctx: &[u8], pk: &[u8], msg: &[u8]) -> Vec<u8> {
        assert!(ctx.len() <= 255);
        assert_eq!(pk.len(), 32);
        assert_eq!(msg.len(), 32);
        let mut out = Vec::with_capacity(65 + ctx.len());
        out.push(ctx.len() as u8);
        out.extend_from_slice(ctx);
        out.extend_from_slice(pk);
        out.extend_from_slice(msg);
        out
    }

    #[test]
    fn inline_and_staged_valid_vector() {
        let (pk, ctx, msg, sig) = b_slh_dsa_128_vector();
        let head = build_head(&ctx, &pk, &msg);

        let mut inline = head.clone();
        inline.extend_from_slice(&sig);
        assert_eq!(run_process(&[], &inline), Ok(()));

        assert_eq!(run_process(&[TestAccount::Account(&sig)], &head), Ok(()));
    }

    #[test]
    fn rejects_invalid_signature_with_custom_1() {
        let (pk, ctx, msg, sig) = b_slh_dsa_128_vector();
        let head = build_head(&ctx, &pk, &msg);

        let mut bad_sig = sig.clone();
        bad_sig[0] ^= 1;
        let mut inline_bad = head.clone();
        inline_bad.extend_from_slice(&bad_sig);
        assert_eq!(run_process(&[], &inline_bad), Err(ProgramError::Custom(1)));
        assert_eq!(
            run_process(&[TestAccount::Account(&bad_sig)], &head),
            Err(ProgramError::Custom(1))
        );

        let mut bad_msg = msg.clone();
        bad_msg[31] ^= 1;
        let mut inline_bad_msg = build_head(&ctx, &pk, &bad_msg);
        inline_bad_msg.extend_from_slice(&sig);
        assert_eq!(run_process(&[], &inline_bad_msg), Err(ProgramError::Custom(1)));

        let mut bad_pk = pk.clone();
        bad_pk[0] ^= 1;
        let mut inline_bad_pk = build_head(&ctx, &bad_pk, &msg);
        inline_bad_pk.extend_from_slice(&sig);
        assert_eq!(run_process(&[], &inline_bad_pk), Err(ProgramError::Custom(1)));

        // Validly parsed headers with wrong signature length fail verification with Custom(1).
        assert_eq!(run_process(&[], &head), Err(ProgramError::Custom(1)));
        let mut inline_extra = head.clone();
        inline_extra.extend_from_slice(&sig);
        inline_extra.push(0);
        assert_eq!(run_process(&[], &inline_extra), Err(ProgramError::Custom(1)));
        assert_eq!(
            run_process(&[TestAccount::Account(&[])], &head),
            Err(ProgramError::Custom(1))
        );
    }

    #[test]
    fn parser_length_and_context_boundaries() {
        // Shorter than 65 bytes is always InvalidInstructionData (inline and staged).
        for len in [0usize, 1, 64] {
            let data = vec![0u8; len];
            assert_eq!(
                run_process(&[], &data),
                Err(ProgramError::InvalidInstructionData)
            );
            assert_eq!(
                run_process(&[TestAccount::Account(&[])], &data),
                Err(ProgramError::InvalidInstructionData)
            );
        }

        // len(ctx) = 0 with exact 65-byte header parses (fails verify with Custom(1)).
        let h0 = vec![0u8; 65];
        assert_eq!(run_process(&[], &h0), Err(ProgramError::Custom(1)));
        assert_eq!(
            run_process(&[TestAccount::Account(&[])], &h0),
            Err(ProgramError::Custom(1))
        );

        // len(ctx) = 1 requires at least 66 bytes.
        let mut h1_short = vec![0u8; 65];
        h1_short[0] = 1;
        assert_eq!(
            run_process(&[], &h1_short),
            Err(ProgramError::InvalidInstructionData)
        );
        assert_eq!(
            run_process(&[TestAccount::Account(&[])], &h1_short),
            Err(ProgramError::InvalidInstructionData)
        );

        // len(ctx) = 255 requires at least 320 bytes.
        let mut h255_short = vec![0u8; 319];
        h255_short[0] = 255;
        assert_eq!(
            run_process(&[], &h255_short),
            Err(ProgramError::InvalidInstructionData)
        );
        assert_eq!(
            run_process(&[TestAccount::Account(&[])], &h255_short),
            Err(ProgramError::InvalidInstructionData)
        );

        let mut h255_ok = vec![0u8; 320];
        h255_ok[0] = 255;
        assert_eq!(run_process(&[], &h255_ok), Err(ProgramError::Custom(1)));
        assert_eq!(
            run_process(&[TestAccount::Account(&[])], &h255_ok),
            Err(ProgramError::Custom(1))
        );
    }

    #[test]
    fn staged_layout_and_account_count_rules() {
        let (pk, ctx, msg, sig) = b_slh_dsa_128_vector();
        let head = build_head(&ctx, &pk, &msg);

        // Staged mode forbids any trailing byte after the 65 + len(ctx) header.
        let mut staged_extra = head.clone();
        staged_extra.push(0);
        assert_eq!(
            run_process(&[TestAccount::Account(&sig)], &staged_extra),
            Err(ProgramError::InvalidInstructionData)
        );

        // Duplicated account is rejected with InvalidInstructionData.
        assert_eq!(
            run_process(&[TestAccount::Duplicated(0)], &head),
            Err(ProgramError::InvalidInstructionData)
        );

        // Two or more accounts are rejected with InvalidInstructionData (even before reading data).
        assert_eq!(
            run_process(
                &[TestAccount::Account(&sig), TestAccount::Account(&[])],
                &head
            ),
            Err(ProgramError::InvalidInstructionData)
        );
        assert_eq!(
            run_process(
                &[
                    TestAccount::Account(&[]),
                    TestAccount::Account(&[]),
                    TestAccount::Account(&[])
                ],
                &[]
            ),
            Err(ProgramError::InvalidInstructionData)
        );
    }
}
