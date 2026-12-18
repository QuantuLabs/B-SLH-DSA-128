//! Hashing primitive and address layout shared by the verifier and the signer.

/// Bytes per hash value.
pub const N: usize = 16;
/// Length of `PK.seed ∥ ADRS`, the prefix of every hash input.
pub const PREFIX: usize = N + 12;

pub const WOTS_HASH: u8 = 0;
pub const WOTS_PK: u8 = 1;
pub const TREE: u8 = 2;
pub const FORS_TREE: u8 = 3;
pub const WOTS_DIGEST: u8 = 5;
pub const MSG_DIGEST: u8 = 6;
pub const WOTS_PRF: u8 = 7;
pub const FORS_PRF: u8 = 8;

/// Number of SHA-256 calls made by the verifier since start.
#[cfg(feature = "count")]
pub static CALLS: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

/// SHA-256 over the concatenation of `parts`, written to `out`.
#[inline(always)]
pub fn sha256_into(parts: &[&[u8]], out: &mut [u8; 32]) {
    #[cfg(feature = "count")]
    CALLS.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
    #[cfg(target_os = "solana")]
    // SAFETY: `parts` is a valid array of `(ptr, len)` slice descriptors and `out` is 32 writable bytes;
    // `out` is a unique borrow, so it overlaps no input slice.
    unsafe {
        solana_sha256_hasher::sol_sha256(parts.as_ptr() as *const u8, parts.len() as u64, out.as_mut_ptr());
    }
    #[cfg(not(target_os = "solana"))]
    {
        *out = sha256_uncounted(parts);
    }
}

/// SHA-256 over the concatenation of `parts`, outside the `count` statistics.
#[cfg(not(target_os = "solana"))]
pub fn sha256_uncounted(parts: &[&[u8]]) -> [u8; 32] {
    use sha2::{Digest, Sha256};
    let mut h = Sha256::new();
    for p in parts {
        h.update(p);
    }
    h.finalize().into()
}

/// Writes type, layer and the 40-bit index into the ADRS of `buf` (bytes 16..28) and zeroes bytes 7..12 of it.
#[inline(always)]
pub fn set_adrs(buf: &mut [u8], typ: u8, layer: u8, index: u64) {
    let hi = ((typ as u64) << 56) | ((layer as u64) << 48) | ((index & 0xff_ffff_ffff) << 8);
    buf[N..N + 8].copy_from_slice(&hi.to_be_bytes());
    buf[N + 8..N + 12].copy_from_slice(&[0u8; 4]);
}

/// Writes ADRS byte 7 (chain index or node level).
#[inline(always)]
pub fn set_b7(buf: &mut [u8], v: u8) {
    buf[N + 7] = v;
}

/// Writes ADRS bytes 8..12 (chain position or node index).
#[inline(always)]
pub fn set_b8(buf: &mut [u8], v: u32) {
    buf[N + 8..N + 12].copy_from_slice(&v.to_be_bytes());
}
