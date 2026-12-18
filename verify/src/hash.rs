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
    let b = index.to_be_bytes();
    buf[N] = typ;
    buf[N + 1] = layer;
    buf[N + 2] = b[3];
    buf[N + 3] = b[4];
    buf[N + 4] = b[5];
    buf[N + 5] = b[6];
    buf[N + 6] = b[7];
    buf[N + 7] = 0;
    buf[N + 8] = 0;
    buf[N + 9] = 0;
    buf[N + 10] = 0;
    buf[N + 11] = 0;
}

/// Writes ADRS byte 7 (chain index or node level).
#[inline(always)]
pub fn set_b7(buf: &mut [u8], v: u8) {
    buf[N + 7] = v;
}

/// Writes ADRS bytes 8..12 (chain position or node index).
#[inline(always)]
pub fn set_b8(buf: &mut [u8], v: u32) {
    let b = v.to_be_bytes();
    buf[N + 8] = b[0];
    buf[N + 9] = b[1];
    buf[N + 10] = b[2];
    buf[N + 11] = b[3];
}
