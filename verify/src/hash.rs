//! Hashing, addresses and digest parsing shared by the verifier and the signer.

/// Bytes per hash value.
pub const N: usize = 16;
/// Length of `PK.seed ∥ ADRS`, the prefix of every hash input.
pub const PREFIX: usize = N + 12;

pub const WOTS_HASH: u8 = 0;
pub const WOTS_PK: u8 = 1;
pub const TREE: u8 = 2;
pub const FORS_TREE: u8 = 3;
pub const FORS_PK: u8 = 4;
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

/// SHA-256 over the concatenation of `parts`.
#[inline(always)]
pub fn sha256(parts: &[&[u8]]) -> [u8; 32] {
    let mut out = [0u8; 32];
    sha256_into(parts, &mut out);
    out
}

/// SHA-256 over the concatenation of `parts`, outside the `count` statistics (signer bulk work).
#[cfg(not(target_os = "solana"))]
pub fn sha256_uncounted(parts: &[&[u8]]) -> [u8; 32] {
    use sha2::{Digest, Sha256};
    let mut h = Sha256::new();
    for p in parts {
        h.update(p);
    }
    h.finalize().into()
}

/// First `N` bytes of SHA-256 over one contiguous input.
#[inline]
pub fn trunc(input: &[u8]) -> [u8; N] {
    let d = sha256(&[input]);
    let mut out = [0u8; N];
    out.copy_from_slice(&d[..N]);
    out
}

/// Writes type, layer and index into the ADRS of `buf` (bytes 16..28) and zeroes bytes 7..12 of it.
#[inline]
pub fn set_adrs(buf: &mut [u8], typ: u8, layer: u8, index: u64) {
    buf[N] = typ;
    buf[N + 1] = layer;
    buf[N + 2..N + 7].copy_from_slice(&index.to_be_bytes()[3..]);
    buf[N + 7..PREFIX].fill(0);
}

/// Writes ADRS byte 7 (chain index or node level).
#[inline]
pub fn set_b7(buf: &mut [u8], v: u8) {
    buf[N + 7] = v;
}

/// Writes ADRS bytes 8..12 (chain position or node index).
#[inline]
pub fn set_b8(buf: &mut [u8], v: u32) {
    buf[N + 8..PREFIX].copy_from_slice(&v.to_be_bytes());
}

/// Reads `n` bits of `d` from bit `off`, most significant bit first; bits past the end read as zero.
/// `n` must be at most 56 so that the bits fit the 8-byte window read at byte `off / 8`; panics otherwise.
#[inline]
pub fn bits(d: &[u8], off: usize, n: usize) -> u64 {
    assert!(n <= 56, "bits: n > 56");
    if n == 0 {
        return 0;
    }
    let s = off / 8;
    let mut w = [0u8; 8];
    for (j, b) in w.iter_mut().enumerate() {
        if let Some(v) = d.get(s + j) {
            *b = *v;
        }
    }
    (u64::from_be_bytes(w) << (off % 8)) >> (64 - n)
}

/// True if the `z` bits of `d` from bit `off` are all zero.
pub fn zero_bits(d: &[u8], mut off: usize, mut z: usize) -> bool {
    while z > 0 {
        let n = if z < 32 { z } else { 32 };
        if bits(d, off, n) != 0 {
            return false;
        }
        off += n;
        z -= n;
    }
    true
}

/// `Σ (w − 1 − c_i)` over the `l` digits of `lgw` bits of a WOTS+C digest.
pub fn wots_sum(c: &[u8], l: usize, lgw: usize) -> u32 {
    let w1 = (1u64 << lgw) - 1;
    let mut sum = 0;
    for i in 0..l {
        sum += (w1 - bits(c, i * lgw, lgw)) as u32;
    }
    sum
}

/// `PK.seed ∥ ADRS(6) ∥ R ∥ PK.root ∥ 0x00 ∥ len(ctx)`, or `None` when `ctx` is longer than 255 bytes.
#[inline(always)]
fn digest_prefix(pk: &[u8; 32], r: &[u8; N], ctx: &[u8]) -> Option<[u8; PREFIX + 2 * N + 2]> {
    let len = u8::try_from(ctx.len()).ok()?;
    let mut pre = [0u8; PREFIX + 2 * N + 2];
    pre[..N].copy_from_slice(&pk[..N]);
    pre[N] = MSG_DIGEST;
    pre[PREFIX..PREFIX + N].copy_from_slice(r);
    pre[PREFIX + N..PREFIX + 2 * N].copy_from_slice(&pk[N..]);
    pre[PREFIX + 2 * N + 1] = len;
    Some(pre)
}

/// Message digest: SHA-256(PK.seed ∥ ADRS(6) ∥ R ∥ PK.root ∥ 0x00 ∥ len(ctx) ∥ ctx ∥ M);
/// `None` when `ctx` is longer than 255 bytes.
pub fn message_digest(pk: &[u8; 32], r: &[u8; N], ctx: &[u8], msg: &[u8]) -> Option<[u8; 32]> {
    let pre = digest_prefix(pk, r, ctx)?;
    Some(if ctx.is_empty() { sha256(&[&pre, msg]) } else { sha256(&[&pre, ctx, msg]) })
}

/// `message_digest` outside the `count` statistics (signer).
#[cfg(not(target_os = "solana"))]
pub fn message_digest_uncounted(pk: &[u8; 32], r: &[u8; N], ctx: &[u8], msg: &[u8]) -> Option<[u8; 32]> {
    Some(sha256_uncounted(&[&digest_prefix(pk, r, ctx)?, ctx, msg]))
}
