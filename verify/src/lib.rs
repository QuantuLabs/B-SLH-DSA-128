//! SLH-DSA-FV verifier: `no_std`, no allocation, one reused hash-input buffer.
#![no_std]

pub mod hash;
pub mod sets;

#[cfg(feature = "count")]
pub use hash::CALLS;
use hash::*;

/// Scheme parameters (see SPEC "Parameters").
pub struct Params {
    pub tree_heights: &'static [u8],
    pub tree_bits: u8,
    pub fors_trees: u8,
    pub fors_height: u8,
    pub fors_bits: u8,
    pub zero_bits: u8,
    pub wots_bits: u8,
    pub wots_chains: u8,
    pub wots_steps: u16,
}

pub const FV_128_4K: Params = Params {
    tree_heights: &[15, 15],
    tree_bits: 1,
    fors_trees: 6,
    fors_height: 19,
    fors_bits: 1,
    zero_bits: 16,
    wots_bits: 4,
    wots_chains: 32,
    wots_steps: 128,
};

pub const FV_128_8K: Params = Params {
    tree_heights: &[16, 16],
    tree_bits: 2,
    fors_trees: 6,
    fors_height: 18,
    fors_bits: 2,
    zero_bits: 18,
    wots_bits: 2,
    wots_chains: 64,
    wots_steps: 56,
};

const _: () = assert!(FV_128_4K.is_valid() && FV_128_4K.signature_len() == 3448);
const _: () = assert!(FV_128_8K.is_valid() && FV_128_8K.signature_len() == 5528);

impl Params {
    /// Total hypertree height `h`.
    pub const fn height(&self) -> u32 {
        let mut h = 0;
        let mut j = 0;
        while j < self.tree_heights.len() {
            h += self.tree_heights[j] as u32;
            j += 1;
        }
        h
    }

    /// Every limit of the SPEC "Parameters" table, with `k >= 1` and `a >= 1`.
    pub const fn is_valid(&self) -> bool {
        let d = self.tree_heights.len();
        let bx = self.tree_bits as u32;
        if d < 1 || d > 3 || bx < 1 || bx > 4 {
            return false;
        }
        let mut j = 0;
        while j < d {
            if self.tree_heights[j] == 0 || self.tree_heights[j] > 32 || !(self.tree_heights[j] as u32).is_multiple_of(bx) {
                return false;
            }
            j += 1;
        }
        let h = self.height();
        let (k, a, bf) = (self.fors_trees as u32, self.fors_height as u32, self.fors_bits as u32);
        let (lgw, l, t) = (self.wots_bits as u32, self.wots_chains as u32, self.wots_steps as u32);
        h <= 40
            && k >= 1
            && k <= 16
            && a >= 1
            && a <= 32
            && (k as u64) << a <= 1 << 32
            && bf >= 1
            && bf <= 4
            && a % bf == 0
            && k * a + h + self.zero_bits as u32 <= 256
            && lgw >= 1
            && lgw <= 8
            && l <= 128
            && l * lgw >= 128
            && l * lgw <= 256
            && t > 0
            && t < l * ((1 << lgw) - 1)
    }

    /// Signature length in bytes, 0 for invalid parameters.
    pub const fn signature_len(&self) -> usize {
        if !self.is_valid() {
            return 0;
        }
        let (k, a, bf) = (self.fors_trees as usize, self.fors_height as usize, self.fors_bits as usize);
        let (bx, l) = (self.tree_bits as usize, self.wots_chains as usize);
        let mut s = N + N * k * (1 + (a / bf) * ((1 << bf) - 1));
        let mut j = 0;
        while j < self.tree_heights.len() {
            s += 4 + N * l + N * (self.tree_heights[j] as usize / bx) * ((1 << bx) - 1);
            j += 1;
        }
        s
    }

    /// Hash calls of one successful verification, 0 for invalid parameters.
    pub const fn hash_calls(&self) -> usize {
        if !self.is_valid() {
            return 0;
        }
        let (k, a, bf) = (self.fors_trees as usize, self.fors_height as usize, self.fors_bits as usize);
        let mut c = k * (1 + a / bf) + 1 + 1;
        let mut j = 0;
        while j < self.tree_heights.len() {
            c += self.wots_steps as usize + 2 + self.tree_heights[j] as usize / self.tree_bits as usize;
            j += 1;
        }
        c
    }
}

const BUF: usize = PREFIX + N * 128;
const CB: usize = PREFIX + N * 17;

/// Digest as big-endian words, with a zero word past the end.
struct Words([u64; 5]);

impl Words {
    #[inline(always)]
    fn new(d: &[u8; 32]) -> Self {
        let mut w = [0u64; 5];
        for (i, c) in d.as_chunks::<8>().0.iter().enumerate() {
            w[i] = u64::from_be_bytes(*c);
        }
        Words(w)
    }

    /// `n <= 56` bits from bit `off < 256`, most significant bit first.
    #[inline(always)]
    fn bits(&self, off: usize, n: usize) -> u64 {
        if n == 0 {
            return 0;
        }
        let i = (off >> 6) & 3;
        let sh = (off & 63) as u32;
        let hi = self.0[i] << sh;
        let lo = if sh == 0 { 0 } else { self.0[i + 1] >> (64 - sh) };
        (hi | lo) >> (64 - n)
    }

    /// Digit `i` of `lgw` bits.
    #[inline(always)]
    fn digit(&self, i: usize, lgw: usize) -> u64 {
        if 64 % lgw != 0 {
            return self.bits(i * lgw, lgw);
        }
        let off = i * lgw;
        (self.0[(off >> 6) & 3] << (off & 63)) >> (64 - lgw)
    }

    #[inline(always)]
    fn zero(&self, mut off: usize, mut z: usize) -> bool {
        while z > 0 {
            let n = if z < 32 { z } else { 32 };
            if self.bits(off, n) != 0 {
                return false;
            }
            off += n;
            z -= n;
        }
        true
    }
}

/// Hashes `input` and writes the 32-byte result at `out[o..o + 32]`.
#[inline(always)]
fn hash_at(input: &[u8], out: &mut [u8], o: usize) {
    if let Some(dst) = out[o..].first_chunk_mut::<32>() {
        sha256_into(&[input], dst);
    }
}

/// Copies one `N`-byte value.
#[inline(always)]
fn put(dst: &mut [u8], o: usize, src: &[u8], so: usize) {
    if let (Some(d), Some(s)) = (dst[o..].first_chunk_mut::<N>(), src[so..].first_chunk::<N>()) {
        *d = *s;
    }
}

/// Verifies `sig` on `msg` under `ctx` and public key `pk`.
#[inline(always)]
pub fn verify(p: &Params, pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    if !p.is_valid() || ctx.len() > 255 || sig.len() != p.signature_len() {
        return false;
    }
    let (k, a, bf) = (p.fors_trees as usize, p.fors_height as usize, p.fors_bits as u32);
    let h = p.height() as usize;
    let (r, mut rest) = sig.split_at(N);
    let Some(md) = r.try_into().ok().and_then(|r| message_digest(pk, r, ctx, msg)) else {
        return false;
    };
    let d = Words::new(&md);
    if !d.zero(k * a + h, p.zero_bits as usize) {
        return false;
    }
    let idx = d.bits(k * a, h);
    let mut buf = [0u8; BUF + N];
    let mut x = [0u8; CB];
    let mut y = [0u8; CB];
    put(&mut buf, 0, pk, 0);

    let fsz = N * (1 + (a / bf as usize) * ((1 << bf) - 1));
    for i in 0..k {
        let (part, r2) = rest.split_at(fsz);
        rest = r2;
        let start = ((i as u64) << a) | d.bits(i * a, a);
        put(&mut y, 0, pk, 0);
        set_adrs(&mut y, FORS_TREE, 0, idx);
        set_b8(&mut y, start as u32);
        put(&mut y, PREFIX, part, 0);
        x[..PREFIX].copy_from_slice(&y[..PREFIX]);
        let slot = (start as usize) & ((1 << bf) - 1);
        hash_at(&y[..PREFIX + N], &mut x, PREFIX + N * slot);
        climb(&mut x, &mut y, &part[N..], start, bf, &mut buf, PREFIX + N * i);
    }
    set_adrs(&mut buf, FORS_PK, 0, idx);
    let mut node = [0u8; 32];
    hash_at(&buf[..PREFIX + N * k], &mut node, 0);

    let (bx, l) = (p.tree_bits as u32, p.wots_chains as usize);
    let mut s = 0;
    for (j, &hj) in p.tree_heights.iter().enumerate() {
        let g = idx >> s;
        let leaf = g & ((1u64 << hj) - 1);
        let lsz = 4 + N * l + N * (hj as usize / bx as usize) * ((1 << bx) - 1);
        let (part, r2) = rest.split_at(lsz);
        rest = r2;
        let (ws, path) = part.split_at(4 + N * l);
        if !wots(p, &mut buf, j as u8, g, &node, ws) {
            return false;
        }
        put(&mut x, 0, pk, 0);
        set_adrs(&mut x, TREE, j as u8, g >> hj);
        set_b8(&mut x, leaf as u32);
        let slot = (leaf as usize) & ((1 << bx) - 1);
        hash_at(&buf[..PREFIX + N * l], &mut x, PREFIX + N * slot);
        y[..PREFIX].copy_from_slice(&x[..PREFIX]);
        climb(&mut x, &mut y, path, leaf, bx, &mut node, 0);
        s += hj as u32;
    }
    node[..N] == pk[N..]
}

/// Climbs a tree of arity `2^b` with the sibling groups `sibs`; writes the root at `out[o..o + N]`.
/// `x` holds the prefix and the start node in its slot, `y` the same prefix; node index at level t is `start >> (b·t)`.
#[inline(always)]
fn climb(x: &mut [u8; CB], y: &mut [u8; CB], sibs: &[u8], start: u64, b: u32, out: &mut [u8], o: usize) {
    let ar = 1usize << b;
    let (mut x, mut y) = (x, y);
    let mut pos = start;
    let mut t = 0u8;
    for s in sibs.chunks_exact(N * (ar - 1)) {
        let slot = pos as usize & (ar - 1);
        if ar == 2 {
            put(x, PREFIX + N * (slot ^ 1), s, 0);
        } else {
            let mut c = 0;
            for j in 0..ar {
                if j != slot {
                    put(x, PREFIX + N * j, s, c);
                    c += N;
                }
            }
        }
        pos >>= b;
        t = t.wrapping_add(1);
        set_b7(x, t);
        set_b8(x, pos as u32);
        hash_at(&x[..PREFIX + N * ar], y, PREFIX + N * (pos as usize & (ar - 1)));
        core::mem::swap(&mut x, &mut y);
    }
    put(out, o, x, PREFIX + N * (pos as usize & (ar - 1)));
}

/// Checks the WOTS+C counter of `node` and leaves the WOTS chain ends in `buf`, `ws = counter ∥ chain values`.
#[inline(always)]
fn wots(p: &Params, buf: &mut [u8], j: u8, g: u64, node: &[u8; 32], ws: &[u8]) -> bool {
    let (lgw, l) = (p.wots_bits as usize, p.wots_chains as usize);
    set_adrs(buf, WOTS_DIGEST, j, g);
    buf[PREFIX..PREFIX + 4].copy_from_slice(&ws[..4]);
    put(buf, PREFIX + 4, node, 0);
    let mut cd = [0u8; 32];
    hash_at(&buf[..PREFIX + 4 + N], &mut cd, 0);
    let c = Words::new(&cd);
    let mut sum = 0u32;
    for i in 0..l {
        sum += ((1u64 << lgw) - 1 - c.digit(i, lgw)) as u32;
    }
    if sum != p.wots_steps as u32 {
        return false;
    }
    let w1 = (1u64 << lgw) - 1;
    let mut u = [0u8; PREFIX + 2 * N];
    let mut v = [0u8; PREFIX + 2 * N];
    put(&mut u, 0, buf, 0);
    set_adrs(&mut u, WOTS_HASH, j, g);
    v[..PREFIX].copy_from_slice(&u[..PREFIX]);
    for i in 0..l {
        let (mut a, mut b) = (&mut u, &mut v);
        a[N + 7] = i as u8;
        b[N + 7] = i as u8;
        put(a, PREFIX, ws, 4 + N * i);
        for pos in c.digit(i, lgw)..w1 {
            a[PREFIX - 1] = pos as u8;
            hash_at(&a[..PREFIX + N], b, PREFIX);
            core::mem::swap(&mut a, &mut b);
        }
        put(buf, PREFIX + N * i, a, PREFIX);
    }
    set_adrs(buf, WOTS_PK, j, g);
    true
}
