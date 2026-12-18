//! SLH-DSA-FV verifier: `no_std`, no allocation, one reused hash-input buffer.
#![no_std]

pub mod hash;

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
            if self.tree_heights[j] > 32 || !(self.tree_heights[j] as u32).is_multiple_of(bx) {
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
const ROOTS: usize = PREFIX + N * 16;

/// Verifies `sig` on `msg` under `ctx` and public key `pk`.
pub fn verify(p: &Params, pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    if !p.is_valid() || ctx.len() > 255 || sig.len() != p.signature_len() {
        return false;
    }
    let mut buf = [0u8; BUF];
    buf[..N].copy_from_slice(&pk[..N]);

    let (k, a, bf) = (p.fors_trees as usize, p.fors_height as usize, p.fors_bits as u32);
    let h = p.height() as usize;
    let (r, mut rest) = sig.split_at(N);
    let d = message_digest(pk, r, ctx, msg);
    if !zero_bits(&d, k * a + h, p.zero_bits as usize) {
        return false;
    }
    let idx = bits(&d, k * a, h);

    let fsz = N * (1 + (a / bf as usize) * ((1 << bf) - 1));
    set_adrs(&mut buf, FORS_TREE, 0, idx);
    for i in 0..k {
        let (part, r2) = rest.split_at(fsz);
        rest = r2;
        let start = ((i as u64) << a) | bits(&d, i * a, a);
        set_b7(&mut buf, 0);
        set_b8(&mut buf, start as u32);
        buf[PREFIX..PREFIX + N].copy_from_slice(&part[..N]);
        let leaf = trunc(&buf[..PREFIX + N]);
        let root = climb(&mut buf, leaf, &part[N..], start, bf);
        buf[ROOTS + N * i..ROOTS + N * (i + 1)].copy_from_slice(&root);
    }
    buf.copy_within(ROOTS..ROOTS + N * k, PREFIX);
    set_adrs(&mut buf, FORS_PK, 0, idx);
    let mut node = trunc(&buf[..PREFIX + N * k]);

    let (bx, l) = (p.tree_bits as u32, p.wots_chains as usize);
    let mut s = 0;
    for (j, &hj) in p.tree_heights.iter().enumerate() {
        let g = idx >> s;
        let leaf = g & ((1u64 << hj) - 1);
        let lsz = 4 + N * l + N * (hj as usize / bx as usize) * ((1 << bx) - 1);
        let (part, r2) = rest.split_at(lsz);
        rest = r2;
        let (ws, path) = part.split_at(4 + N * l);
        let Some(wpk) = wots(p, &mut buf, j as u8, g, &node, ws) else {
            return false;
        };
        set_adrs(&mut buf, TREE, j as u8, g >> hj);
        node = climb(&mut buf, wpk, path, leaf, bx);
        s += hj as u32;
    }
    node[..] == pk[N..]
}

/// Climbs a tree of arity `2^b` from `node` at position `start` with the sibling groups `sibs`.
/// Type, layer and index of the ADRS must already be set; node index at level t is `start >> (b·t)`.
fn climb(buf: &mut [u8], mut node: [u8; N], sibs: &[u8], start: u64, b: u32) -> [u8; N] {
    let ar = 1usize << b;
    let w = N * (ar - 1);
    for (t, s) in sibs.chunks_exact(w).enumerate() {
        let slot = ((start >> (b * t as u32)) as usize) & (ar - 1);
        buf[PREFIX..PREFIX + N * slot].copy_from_slice(&s[..N * slot]);
        buf[PREFIX + N * slot..PREFIX + N * (slot + 1)].copy_from_slice(&node);
        buf[PREFIX + N * (slot + 1)..PREFIX + N * ar].copy_from_slice(&s[N * slot..]);
        set_b7(buf, t as u8 + 1);
        set_b8(buf, (start >> (b * (t as u32 + 1))) as u32);
        node = trunc(&buf[..PREFIX + N * ar]);
    }
    node
}

/// Checks the WOTS+C counter of `node` and returns the WOTS public key, `ws = counter ∥ chain values`.
fn wots(p: &Params, buf: &mut [u8], j: u8, g: u64, node: &[u8; N], ws: &[u8]) -> Option<[u8; N]> {
    let (lgw, l) = (p.wots_bits as usize, p.wots_chains as usize);
    set_adrs(buf, WOTS_DIGEST, j, g);
    buf[PREFIX..PREFIX + 4].copy_from_slice(&ws[..4]);
    buf[PREFIX + 4..PREFIX + 4 + N].copy_from_slice(node);
    let c = sha256(&[&buf[..PREFIX + 4 + N]]);
    if wots_sum(&c, l, lgw) != p.wots_steps as u32 {
        return None;
    }
    let w1 = (1u64 << lgw) - 1;
    let mut cb = [0u8; PREFIX + N];
    cb[..N].copy_from_slice(&buf[..N]);
    set_adrs(&mut cb, WOTS_HASH, j, g);
    for i in 0..l {
        set_b7(&mut cb, i as u8);
        cb[PREFIX..].copy_from_slice(&ws[4 + N * i..4 + N * (i + 1)]);
        for pos in bits(&c, i * lgw, lgw)..w1 {
            set_b8(&mut cb, pos as u32);
            let v = trunc(&cb);
            cb[PREFIX..].copy_from_slice(&v);
        }
        buf[PREFIX + N * i..PREFIX + N * (i + 1)].copy_from_slice(&cb[PREFIX..]);
    }
    set_adrs(buf, WOTS_PK, j, g);
    Some(trunc(&buf[..PREFIX + N * l]))
}
