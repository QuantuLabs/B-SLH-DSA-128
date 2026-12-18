//! SLH-DSA-128B verifier: `no_std`, no allocation, safe Rust apart from the hash primitive.
#![no_std]
#![allow(clippy::manual_is_multiple_of)]

pub mod hash;
pub mod sets;

#[cfg(feature = "count")]
pub use hash::CALLS;
use hash::*;

/// Scheme parameters (see SPEC "Parameters"). Entries of `tree_heights` and `tree_quat` past `layers` are zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
    pub layers: u8,
    pub tree_heights: [u8; 2],
    pub tree_quat: [u8; 2],
    pub fors_trees: u8,
    pub fors_height: u8,
    pub fors_quat: u8,
    pub zero_bits: u8,
    pub wots_bits: u8,
    pub wots_chains: u8,
    pub wots_steps: u16,
}

/// Height and quaternary levels of one hypertree layer; a layer below the top keeps a binary top level.
#[inline(always)]
const fn layer_ok(h: u8, q: u8, top: bool) -> bool {
    let (h, q) = (h as u32, q as u32);
    h >= 1 && h <= 32 && if top { 2 * q <= h } else { 2 * q < h }
}

impl Params {
    /// Total hypertree height `h`.
    #[inline(always)]
    pub const fn height(&self) -> u32 {
        self.tree_heights[0] as u32 + self.tree_heights[1] as u32
    }

    /// Every limit of the SPEC "Parameters" table.
    #[inline(always)]
    pub const fn is_valid(&self) -> bool {
        let (h0, h1, q0, q1) = (self.tree_heights[0], self.tree_heights[1], self.tree_quat[0], self.tree_quat[1]);
        let layers = if self.layers == 1 {
            layer_ok(h0, q0, true) && h1 == 0 && q1 == 0
        } else if self.layers == 2 {
            layer_ok(h0, q0, false) && layer_ok(h1, q1, true)
        } else {
            false
        };
        let h = self.height();
        let (k, a, fq, z) = (self.fors_trees as u32, self.fors_height as u32, self.fors_quat as u32, self.zero_bits as u32);
        let (lgw, l, t) = (self.wots_bits as u32, self.wots_chains as u32, self.wots_steps as u32);
        layers
            && h <= 40
            && k >= 1
            && k <= 16
            && a >= 1
            && a <= 32
            && (k as u64) << a <= 1 << 32
            && 2 * fq < a
            && z <= 24
            && k * a + h + z <= 256
            && lgw >= 1
            && lgw <= 8
            && l <= 128
            && l * lgw >= 128
            && l * lgw <= 256
            && t > 0
            && t < l * ((1 << lgw) - 1)
    }

    /// Signature length in bytes, 0 for invalid parameters.
    #[inline(always)]
    pub const fn signature_len(&self) -> usize {
        if !self.is_valid() {
            return 0;
        }
        let (k, a, fq, l) = (self.fors_trees as usize, self.fors_height as usize, self.fors_quat as usize, self.wots_chains as usize);
        let (h, q) = (self.height() as usize, self.tree_quat[0] as usize + self.tree_quat[1] as usize);
        let d = self.layers as usize;
        20 + N * k * (1 + a + fq) + d * (4 + N * l) + N * (h + q)
    }

    /// Hash calls of one successful verification, 0 for invalid parameters.
    #[inline(always)]
    pub const fn hash_calls(&self) -> usize {
        if !self.is_valid() {
            return 0;
        }
        let (k, a, fq) = (self.fors_trees as usize, self.fors_height as usize, self.fors_quat as usize);
        let (h, q) = (self.height() as usize, self.tree_quat[0] as usize + self.tree_quat[1] as usize);
        let d = self.layers as usize;
        1 + k * (a - fq) + d * (self.wots_steps as usize + 2) + h - q - (d - 1)
    }
}

/// Bytes of the shared buffer: `PK.seed ∥ ADRS ∥` up to 128 chain ends (or `P_j ∥ counter`).
const BUF: usize = PREFIX + N * 128;
/// Bytes of a tree-node buffer: prefix, 4 children, room for a 32-byte hash output in the last slot.
const NB: usize = PREFIX + 5 * N;
/// Bytes of a chain buffer: prefix, one value, room for a 32-byte hash output.
const CB: usize = PREFIX + 2 * N;

/// Loads one big-endian `u64` from `d[o..o + 8]`.
#[inline(always)]
fn be64(d: &[u8; 32], o: usize) -> u64 {
    u64::from_be_bytes([d[o], d[o + 1], d[o + 2], d[o + 3], d[o + 4], d[o + 5], d[o + 6], d[o + 7]])
}

/// A 32-byte digest as four big-endian words followed by a zero word.
#[inline(always)]
pub fn words(d: &[u8; 32]) -> [u64; 5] {
    let mut w = [0u64; 5];
    let mut i = 0;
    while i < 4 {
        w[i] = be64(d, 8 * i);
        i += 1;
    }
    w
}

/// `n` bits (1 ≤ n ≤ 56) of the digest `w` from bit `off < 256`, most significant bit first.
#[inline(always)]
pub fn bits(w: &[u64; 5], off: usize, n: usize) -> u64 {
    let i = off / 64;
    let sh = off % 64;
    let hi = w[i] << sh;
    let lo = if sh == 0 { 0 } else { w[i + 1] >> (64 - sh) };
    (hi | lo) >> (64 - n)
}

/// Mask of the low `b` bits of every `2b`-bit lane.
#[inline(always)]
const fn lane_mask(b: usize) -> u64 {
    match b {
        1 => 0x5555_5555_5555_5555,
        2 => 0x3333_3333_3333_3333,
        4 => 0x0f0f_0f0f_0f0f_0f0f,
        8 => 0x00ff_00ff_00ff_00ff,
        16 => 0x0000_ffff_0000_ffff,
        _ => 0x0000_0000_ffff_ffff,
    }
}

/// Sum of the `lgw`-bit digits of `v`, `lgw` a power of two.
#[inline(always)]
fn word_digit_sum(v: u64, lgw: usize) -> u64 {
    let mut v = v;
    let mut b = lgw;
    while b < 64 {
        let m = lane_mask(b);
        v = (v & m) + ((v >> b) & m);
        b *= 2;
    }
    v
}

/// Sums 64 two-bit digits packed across `c0` and `c1` (max sum 192; no intermediate overflows).
#[inline(always)]
fn sum_2bit_pair(c0: u64, c1: u64) -> u64 {
    const M2: u64 = 0x3333_3333_3333_3333;
    const M4: u64 = 0x0f0f_0f0f_0f0f_0f0f;
    let s = ((c0 & M2) + ((c0 >> 2) & M2)) + ((c1 & M2) + ((c1 >> 2) & M2));
    let s = (s & M4) + ((s >> 4) & M4);
    let s = s + (s >> 8);
    let s = s + (s >> 16);
    (s + (s >> 32)) & 0xff
}

/// Sums 42 three-bit digits packed in the low 63 bits of `v0` and `v1` (bit 63 of each must be 0; max sum 294).
#[inline(always)]
fn sum_3bit_pair(v0: u64, v1: u64) -> u64 {
    const M6: u64 = 0x71c7_1c71_c71c_71c7;
    const M12: u64 = 0xf03f_03f0_3f03_f03f;
    const M24: u64 = 0x00ff_0000_ff00_00ff;
    let s = ((v0 & M6) + ((v0 >> 3) & M6)) + ((v1 & M6) + ((v1 >> 3) & M6));
    let s = (s & M12) + ((s >> 6) & M12);
    let s = (s & M24) + ((s >> 12) & M24);
    (s + (s >> 24) + (s >> 48)) & 0x1ff
}

/// Sums 32 four-bit digits packed across `c0` and `c1` (max sum 480; no intermediate overflows).
#[inline(always)]
fn sum_4bit_pair(c0: u64, c1: u64) -> u64 {
    const M4: u64 = 0x0f0f_0f0f_0f0f_0f0f;
    const M8: u64 = 0x00ff_00ff_00ff_00ff;
    let s = ((c0 & M4) + ((c0 >> 4) & M4)) + ((c1 & M4) + ((c1 >> 4) & M4));
    let s = (s & M8) + ((s >> 8) & M8);
    let s = s + (s >> 16);
    (s + (s >> 32)) & 0x3ff
}

/// `Σ (w − 1 − c_i)` over the first `l` digits `c_i` of `lgw` bits of the digest `c`.
#[inline(always)]
pub fn wots_sum(c: &[u64; 5], l: usize, lgw: usize) -> u32 {
    let w1 = (1u64 << lgw) - 1;
    let s = if lgw == 2 && l == 64 {
        sum_2bit_pair(c[0], c[1])
    } else if lgw == 4 && l == 32 {
        sum_4bit_pair(c[0], c[1])
    } else if lgw == 3 && l == 43 {
        let c0 = c[0];
        let c1 = c[1];
        let d21 = ((c0 & 1) << 2) | (c1 >> 62);
        let d42 = ((c1 & 3) << 1) | (c[2] >> 63);
        sum_3bit_pair(c0 >> 1, (c1 >> 2) & ((1u64 << 60) - 1)) + d21 + d42
    } else if 64 % lgw == 0 {
        let nb = l * lgw;
        let full = nb / 64;
        let rem = nb % 64;
        let mut s = 0u64;
        let mut i = 0;
        while i < full {
            s += word_digit_sum(c[i], lgw);
            i += 1;
        }
        if rem > 0 {
            s += word_digit_sum((c[full] >> (64 - rem)) << (64 - rem), lgw);
        }
        s
    } else {
        let mut s = 0u64;
        let mut i = 0;
        while i < l {
            s += bits(c, i * lgw, lgw);
            i += 1;
        }
        s
    };
    (l as u64 * w1 - s) as u32
}

/// Copies one `N`-byte value.
#[inline(always)]
fn put(dst: &mut [u8], o: usize, src: &[u8], so: usize) {
    dst[o..o + N].copy_from_slice(&src[so..so + N]);
}

/// Hashes `input` and writes the 32-byte result at `out[o..o + 32]`.
#[inline(always)]
fn hash_to(input: &[u8], out: &mut [u8], o: usize) {
    if let Ok(dst) = <&mut [u8; 32]>::try_from(&mut out[o..o + 32]) {
        sha256_into(&[input], dst);
    }
}

/// `SHA-256(PK.seed ∥ ADRS(6) ∥ R ∥ PK.root ∥ 0x00 ∥ len(ctx) ∥ ctx ∥ M ∥ ctr)` with `R ∥ ctr` the first 20
/// bytes of `sig`; `ctx` is at most 255 bytes and `sig` at least 20.
#[inline(always)]
fn message_digest(pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> [u8; 32] {
    let mut pre = [0u8; PREFIX + 2 * N + 2];
    put(&mut pre, 0, pk, 0);
    pre[N] = MSG_DIGEST;
    put(&mut pre, PREFIX, sig, 0);
    put(&mut pre, PREFIX + N, pk, N);
    pre[PREFIX + 2 * N + 1] = ctx.len() as u8;
    let mut out = [0u8; 32];
    if ctx.is_empty() {
        sha256_into(&[&pre[..], msg, &sig[N..N + 4]], &mut out);
    } else {
        sha256_into(&[&pre[..], ctx, msg, &sig[N..N + 4]], &mut out);
    }
    out
}

/// Hashes level `t` of a tree. The child at level `t − 1` with index `node` is in `src` at its slot; the other
/// children are taken from `sig[so..]` in increasing position. The parent goes into `dst` at its slot for the
/// next level, quaternary when `next_quat`.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
fn level(src: &mut [u8; NB], dst: &mut [u8; NB], sig: &[u8], so: usize, node: u64, t: u8, quat: bool, next_quat: bool) {
    let parent = if quat { node / 4 } else { node / 2 };
    let dslot = if next_quat { parent % 4 } else { parent % 2 } as usize;
    set_b7(src, t);
    set_b8(src, parent as u32);
    if quat {
        let slot = (node % 4) as usize;
        let mut c = 0;
        let mut s = so;
        while c < 4 {
            if c != slot {
                put(src, PREFIX + N * c, sig, s);
                s += N;
            }
            c += 1;
        }
        hash_to(&src[..PREFIX + 4 * N], dst, PREFIX + N * dslot);
    } else {
        let slot = (node % 2) as usize;
        put(src, PREFIX + N * (1 - slot), sig, so);
        hash_to(&src[..PREFIX + 2 * N], dst, PREFIX + N * dslot);
    }
}

/// Hashes levels `1 ..= n` of a tree with `q` quaternary levels above the leaf at position `pos`, which `x`
/// holds at its slot, with the siblings at `sig[so..]`. `x` and `y` carry the same prefix. Copies the node of
/// level `n` to `out[o..o + N]`.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
fn climb(x: &mut [u8; NB], y: &mut [u8; NB], sig: &[u8], so: usize, pos: u64, q: usize, n: usize, out: &mut [u8], o: usize) {
    let mut node = pos;
    let mut s = so;
    let mut t = 1;
    while t <= n {
        let quat = t <= q;
        if t % 2 == 1 {
            level(x, y, sig, s, node, t as u8, quat, t < q);
        } else {
            level(y, x, sig, s, node, t as u8, quat, t < q);
        }
        if quat {
            node /= 4;
            s += 3 * N;
        } else {
            node /= 2;
            s += N;
        }
        t += 1;
    }
    let slot = if n < q { node % 4 } else { node % 2 } as usize;
    if n % 2 == 0 {
        put(out, o, x, PREFIX + N * slot);
    } else {
        put(out, o, y, PREFIX + N * slot);
    }
}

/// Walks chain `i` from the value at `sig[so..]` through positions `c ..= w1 − 1` and writes its end to
/// `buf[PREFIX + N·i ..]`. `u` and `v` carry the chain prefix.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
fn chain(u: &mut [u8; CB], v: &mut [u8; CB], sig: &[u8], so: usize, i: usize, c: u64, w1: u64, buf: &mut [u8; BUF]) {
    set_b7(u, i as u8);
    set_b7(v, i as u8);
    put(u, PREFIX, sig, so);
    let mut p = c;
    while p < w1 {
        if (p - c) % 2 == 0 {
            set_b8(u, p as u32);
            hash_to(&u[..PREFIX + N], v, PREFIX);
        } else {
            set_b8(v, p as u32);
            hash_to(&v[..PREFIX + N], u, PREFIX);
        }
        p += 1;
    }
    if (w1 - c) % 2 == 0 {
        put(buf, PREFIX + N * i, u, PREFIX);
    } else {
        put(buf, PREFIX + N * i, v, PREFIX);
    }
}

/// Layer `j` with WOTS key `g`, its signature part at `sig[o..]` and `P_j` (`plen` bytes) in `buf`. Leaves
/// `P_{j+1}` in `buf` below the top layer and the root in `root` at the top. False on a wrong digit sum.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
fn layer(
    p: &Params,
    buf: &mut [u8; BUF],
    x: &mut [u8; NB],
    y: &mut [u8; NB],
    sig: &[u8],
    o: usize,
    j: usize,
    g: u64,
    plen: usize,
    root: &mut [u8; N],
) -> bool {
    let (lgw, l) = (p.wots_bits as usize, p.wots_chains as usize);
    let (h, q) = (p.tree_heights[j] as usize, p.tree_quat[j] as usize);
    let w1 = (1u64 << lgw) - 1;
    set_adrs(buf, WOTS_DIGEST, j as u8, g);
    buf[PREFIX + plen..PREFIX + plen + 4].copy_from_slice(&sig[o..o + 4]);
    let mut cd = [0u8; 32];
    sha256_into(&[&buf[..PREFIX + plen + 4]], &mut cd);
    let mut u = [0u8; CB];
    let mut v = [0u8; CB];
    if lgw == 2 && l == 64 {
        let c0 = be64(&cd, 0);
        let c1 = be64(&cd, 8);
        if (64 * 3 - sum_2bit_pair(c0, c1)) as u32 != p.wots_steps as u32 {
            return false;
        }
        put(&mut u, 0, buf, 0);
        set_adrs(&mut u, WOTS_HASH, j as u8, g);
        v[..PREFIX].copy_from_slice(&u[..PREFIX]);
        let mut w = c0;
        let mut i = 0;
        while i < 64 {
            if i == 32 {
                w = c1;
            }
            let d = w >> 62;
            w <<= 2;
            chain(&mut u, &mut v, sig, o + 4 + N * i, i, d, 3, buf);
            i += 1;
        }
    } else if lgw == 4 && l == 32 {
        let c0 = be64(&cd, 0);
        let c1 = be64(&cd, 8);
        if (32 * 15 - sum_4bit_pair(c0, c1)) as u32 != p.wots_steps as u32 {
            return false;
        }
        put(&mut u, 0, buf, 0);
        set_adrs(&mut u, WOTS_HASH, j as u8, g);
        v[..PREFIX].copy_from_slice(&u[..PREFIX]);
        let mut w = c0;
        let mut i = 0;
        while i < 32 {
            if i == 16 {
                w = c1;
            }
            let d = w >> 60;
            w <<= 4;
            chain(&mut u, &mut v, sig, o + 4 + N * i, i, d, 15, buf);
            i += 1;
        }
    } else if lgw == 3 && l == 43 {
        let c0 = be64(&cd, 0);
        let c1 = be64(&cd, 8);
        let b16 = (cd[16] >> 7) as u64;
        let d21 = ((c0 & 1) << 2) | (c1 >> 62);
        let d42 = ((c1 & 3) << 1) | b16;
        if (43 * 7 - (sum_3bit_pair(c0 >> 1, (c1 >> 2) & ((1u64 << 60) - 1)) + d21 + d42)) as u32 != p.wots_steps as u32 {
            return false;
        }
        put(&mut u, 0, buf, 0);
        set_adrs(&mut u, WOTS_HASH, j as u8, g);
        v[..PREFIX].copy_from_slice(&u[..PREFIX]);
        let mut w = c0;
        let mut i = 0;
        while i < 43 {
            let d = if i == 21 {
                w = c1 << 2;
                d21
            } else if i == 42 {
                d42
            } else {
                let d = w >> 61;
                w <<= 3;
                d
            };
            chain(&mut u, &mut v, sig, o + 4 + N * i, i, d, 7, buf);
            i += 1;
        }
    } else {
        let cw = words(&cd);
        if wots_sum(&cw, l, lgw) != p.wots_steps as u32 {
            return false;
        }
        put(&mut u, 0, buf, 0);
        set_adrs(&mut u, WOTS_HASH, j as u8, g);
        v[..PREFIX].copy_from_slice(&u[..PREFIX]);
        let mut i = 0;
        while i < l {
            chain(&mut u, &mut v, sig, o + 4 + N * i, i, bits(&cw, i * lgw, lgw), w1, buf);
            i += 1;
        }
    }
    let leaf = g % (1u64 << h);
    set_adrs(x, TREE, j as u8, g >> h);
    y[N..PREFIX].copy_from_slice(&x[N..PREFIX]);
    buf[N] = WOTS_PK;
    let slot = if q > 0 { leaf % 4 } else { leaf % 2 } as usize;
    hash_to(&buf[..PREFIX + N * l], x, PREFIX + N * slot);
    let so = o + 4 + N * l;
    if j + 1 < p.layers as usize {
        let top = ((leaf >> (h - 1)) % 2) as usize;
        climb(x, y, sig, so, leaf, q, h - q - 1, buf, PREFIX + N * top);
        put(buf, PREFIX + N * (1 - top), sig, so + N * (h + q - 1));
    } else {
        climb(x, y, sig, so, leaf, q, h - q, root, 0);
    }
    true
}

/// Verifies `sig` on `msg` under `ctx` and public key `pk`.
#[inline(always)]
pub fn verify(p: &Params, pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    if !p.is_valid() || ctx.len() > 255 || sig.len() != p.signature_len() {
        return false;
    }
    let (k, a, fq, z) = (p.fors_trees as usize, p.fors_height as usize, p.fors_quat as usize, p.zero_bits as usize);
    let h = p.height() as usize;
    let md = words(&message_digest(pk, ctx, msg, sig));
    if z > 0 && bits(&md, k * a + h, z) != 0 {
        return false;
    }
    let idx = bits(&md, k * a, h);
    let mut buf = [0u8; BUF];
    let mut x = [0u8; NB];
    let mut y = [0u8; NB];
    put(&mut buf, 0, pk, 0);
    put(&mut x, 0, pk, 0);
    put(&mut y, 0, pk, 0);

    let fsz = N * (1 + a + fq);
    let leaf_mask = if fq > 0 { 3 } else { 1 };
    set_adrs(&mut x, FORS_TREE, 0, idx);
    y[N..PREFIX].copy_from_slice(&x[N..PREFIX]);
    let mut i = 0;
    while i < k {
        let o = 20 + i * fsz;
        let pos = ((i as u64) << a) | bits(&md, i * a, a);
        set_b7(&mut y, 0);
        set_b8(&mut y, pos as u32);
        put(&mut y, PREFIX, sig, o);
        hash_to(&y[..PREFIX + N], &mut x, PREFIX + N * (pos & leaf_mask) as usize);
        let top = ((pos >> (a - 1)) % 2) as usize;
        climb(&mut x, &mut y, sig, o + N, pos, fq, a - fq - 1, &mut buf, PREFIX + 2 * N * i + N * top);
        put(&mut buf, PREFIX + 2 * N * i + N * (1 - top), sig, o + N * (a + fq));
        i += 1;
    }

    let d = p.layers as usize;
    let l = p.wots_chains as usize;
    let mut root = [0u8; N];
    let o0 = 20 + k * fsz;
    let mut ok = layer(p, &mut buf, &mut x, &mut y, sig, o0, 0, idx, 2 * N * k, &mut root);
    if d == 2 && ok {
        let h0 = p.tree_heights[0] as usize;
        let o1 = o0 + 4 + N * l + N * (h0 + p.tree_quat[0] as usize);
        ok = layer(p, &mut buf, &mut x, &mut y, sig, o1, 1, idx >> h0, 2 * N, &mut root);
    }
    let r0 = u64::from_le_bytes([root[0], root[1], root[2], root[3], root[4], root[5], root[6], root[7]]);
    let r1 = u64::from_le_bytes([root[8], root[9], root[10], root[11], root[12], root[13], root[14], root[15]]);
    let p0 = u64::from_le_bytes([pk[N], pk[N + 1], pk[N + 2], pk[N + 3], pk[N + 4], pk[N + 5], pk[N + 6], pk[N + 7]]);
    let p1 = u64::from_le_bytes([pk[N + 8], pk[N + 9], pk[N + 10], pk[N + 11], pk[N + 12], pk[N + 13], pk[N + 14], pk[N + 15]]);
    ok && ((r0 ^ p0) | (r1 ^ p1)) == 0
}
