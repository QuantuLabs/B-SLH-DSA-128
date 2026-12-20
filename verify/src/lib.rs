//! B-SLH-DSA-128 verifier: `no_std`, no allocation, safe Rust apart from the hash primitives.
#![no_std]
#![allow(clippy::manual_is_multiple_of)]

pub mod hash;
pub mod sets;

#[cfg(feature = "count")]
pub use hash::CALLS;
use hash::*;

/// Scheme parameters (see SPEC "Parameters"). Entries of `tree_heights` and `tree_quat` past `layers` are zero.
/// Validity ([`Params::is_valid`]) is structural: it keeps every computation defined, not the scheme secure. Security
/// is claimed only for the named sets [`sets::B_SLH_DSA_128`] and [`sets::B32_37`], the only ones the program accepts.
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
        2 + k * (a - fq) + d * (self.wots_steps as usize + 2) + h - q - (d - 1)
    }

    /// `ENC`: every field in declaration order, one byte each, `wots_steps` in two bytes big-endian.
    #[inline(always)]
    pub const fn encode(&self) -> [u8; 13] {
        let t = self.wots_steps.to_be_bytes();
        [
            self.layers,
            self.tree_heights[0],
            self.tree_heights[1],
            self.tree_quat[0],
            self.tree_quat[1],
            self.fors_trees,
            self.fors_height,
            self.fors_quat,
            self.zero_bits,
            self.wots_bits,
            self.wots_chains,
            t[0],
            t[1],
        ]
    }
}

/// Bytes of the shared buffer: `PK.seed′ ∥ ADRS ∥` up to 128 chain ends (or `P_j ∥ counter`), plus 16-byte tail for 32-byte hash outputs.
const BUF: usize = PREFIX + N * 128 + N;
/// Bytes of each of the two node buffers shared by tree levels and WOTS chains: prefix, two binary slots + 16-byte hash tail.
const NB: usize = PREFIX + 3 * N;
/// Bytes of the stack workspace `xy ∥ buf`.
const WORK: usize = 2 * NB + BUF;

/// A 32-byte digest as four big-endian words followed by a zero word.
#[inline(always)]
pub fn words(d: &[u8; 32]) -> [u64; 5] {
    let mut w = [0u64; 5];
    let mut i = 0;
    while i < 4 {
        let o = 8 * i;
        w[i] = u64::from_be_bytes([d[o], d[o + 1], d[o + 2], d[o + 3], d[o + 4], d[o + 5], d[o + 6], d[o + 7]]);
        i += 1;
    }
    w
}

/// Reads `n` bits from bit `off` of `w = words(d)`, most significant first (`1 ≤ n ≤ 64`, `off + n ≤ 256`).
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

/// `Σ (w − 1 − c_i)` over the first `l` digits `c_i` of `lgw` bits of the digest `c`.
#[inline(always)]
pub fn wots_sum(c: &[u64; 5], l: usize, lgw: usize) -> u32 {
    let w1 = (1u64 << lgw) - 1;
    let mut s = 0u64;
    if 64 % lgw == 0 {
        let nb = l * lgw;
        let full = nb / 64;
        let rem = nb % 64;
        let mut i = 0;
        while i < full {
            s += word_digit_sum(c[i], lgw);
            i += 1;
        }
        if rem > 0 {
            s += word_digit_sum((c[full] >> (64 - rem)) << (64 - rem), lgw);
        }
    } else {
        let mut i = 0;
        while i < l {
            s += bits(c, i * lgw, lgw);
            i += 1;
        }
    }
    (l as u64 * w1 - s) as u32
}

/// Copies one `N`-byte value.
#[inline(always)]
fn put(dst: &mut [u8], o: usize, src: &[u8], so: usize) {
    dst[o..o + N].copy_from_slice(&src[so..so + N]);
}

/// `SHA-256(PK.seed ∥ ADRS(9) ∥ ENC)`, whose first `N` bytes are `PK.seed′`. ADRS(9) carries index 1, the format
/// number.
#[inline(always)]
fn bound_seed(p: &Params, pk: &[u8; 32]) -> [u8; 32] {
    let mut pre = [0u8; PREFIX + 13];
    put(&mut pre, 0, pk, 0);
    set_adrs(&mut pre, PARAMS, 0, 1);
    pre[PREFIX..].copy_from_slice(&p.encode());
    sha256(&[&pre[..]])
}

/// `SHA-256(PK.seed′ ∥ ADRS(6) ∥ R ∥ PK.root ∥ 0x00 ∥ len(ctx) ∥ ctx ∥ M ∥ ctr)` with `PK.seed′` the first `N` bytes of
/// `seed`, `R ∥ ctr` the first 20 bytes of `sig`; `ctx` is at most 255 bytes and `sig` at least 20.
#[inline(always)]
fn message_digest(seed: &[u8; 32], pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> [u8; 32] {
    let mut pre = [0u8; PREFIX + 2 * N + 2];
    put(&mut pre, 0, seed, 0);
    pre[N] = MSG_DIGEST;
    put(&mut pre, PREFIX, sig, 0);
    put(&mut pre, PREFIX + N, pk, N);
    pre[PREFIX + 2 * N + 1] = ctx.len() as u8;
    sha256(&[&pre[..], ctx, msg, &sig[N..N + 4]])
}

/// Copies 16 bytes via two 8-byte `u64` little-endian roundtrips (distinct IR from [`put_2x8`], compiles to 2 `ldxdw` + 2 `stxdw`).
#[inline(always)]
fn put_2x8_le(dst: &mut [u8], o: usize, src: &[u8], so: usize) {
    let a = u64::from_le_bytes([
        src[so],
        src[so + 1],
        src[so + 2],
        src[so + 3],
        src[so + 4],
        src[so + 5],
        src[so + 6],
        src[so + 7],
    ]);
    let b = u64::from_le_bytes([
        src[so + 8],
        src[so + 9],
        src[so + 10],
        src[so + 11],
        src[so + 12],
        src[so + 13],
        src[so + 14],
        src[so + 15],
    ]);
    dst[o..o + 8].copy_from_slice(&a.to_le_bytes());
    dst[o + 8..o + 16].copy_from_slice(&b.to_le_bytes());
}

/// Copies 16 bytes as two 8-byte slices (distinct LLVM IR from [`put_2x8_le`] so SimplifyCFG keeps direct slot offsets).
#[inline(always)]
fn put_2x8(dst: &mut [u8], o: usize, src: &[u8], so: usize) {
    dst[o..o + 8].copy_from_slice(&src[so..so + 8]);
    dst[o + 8..o + 16].copy_from_slice(&src[so + 8..so + 16]);
}

/// Hashes inner binary level `t` of `x` (sibling already loaded) into `parent`'s slot of `y` for level `t + 1`,
/// and loads level `t + 1`'s sibling `sibs[next_s..next_s + N]` into the opposite slot of `y`.
#[inline(always)]
fn bin_hash_and_load(x: &mut [u8; NB], y: &mut [u8; NB], sibs: &[u8], next_s: usize, node: u64, t: u8) -> u64 {
    let parent = node >> 1;
    set_b7(x, t);
    set_b8(x, parent as u32);
    if parent & 1 == 0 {
        sha256_to(&[&x[..PREFIX + 2 * N]], y, PREFIX);
        put_2x8_le(y, PREFIX + N, sibs, next_s);
    } else {
        sha256_to(&[&x[..PREFIX + 2 * N]], y, PREFIX + N);
        put_2x8(y, PREFIX, sibs, next_s);
    }
    parent
}

/// The two disjoint node buffers `x ∥ y` of `xy`.
#[inline(always)]
fn halves(xy: &mut [u8; 2 * NB]) -> (&mut [u8; NB], &mut [u8; NB]) {
    let (x, y) = xy.split_at_mut(NB);
    (x.try_into().unwrap(), y.try_into().unwrap())
}

/// Writes the same ADRS into both node buffers of `xy` (see [`set_adrs`]).
#[inline(always)]
fn set_adrs2(xy: &mut [u8; 2 * NB], typ: u8, layer: u8, index: u64) {
    set_adrs(&mut xy[..NB], typ, layer, index);
    set_adrs(&mut xy[NB..], typ, layer, index);
}

/// Inner binary level `t` of `xy = x ∥ y`, hashed from `x` when `t` is odd and from `y` when `t` is even.
#[inline(always)]
fn bin_level(xy: &mut [u8; 2 * NB], sibs: &[u8], next_s: usize, node: u64, t: usize) -> u64 {
    let (x, y) = halves(xy);
    if t % 2 == 1 {
        bin_hash_and_load(x, y, sibs, next_s, node, t as u8)
    } else {
        bin_hash_and_load(y, x, sibs, next_s, node, t as u8)
    }
}

/// Climbs `count` inner binary levels from level `t`, level `t + k` loading its next sibling from `sibs[k * N..]`.
#[inline(always)]
fn bin_levels(xy: &mut [u8; 2 * NB], sibs: &[u8], mut node: u64, t: usize, count: usize) -> u64 {
    let mut k = 0;
    while k + 2 <= count {
        node = bin_pair(xy, sibs, k * N, node, t + k);
        k += 2;
    }
    if k < count {
        node = bin_level(xy, sibs, k * N, node, t + k);
    }
    node
}

/// Climbs 2 consecutive inner binary tree levels (`t` and `t + 1`).
#[inline(always)]
fn bin_pair(xy: &mut [u8; 2 * NB], sibs: &[u8], s: usize, node: u64, t: usize) -> u64 {
    let node = bin_level(xy, sibs, s, node, t);
    bin_level(xy, sibs, s + N, node, t + 1)
}

/// Writes the hash of `x[..PREFIX] ∥ sb[..cut] ∥ x[PREFIX..PREFIX + N] ∥ sb[cut..]` to `out[o..o + 32]`, where
/// `sb = sibs[s..s + 3 * N]` holds the 3 siblings of `node` and `cut = N * (node mod 4)`.
#[inline(always)]
fn quat_hash(x: &[u8; NB], sibs: &[u8], s: usize, node: u64, out: &mut [u8], o: usize) {
    let sb = &sibs[s..s + 3 * N];
    let cut = N * ((node & 3) as usize);
    if cut == 0 {
        sha256_to(&[&x[..PREFIX + N], sb], out, o);
    } else if cut == 3 * N {
        sha256_to(&[&x[..PREFIX], sb, &x[PREFIX..PREFIX + N]], out, o);
    } else {
        sha256_to(&[&x[..PREFIX], &sb[..cut], &x[PREFIX..PREFIX + N], &sb[cut..]], out, o);
    }
}

/// Hashes inner quaternary level `t` of `x` with its 3 siblings at `sibs[s..s + 3 * N]` into `y[out_off..out_off + 32]`.
#[inline(always)]
fn quat_step(x: &mut [u8; NB], y: &mut [u8], sibs: &[u8], s: usize, node: u64, t: u8, out_off: usize) -> u64 {
    set_b7(x, t);
    set_b8(x, (node >> 2) as u32);
    quat_hash(x, sibs, s, node, y, out_off);
    node >> 2
}

/// Inner quaternary level `t` of `xy = x ∥ y`, hashed from `x` when `t` is odd and from `y` when `t` is even.
#[inline(always)]
fn quat_level(xy: &mut [u8; 2 * NB], sibs: &[u8], s: usize, node: u64, t: usize, out_off: usize) -> u64 {
    let (x, y) = halves(xy);
    if t % 2 == 1 {
        quat_step(x, y, sibs, s, node, t as u8, out_off)
    } else {
        quat_step(y, x, sibs, s, node, t as u8, out_off)
    }
}

/// Loads the sibling `sig[s..s + N]` of `node` into the other binary slot of `z`.
#[inline(always)]
fn load_sibling(z: &mut [u8; NB], sig: &[u8], s: usize, node: u64) {
    if node & 1 == 0 {
        put(z, PREFIX + N, sig, s);
    } else {
        put_2x8(z, PREFIX, sig, s);
    }
}

/// Hashes the binary top level `n` of `z`, whose two children are loaded, into `out[o..o + 32]`.
#[inline(always)]
fn bin_top(z: &mut [u8; NB], n: usize, node: u64, out: &mut [u8], o: usize) {
    set_b7(z, n as u8);
    set_b8(z, (node >> 1) as u32);
    sha256_to(&[&z[..PREFIX + 2 * N]], out, o);
}

/// Hashes the binary top level `n` of `z` into the child slot of `out_pair` for `(node >> 1) & 1` and copies its
/// top-level sibling `sig[s..s + N]` into the opposite slot of `out_pair`.
#[inline(always)]
fn bin_top_pair(z: &mut [u8; NB], n: usize, node: u64, sig: &[u8], s: usize, out_pair: &mut [u8; 3 * N]) {
    if (node >> 1) & 1 == 0 {
        bin_top(z, n, node, out_pair, 0);
        put_2x8_le(out_pair, N, sig, s);
    } else {
        bin_top(z, n, node, out_pair, N);
        put_2x8(out_pair, 0, sig, s);
    }
}

/// Climbs binary levels `t ..= n` with level `t`'s sibling already loaded in `xy`, writing level `n`'s 32-byte digest
/// to `out[o..o + 32]`.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
fn climb_bin_tail(xy: &mut [u8; 2 * NB], sig: &[u8], s: usize, node: u64, t: usize, n: usize, out: &mut [u8], o: usize) {
    let node = bin_levels(xy, &sig[s + N..], node, t, n - t);
    let (x, y) = halves(xy);
    if n % 2 == 1 {
        bin_top(x, n, node, out, o);
    } else {
        bin_top(y, n, node, out, o);
    }
}

/// Hashes levels `1 ..= n` of a tree with `q ≤ n` quaternary levels above the leaf at position `pos`, with siblings
/// at `sig[so..]`. Level `t` is hashed from `x` when `t` is odd and from `y` when `t` is even (`xy = x ∥ y`), each into
/// the other buffer. `x` holds the leaf at `PREFIX + N * (pos & 1)` when `q == 0 && n > 0`, at `PREFIX` otherwise. Writes the
/// 32-byte digest of level `n` to `out[o..o + 32]` (or copies `x[PREFIX..PREFIX + N]` to `out[o..o + N]` when
/// `n == 0`).
#[allow(clippy::too_many_arguments)]
#[inline(always)]
fn climb(xy: &mut [u8; 2 * NB], sig: &[u8], so: usize, pos: u64, q: usize, n: usize, out: &mut [u8], o: usize) {
    if n == 0 {
        put(out, o, xy, PREFIX);
        return;
    }
    let mut node = pos;
    let mut s = so;
    let mut t = 1;
    while t < q {
        node = quat_level(xy, sig, s, node, t, PREFIX);
        s += 3 * N;
        t += 1;
    }
    if n == q {
        let (x, y) = halves(xy);
        if n % 2 == 1 {
            quat_step(x, out, sig, s, node, n as u8, o);
        } else {
            quat_step(y, out, sig, s, node, n as u8, o);
        }
        return;
    }
    if q > 0 {
        node = quat_level(xy, sig, s, node, q, PREFIX + N * (((node >> 2) & 1) as usize));
        s += 3 * N;
        t += 1;
    }
    let (x, y) = halves(xy);
    if t % 2 == 1 {
        load_sibling(x, sig, s, node);
    } else {
        load_sibling(y, sig, s, node);
    }
    climb_bin_tail(xy, sig, s, node, t, n, out, o);
}

/// Chain step at position `p`: hashes `a`'s value into `b`'s value slot.
#[inline(always)]
fn chain_step(a: &mut [u8; NB], b: &mut [u8; NB], p: u8) {
    a[PREFIX - 1] = p;
    sha256_to(&[&a[..PREFIX + N]], b, PREFIX);
}

/// Walks one `w = 16` (`w1 = 15`) chain `i` from `c < 15` and writes its end to `dst[..32]`. Position `p` is hashed
/// from `u` when `p` is even and from `v` when `p` is odd (`uv = u ∥ v`).
#[inline(never)]
fn chain_w16(uv: &mut [u8; 2 * NB], src: &[u8; N], dst: &mut [u8; 32], i: u8, c: u64) {
    let (u, v) = halves(uv);
    set_b7(u, i);
    if c < 14 {
        set_b7(v, i);
        if c < 13 {
            if c < 12 {
                if c < 11 {
                    if c < 10 {
                        if c < 9 {
                            if c < 8 {
                                if c < 7 {
                                    if c < 6 {
                                        if c < 5 {
                                            if c < 4 {
                                                if c < 3 {
                                                    if c < 2 {
                                                        if c < 1 {
                                                            put(u, PREFIX, src, 0);
                                                            chain_step(u, v, 0);
                                                        } else {
                                                            put(v, PREFIX, src, 0);
                                                        }
                                                        chain_step(v, u, 1);
                                                    } else {
                                                        put(u, PREFIX, src, 0);
                                                    }
                                                    chain_step(u, v, 2);
                                                } else {
                                                    put(v, PREFIX, src, 0);
                                                }
                                                chain_step(v, u, 3);
                                            } else {
                                                put(u, PREFIX, src, 0);
                                            }
                                            chain_step(u, v, 4);
                                        } else {
                                            put(v, PREFIX, src, 0);
                                        }
                                        chain_step(v, u, 5);
                                    } else {
                                        put(u, PREFIX, src, 0);
                                    }
                                    chain_step(u, v, 6);
                                } else {
                                    put(v, PREFIX, src, 0);
                                }
                                chain_step(v, u, 7);
                            } else {
                                put(u, PREFIX, src, 0);
                            }
                            chain_step(u, v, 8);
                        } else {
                            put(v, PREFIX, src, 0);
                        }
                        chain_step(v, u, 9);
                    } else {
                        put(u, PREFIX, src, 0);
                    }
                    chain_step(u, v, 10);
                } else {
                    put(v, PREFIX, src, 0);
                }
                chain_step(v, u, 11);
            } else {
                put(u, PREFIX, src, 0);
            }
            chain_step(u, v, 12);
        } else {
            put(v, PREFIX, src, 0);
        }
        chain_step(v, u, 13);
    } else {
        put(u, PREFIX, src, 0);
    }
    u[PREFIX - 1] = 14;
    sha256_to(&[&u[..PREFIX + N]], dst, 0);
}

/// Walks chain `i` from `src[so..]` through positions `c ..= w1 − 1` and writes its end to `dst[do_off..]`.
/// `uv = u ∥ v`; `u` and `v` carry `PK.seed′ ∥ ADRS(WOTS_HASH, j, g)` with bytes `N + 8 .. N + 11` zero (`w1 ≤ 255`); position `p`
/// is hashed from `u` when `p` is even and from `v` when `p` is odd (`w1 − 1` is even).
#[allow(clippy::too_many_arguments)]
#[inline(always)]
fn chain_into(
    uv: &mut [u8; 2 * NB],
    src: &[u8],
    so: usize,
    i: usize,
    c: u64,
    w1: u64,
    dst: &mut [u8],
    do_off: usize,
) {
    if c == w1 {
        put(dst, do_off, src, so);
    } else if w1 == 15 {
        chain_w16(uv, src[so..so + N].try_into().unwrap(), (&mut dst[do_off..do_off + 32]).try_into().unwrap(), i as u8, c);
    } else {
        let last = w1 - 1;
        let (u, v) = halves(uv);
        set_b7(u, i as u8);
        set_b7(v, i as u8);
        if c % 2 == 0 {
            put(u, PREFIX, src, so);
        } else {
            put(v, PREFIX, src, so);
        }
        let mut p = c;
        while p < last {
            if p % 2 == 0 {
                chain_step(u, v, p as u8);
            } else {
                chain_step(v, u, p as u8);
            }
            p += 1;
        }
        u[PREFIX - 1] = last as u8;
        sha256_to(&[&u[..PREFIX + N]], dst, do_off);
    }
}

/// Walks `w = 16` chain `i` from `src[k * N..]` into `work`'s `buf` slot `PREFIX + i * N`, its start digit the top 4
/// bits of `w`; returns `w << 4`.
#[inline(always)]
fn wots_one(work: &mut [u8; WORK], src: &[u8], k: usize, i: usize, w: u64) -> u64 {
    let (uv_s, buf) = work.split_at_mut(2 * NB);
    let uv: &mut [u8; 2 * NB] = uv_s.try_into().unwrap();
    chain_into(uv, src, k * N, i, w >> 60, 15, buf, PREFIX + i * N);
    w << 4
}

/// Walks 16 consecutive `w = 16` WOTS chains starting at index `START`, their start digits read from the top of `w`.
#[inline(never)]
fn wots_word16<const START: usize>(work: &mut [u8; WORK], src: &[u8; 16 * N], mut w: u64) {
    w = wots_one(work, src, 0, START, w);
    w = wots_one(work, src, 1, START + 1, w);
    w = wots_one(work, src, 2, START + 2, w);
    w = wots_one(work, src, 3, START + 3, w);
    w = wots_one(work, src, 4, START + 4, w);
    w = wots_one(work, src, 5, START + 5, w);
    w = wots_one(work, src, 6, START + 6, w);
    w = wots_one(work, src, 7, START + 7, w);
    w = wots_one(work, src, 8, START + 8, w);
    w = wots_one(work, src, 9, START + 9, w);
    w = wots_one(work, src, 10, START + 10, w);
    w = wots_one(work, src, 11, START + 11, w);
    w = wots_one(work, src, 12, START + 12, w);
    w = wots_one(work, src, 13, START + 13, w);
    w = wots_one(work, src, 14, START + 14, w);
    wots_one(work, src, 15, START + 15, w);
}

/// Checks that the remaining chain steps sum to `T` (digits sum to `l·(w − 1) − T`), then walks the `l` chains into `work`'s `buf[PREFIX..]`.
#[inline(always)]
fn wots_layer(p: &Params, work: &mut [u8; WORK], sig: &[u8], o: usize, j: usize, g: u64, cd: &[u8; 32]) -> bool {
    let (lgw, l) = (p.wots_bits as usize, p.wots_chains as usize);
    let cw = words(cd);
    if wots_sum(&cw, l, lgw) != p.wots_steps as u32 {
        return false;
    }
    set_adrs2((&mut work[..2 * NB]).try_into().unwrap(), WOTS_HASH, j as u8, g);
    match (lgw, l) {
        (4, 32) => {
            wots_word16::<0>(work, sig[o + 4..o + 4 + 16 * N].try_into().unwrap(), cw[0]);
            wots_word16::<16>(work, sig[o + 4 + 16 * N..o + 4 + 32 * N].try_into().unwrap(), cw[1]);
        }
        _ => {
            let w1 = (1u64 << lgw) - 1;
            let (xy_s, buf) = work.split_at_mut(2 * NB);
            let xy: &mut [u8; 2 * NB] = xy_s.try_into().unwrap();
            let mut i = 0;
            while i < l {
                chain_into(xy, sig, o + 4 + N * i, i, bits(&cw, i * lgw, lgw), w1, buf, PREFIX + N * i);
                i += 1;
            }
        }
    }
    true
}

/// Layer `j` with WOTS key `g`, its signature part at `sig[o..]` and `P_j` (`plen` bytes) in `buf`. Leaves
/// `P_{j+1}` in `buf[PREFIX..]` below the top layer and the root in `buf[..N]` at the top. False on a wrong step sum.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
fn layer(
    p: &Params,
    work: &mut [u8; WORK],
    sig: &[u8],
    o: usize,
    j: usize,
    g: u64,
    plen: usize,
) -> bool {
    let l = p.wots_chains as usize;
    let (h, q) = (p.tree_heights[j] as usize, p.tree_quat[j] as usize);
    let cd = {
        let buf = &mut work[2 * NB..];
        set_adrs(buf, WOTS_DIGEST, j as u8, g);
        buf[PREFIX + plen..PREFIX + plen + 4].copy_from_slice(&sig[o..o + 4]);
        sha256(&[&buf[..PREFIX + plen + 4]])
    };
    if !wots_layer(p, work, sig, o, j, g, &cd) {
        return false;
    }
    let (xy_s, buf) = work.split_at_mut(2 * NB);
    let xy: &mut [u8; 2 * NB] = xy_s.try_into().unwrap();
    let leaf = g % (1u64 << h);
    set_adrs2(xy, TREE, j as u8, g >> h);
    buf[N] = WOTS_PK;
    let n = if j + 1 < p.layers as usize { h - q - 1 } else { h - q };
    let so = o + 4 + N * l;
    let leaf_off = if (q == 0) & (n > 0) { PREFIX + N * ((leaf & 1) as usize) } else { PREFIX };
    sha256_to(&[&buf[..PREFIX + N * l]], xy, leaf_off);
    if j + 1 < p.layers as usize {
        let top = ((leaf >> (h - 1)) % 2) as usize;
        climb(xy, sig, so, leaf, q, n, buf, PREFIX + N * top);
        put(buf, PREFIX + N * (1 - top), sig, so + N * (h + q - 1));
    } else {
        climb(xy, sig, so, leaf, q, n, buf, 0);
    }
    true
}

/// Verifies one FORS tree of height 15 with no quaternary level at leaf index `pos`, writing the two root children
/// to `out_pair[..32]` (plus a 16-byte hash tail).
#[inline(never)]
fn fors_tree15(xy: &mut [u8; 2 * NB], tree_sig: &[u8; 16 * N], pos: u64, out_pair: &mut [u8; 3 * N]) {
    set_b7(&mut xy[NB..], 0);
    set_b8(&mut xy[NB..], pos as u32);
    put(xy, NB + PREFIX, tree_sig, 0);
    let (x, y) = halves(xy);
    if pos & 1 == 0 {
        sha256_to(&[&y[..PREFIX + N]], x, PREFIX);
        put_2x8_le(x, PREFIX + N, tree_sig, N);
    } else {
        sha256_to(&[&y[..PREFIX + N]], x, PREFIX + N);
        put_2x8(x, PREFIX, tree_sig, N);
    }
    let mut node = pos;
    node = bin_pair(xy, tree_sig, 2 * N, node, 1);
    node = bin_pair(xy, tree_sig, 4 * N, node, 3);
    node = bin_pair(xy, tree_sig, 6 * N, node, 5);
    node = bin_pair(xy, tree_sig, 8 * N, node, 7);
    node = bin_pair(xy, tree_sig, 10 * N, node, 9);
    node = bin_pair(xy, tree_sig, 12 * N, node, 11);
    node = bin_level(xy, tree_sig, 14 * N, node, 13);
    let (_, y) = halves(xy);
    bin_top_pair(y, 14, node, tree_sig, 15 * N, out_pair);
}

/// Verifies one FORS tree of height `a` with `fq` quaternary levels at `pos`, writing its two root children to `buf[bo..]`.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
fn fors_tree(xy: &mut [u8; 2 * NB], sig: &[u8], o: usize, pos: u64, a: usize, fq: usize, buf: &mut [u8], bo: usize) {
    match (fq, a) {
        (0, 15) => fors_tree15(xy, sig[o..o + 16 * N].try_into().unwrap(), pos, (&mut buf[bo..bo + 3 * N]).try_into().unwrap()),
        _ => {
            let fn_levels = a - fq - 1;
            set_b7(&mut xy[NB..], 0);
            set_b8(&mut xy[NB..], pos as u32);
            put(xy, NB + PREFIX, sig, o);
            let pure_bin = (fq == 0) & (fn_levels > 0);
            let leaf_off = if pure_bin { PREFIX + N * ((pos & 1) as usize) } else { PREFIX };
            let (x, y) = halves(xy);
            sha256_to(&[&y[..PREFIX + N]], x, leaf_off);
            let top = ((pos >> (a - 1)) % 2) as usize;
            climb(xy, sig, o + N, pos, fq, fn_levels, buf, bo + N * top);
            put(buf, bo + N * (1 - top), sig, o + N * (a + fq));
        }
    }
}

/// Verifies `sig` on `msg` under `ctx` and public key `pk`. Any valid `p` is accepted; security is claimed only for
/// the named sets [`sets::B_SLH_DSA_128`] and [`sets::B32_37`] (see [`Params`]).
#[inline(always)]
pub fn verify(p: &Params, pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    if !p.is_valid() || ctx.len() > 255 || sig.len() != p.signature_len() {
        return false;
    }
    let (k, a, fq, z) = (p.fors_trees as usize, p.fors_height as usize, p.fors_quat as usize, p.zero_bits as usize);
    let h = p.height() as usize;
    let seed = bound_seed(p, pk);
    let md_raw = message_digest(&seed, pk, ctx, msg, sig);
    let wd = words(&md_raw);
    if z > 0 && bits(&wd, k * a + h, z) != 0 {
        return false;
    }
    let idx = bits(&wd, k * a, h);
    let mut work = [0u8; WORK];
    let (xy_s, buf) = work.split_at_mut(2 * NB);
    let xy: &mut [u8; 2 * NB] = xy_s.try_into().unwrap();
    put(buf, 0, &seed, 0);
    put(xy, 0, &seed, 0);
    put(xy, NB, &seed, 0);

    let fsz = N * (1 + a + fq);
    set_adrs2(xy, FORS_TREE, 0, idx);
    let mut i = 0;
    let mut o = 20;
    let mut bo = PREFIX;
    while i < k {
        let leaf = bits(&wd, i * a, a);
        let pos = ((i as u64) << a) | leaf;
        fors_tree(xy, sig, o, pos, a, fq, buf, bo);
        i += 1;
        o += fsz;
        bo += 2 * N;
    }

    let d = p.layers as usize;
    let l = p.wots_chains as usize;
    let o0 = 20 + k * fsz;
    if !layer(p, &mut work, sig, o0, 0, idx, 2 * N * k) {
        return false;
    }
    if d == 2 {
        let h0 = p.tree_heights[0] as usize;
        let o1 = o0 + 4 + N * l + N * (h0 + p.tree_quat[0] as usize);
        if !layer(p, &mut work, sig, o1, 1, idx >> h0, 2 * N) {
            return false;
        }
    }
    work[2 * NB..2 * NB + N] == pk[N..]
}
