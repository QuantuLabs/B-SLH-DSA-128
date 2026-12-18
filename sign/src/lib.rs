//! SLH-DSA-128B signer (host only).

mod lanes;

use hmac::{Hmac, Mac};
use lanes::{block44, trunc4, State};
use rayon::prelude::*;
use sha2::Sha256;
use slh_dsa_fv::hash::*;
use slh_dsa_fv::{bits, verify, words, wots_sum, Params};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Mutex;
use zeroize::Zeroizing;

type Node = [u8; N];
/// Tree levels, lowest first.
type Levels = Vec<Vec<Node>>;

/// Counters tried per claim in a counter search.
const CHUNK: u64 = 1 << 10;
/// Fewest tree nodes hashed per parallel task.
const NODES_PER_TASK: usize = 64;
/// Fewest top-tree leaves per parallel task at key generation.
const LEAVES_PER_TASK: u64 = 64;
/// FORS leaves hashed per pass, unless one tree has more.
const FORS_PASS: u64 = 1 << 18;
/// Largest level of the top tree kept by a `Signer`.
const CACHE: u64 = 1 << 20;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SignError {
    /// The context is longer than 255 bytes.
    ContextTooLong,
    /// A randomizer or WOTS+C counter search found no value in its range.
    SearchExhausted,
    /// The signature failed its own verification and was withheld.
    SelfCheckFailed,
}

impl core::fmt::Display for SignError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            SignError::ContextTooLong => "context longer than 255 bytes",
            SignError::SearchExhausted => "counter search exhausted",
            SignError::SelfCheckFailed => "signature failed its own verification",
        })
    }
}

impl std::error::Error for SignError {}

/// Height and quaternary levels of a tree.
#[derive(Clone, Copy)]
struct Shape {
    h: usize,
    q: usize,
}

impl Shape {
    /// Levels above the leaves.
    fn levels(self) -> usize {
        self.h - self.q
    }

    /// `s(t)`: the node of level `t` above leaf `p` is `p >> s(t)`.
    fn s(self, t: usize) -> usize {
        if t <= self.q {
            2 * t
        } else {
            self.q + t
        }
    }

    /// Children of a node of level `t ≥ 1`.
    fn arity(self, t: usize) -> usize {
        if t <= self.q {
            4
        } else {
            2
        }
    }
}

/// A secret key with the public upper levels of its top tree.
pub struct Signer {
    p: Params,
    sk_seed: Zeroizing<[u8; 16]>,
    sk_prf: Zeroizing<[u8; 16]>,
    pk_seed: [u8; 16],
    /// `PK.seed′`, the seed of every hash input.
    seed: [u8; 16],
    /// Levels `cut ..= L` of the top tree.
    top: Levels,
    /// Lowest level of the top tree with at most `CACHE` nodes.
    cut: usize,
}

impl Signer {
    /// Key generation, or rebuilding the signer of an existing key.
    pub fn new(params: &Params, sk_seed: [u8; 16], sk_prf: [u8; 16], pk_seed: [u8; 16]) -> Self {
        assert!(params.is_valid(), "invalid parameters");
        let mut pre = [0u8; PREFIX];
        pre[..N].copy_from_slice(&pk_seed);
        set_adrs(&mut pre, PARAMS, 0, 1);
        let mut s = Signer {
            p: *params,
            sk_seed: Zeroizing::new(sk_seed),
            sk_prf: Zeroizing::new(sk_prf),
            pk_seed,
            seed: trunc(sha256_uncounted(&[&pre, &params.encode()])),
            top: Vec::new(),
            cut: 0,
        };
        let j = params.layers as usize - 1;
        let sh = s.shape(j);
        let cut = (0..=sh.levels()).find(|&t| 1u64 << (sh.h - sh.s(t)) <= CACHE).unwrap();
        let group = (1u64 << sh.s(cut)).max(LEAVES_PER_TASK).min(1 << sh.h);
        let base = (0..(1u64 << sh.h) / group)
            .into_par_iter()
            .flat_map_iter(|m| s.tree_part(j, 0, m * group, group, cut).swap_remove(cut))
            .collect();
        let top = build(base, sh, cut, sh.levels(), |t, m, c| s.nodes4(TREE, j as u8, 0, t, m, c));
        s.top = top;
        s.cut = cut;
        s
    }

    pub fn public_key(&self) -> [u8; 32] {
        let mut pk = [0u8; 32];
        pk[..N].copy_from_slice(&self.pk_seed);
        pk[N..].copy_from_slice(&self.top.last().unwrap()[0]);
        pk
    }

    /// `rand = None` signs deterministically (rand = PK.seed). The signature is verified before it is returned.
    pub fn sign(&self, ctx: &[u8], msg: &[u8], rand: Option<[u8; 16]>) -> Result<Vec<u8>, SignError> {
        if ctx.len() > 255 {
            return Err(SignError::ContextTooLong);
        }
        let sig = rayon::scope(|_| self.sign_unchecked(ctx, msg, rand.unwrap_or(self.pk_seed)))?;
        if !verify(&self.p, &self.public_key(), ctx, msg, &sig) {
            return Err(SignError::SelfCheckFailed);
        }
        Ok(sig)
    }

    fn sign_unchecked(&self, ctx: &[u8], msg: &[u8], rand: [u8; 16]) -> Result<Vec<u8>, SignError> {
        let p = &self.p;
        let pk = self.public_key();
        let (k, a, fq, z) = (p.fors_trees as usize, p.fors_height as usize, p.fors_quat as usize, p.zero_bits as usize);
        let h = p.height() as usize;

        let mut found = None;
        for outer in 0..=u32::MAX {
            let r = self.randomizer(&rand, outer, ctx, msg);
            let mut st = State::new();
            st.update(&self.prefix(MSG_DIGEST, 0, 0));
            st.update(&r);
            st.update(&pk[N..]);
            st.update(&[0, ctx.len() as u8]);
            st.update(ctx);
            st.update(msg);
            let s = st.search();
            found = grind(|c| {
                let d = s.hash4(c as u32);
                [0, 1, 2, 3].map(|i| {
                    let d = words(&d[i]);
                    (z == 0 || bits(&d, k * a + h, z) == 0).then_some((r, c as u32 + i as u32, d))
                })
            });
            if found.is_some() {
                break;
            }
        }
        let (r, ctr, md) = found.ok_or(SignError::SearchExhausted)?;
        let idx = bits(&md, k * a, h);

        let mut sig = Vec::with_capacity(p.signature_len());
        sig.extend_from_slice(&r);
        sig.extend_from_slice(&ctr.to_be_bytes());
        let fsh = Shape { h: a, q: fq };
        let fl = fsh.levels();
        let group = ((FORS_PASS >> a) as usize).clamp(1, k);
        let mut pj = Vec::with_capacity(2 * N * k);
        for i0 in (0..k).step_by(group) {
            let n = group.min(k - i0);
            let lv = part(
                fsh,
                (i0 as u64) << a,
                (n as u64) << a,
                fl - 1,
                |x| self.fors_leaves(idx, x),
                |t, m, c| self.nodes4(FORS_TREE, 0, idx, t, m, c),
            );
            for i in i0..i0 + n {
                let x = bits(&md, i * a, a);
                sig.extend_from_slice(&self.fors_sk(idx, ((i as u64) << a) | x));
                auth(fsh, (((i - i0) as u64) << a) | x, |t, m| lv[t][m as usize], &mut sig);
            }
            pj.extend_from_slice(lv[fl - 1].as_flattened());
        }

        let (lgw, l) = (p.wots_bits as usize, p.wots_chains as usize);
        let d = p.layers as usize;
        let mut g = idx;
        for j in 0..d {
            let sh = self.shape(j);
            let (leaf, tree) = (g % (1 << sh.h), g >> sh.h);
            let mut st = State::new();
            st.update(&self.prefix(WOTS_DIGEST, j as u8, g));
            st.update(&pj);
            let s = st.search();
            let (ctr, cw) = grind(|c| {
                let d = s.hash4(c as u32);
                [0, 1, 2, 3].map(|i| {
                    let cw = words(&d[i]);
                    (wots_sum(&cw, l, lgw) == p.wots_steps as u32).then_some((c as u32 + i as u32, cw))
                })
            })
            .ok_or(SignError::SearchExhausted)?;
            sig.extend_from_slice(&ctr.to_be_bytes());
            for i in 0..l {
                let v = self.chain(j as u8, g, i as u8, self.wots_sk(j as u8, g, i as u8), 0, bits(&cw, i * lgw, lgw));
                sig.extend_from_slice(&v);
            }
            if j + 1 < d {
                let lv = self.tree_part(j, tree, 0, 1 << sh.h, sh.levels() - 1);
                auth(sh, leaf, |t, m| lv[t][m as usize], &mut sig);
                pj = lv[sh.levels() - 1].as_flattened().to_vec();
            } else {
                let first = (leaf >> sh.s(self.cut)) << sh.s(self.cut);
                let sub = self.tree_part(j, 0, first, 1 << sh.s(self.cut), self.cut);
                let get = |t: usize, m: u64| {
                    if t >= self.cut {
                        self.top[t - self.cut][m as usize]
                    } else {
                        sub[t][(m - (first >> sh.s(t))) as usize]
                    }
                };
                auth(sh, leaf, get, &mut sig);
            }
            g = tree;
        }
        Ok(sig)
    }

    fn shape(&self, j: usize) -> Shape {
        Shape { h: self.p.tree_heights[j] as usize, q: self.p.tree_quat[j] as usize }
    }

    /// `Trunc16(HMAC-SHA-256(SK.prf, rand ∥ outer ∥ 0x00 ∥ len(ctx) ∥ ctx ∥ M))`.
    fn randomizer(&self, rand: &[u8; 16], outer: u32, ctx: &[u8], msg: &[u8]) -> Node {
        let mut mac = Hmac::<Sha256>::new_from_slice(self.sk_prf.as_slice()).unwrap();
        mac.update(rand);
        mac.update(&outer.to_be_bytes());
        mac.update(&[0, ctx.len() as u8]);
        mac.update(ctx);
        mac.update(msg);
        mac.finalize().into_bytes()[..N].try_into().unwrap()
    }

    /// `PK.seed′ ∥ ADRS` with bytes 7..12 zero.
    fn prefix(&self, typ: u8, layer: u8, index: u64) -> [u8; PREFIX] {
        let mut pre = [0u8; PREFIX];
        pre[..N].copy_from_slice(&self.seed);
        set_adrs(&mut pre, typ, layer, index);
        pre
    }

    /// One hash call `Trunc16(SHA-256(PK.seed′ ∥ ADRS ∥ payload))`.
    fn h(&self, typ: u8, layer: u8, index: u64, b7: u8, b8: u32, payload: &[u8]) -> Node {
        let mut pre = self.prefix(typ, layer, index);
        set_b7(&mut pre, b7);
        set_b8(&mut pre, b8);
        sha256_uncounted(&[&pre, payload])[..N].try_into().unwrap()
    }

    fn fors_sk(&self, g0: u64, pos: u64) -> Node {
        self.h(FORS_PRF, 0, g0, 0, pos as u32, &self.sk_seed[..])
    }

    fn wots_sk(&self, j: u8, g: u64, i: u8) -> Node {
        self.h(WOTS_PRF, j, g, i, 0, &self.sk_seed[..])
    }

    /// Applies the chain steps for positions `start .. start + steps` to `v`.
    fn chain(&self, j: u8, g: u64, i: u8, mut v: Node, start: u64, steps: u64) -> Node {
        for pos in start..start + steps {
            v = self.h(WOTS_HASH, j, g, i, pos as u32, &v);
        }
        v
    }

    /// `PK.seed′ ∥ ADRS`.
    fn pre(&self, typ: u8, layer: u8, index: u64, b7: u8, b8: u32) -> [u8; PREFIX] {
        let mut p = self.prefix(typ, layer, index);
        set_b7(&mut p, b7);
        set_b8(&mut p, b8);
        p
    }

    /// `PK.seed′ ∥ ADRS ∥ payload` in `L` bytes.
    fn input<const L: usize>(&self, typ: u8, layer: u8, index: u64, b7: u8, b8: u32, payload: &[u8]) -> [u8; L] {
        let mut b = [0u8; L];
        b[..PREFIX].copy_from_slice(&self.pre(typ, layer, index, b7, b8));
        b[PREFIX..].copy_from_slice(payload);
        b
    }

    /// The WOTS public keys (leaves) of the keys `g` of layer `j`.
    fn wots_leaves(&self, j: u8, g: [u64; 4]) -> [Node; 4] {
        let (w1, l) = ((1u32 << self.p.wots_bits) - 1, self.p.wots_chains as usize);
        let mut ends = [[0u8; PREFIX + N * 128]; 4];
        for (e, &gi) in ends.iter_mut().zip(&g) {
            e[..PREFIX].copy_from_slice(&self.prefix(WOTS_PK, j, gi));
        }
        for i in 0..l {
            let sk = trunc4(&g.map(|gi| block44(&self.pre(WOTS_PRF, j, gi, i as u8, 0), &self.sk_seed)));
            let mut b = [0, 1, 2, 3].map(|x| block44(&self.pre(WOTS_HASH, j, g[x], i as u8, 0), &sk[x]));
            for pos in 0..w1 {
                for bx in &mut b {
                    set_b8(bx, pos);
                }
                let v = trunc4(&b);
                for (bx, vx) in b.iter_mut().zip(&v) {
                    bx[PREFIX..PREFIX + N].copy_from_slice(vx);
                }
            }
            for (e, bx) in ends.iter_mut().zip(&b) {
                e[PREFIX + N * i..PREFIX + N * (i + 1)].copy_from_slice(&bx[PREFIX..PREFIX + N]);
            }
        }
        let n = PREFIX + N * l;
        State::new().finish4([&ends[0][..n], &ends[1][..n], &ends[2][..n], &ends[3][..n]]).map(trunc)
    }

    /// The FORS leaves at positions `x` of instance `g0`.
    fn fors_leaves(&self, g0: u64, x: [u64; 4]) -> [Node; 4] {
        let sk = trunc4(&x.map(|xi| block44(&self.pre(FORS_PRF, 0, g0, 0, xi as u32), &self.sk_seed)));
        trunc4(&[0, 1, 2, 3].map(|i| block44(&self.pre(FORS_TREE, 0, g0, 0, x[i] as u32), &sk[i])))
    }

    /// Nodes `m` of level `t` of a tree (type 2) or FORS instance (type 3) from their children `c`.
    fn nodes4(&self, typ: u8, layer: u8, index: u64, t: usize, m: [u64; 4], c: [&[u8]; 4]) -> [Node; 4] {
        if c[0].len() == 4 * N {
            h4(|i| self.input::<{ PREFIX + 4 * N }>(typ, layer, index, t as u8, m[i] as u32, c[i]))
        } else {
            h4(|i| self.input::<{ PREFIX + 2 * N }>(typ, layer, index, t as u8, m[i] as u32, c[i]))
        }
    }

    /// Levels `0 ..= to` of tree `tree` of layer `j` above its `count` leaves from `first`.
    fn tree_part(&self, j: usize, tree: u64, first: u64, count: u64, to: usize) -> Levels {
        let sh = self.shape(j);
        part(
            sh,
            first,
            count,
            to,
            |x| self.wots_leaves(j as u8, x.map(|x| (tree << sh.h) | x)),
            |t, m, c| self.nodes4(TREE, j as u8, tree, t, m, c),
        )
    }
}

/// `Trunc16(SHA-256(input(i)))` for `i < 4`, hashed together.
fn h4<const L: usize>(input: impl Fn(usize) -> [u8; L]) -> [Node; 4] {
    lanes::hash4(&[0, 1, 2, 3].map(input)).map(trunc)
}

fn trunc(d: [u8; 32]) -> Node {
    d[..N].try_into().unwrap()
}

/// Value at the smallest counter below 2^32 for which `f` returns one; `f(x)` tests the counters `x .. x + 4`.
/// The threads of the pool claim chunks of counters in increasing order until a chunk starts above the
/// smallest hit found.
fn grind<T: Send>(f: impl Fn(u64) -> [Option<T>; 4] + Sync) -> Option<T> {
    let next = AtomicU64::new(0);
    let bound = AtomicU64::new(1 << 32);
    let best = Mutex::new(None);
    (0..rayon::current_num_threads()).into_par_iter().for_each(|_| loop {
        let c = next.fetch_add(CHUNK, Ordering::Relaxed);
        if c >= bound.load(Ordering::Relaxed) {
            break;
        }
        if let Some((x, v)) = (c..c + CHUNK).step_by(4).find_map(|x| f(x).into_iter().zip(x..).find_map(|(v, y)| v.map(|v| (y, v)))) {
            let mut b = best.lock().unwrap();
            if b.as_ref().is_none_or(|&(y, _)| x < y) {
                bound.fetch_min(x, Ordering::Relaxed);
                *b = Some((x, v));
            }
        }
    });
    best.into_inner().unwrap().map(|(_, v)| v)
}

/// Levels `from + 1 ..= to` of a tree of shape `sh` above `base`, the nodes of level `from` from index 0;
/// `node(t, m, children)` hashes the nodes `m[i]` of level `t` from `children[i]`.
fn build(base: Vec<Node>, sh: Shape, from: usize, to: usize, node: impl Fn(usize, [u64; 4], [&[u8]; 4]) -> [Node; 4] + Sync) -> Levels {
    let mut lv = vec![base];
    for t in from + 1..=to {
        let ar = sh.arity(t);
        let prev = lv.last().unwrap();
        let n = prev.len() / ar;
        let mut next = prev
            .par_chunks(4 * ar)
            .with_min_len(NODES_PER_TASK / 4)
            .enumerate()
            .map(|(q, c)| {
                let m = [0, 1, 2, 3].map(|i| i.min(c.len() / ar - 1));
                node(t, m.map(|i| (4 * q + i) as u64), m.map(|i| c[ar * i..ar * (i + 1)].as_flattened()))
            })
            .collect::<Vec<_>>()
            .into_flattened();
        next.truncate(n);
        lv.push(next);
    }
    lv
}

/// Levels `0 ..= to` above the `count` leaves from position `first` (a multiple of `2^s(to)`); `leaf(x)` and
/// `node(t, m, children)` take four positions or node indexes in the whole tree. Level `t` is indexed from
/// `first >> s(t)`.
fn part(
    sh: Shape,
    first: u64,
    count: u64,
    to: usize,
    leaf: impl Fn([u64; 4]) -> [Node; 4] + Sync,
    node: impl Fn(usize, [u64; 4], [&[u8]; 4]) -> [Node; 4] + Sync,
) -> Levels {
    let mut leaves = (0..count.div_ceil(4))
        .into_par_iter()
        .map(|q| leaf([0, 1, 2, 3].map(|i| (first + 4 * q + i).min(first + count - 1))))
        .collect::<Vec<_>>()
        .into_flattened();
    leaves.truncate(count as usize);
    build(leaves, sh, 0, to, |t, m, c| node(t, m.map(|m| (first >> sh.s(t)) + m), c))
}

/// Appends the siblings of leaf `pos` at levels `1 ..= L`, in increasing position; `get(t, m)` is node `m` of
/// level `t`.
fn auth(sh: Shape, pos: u64, get: impl Fn(usize, u64) -> Node, out: &mut Vec<u8>) {
    for t in 1..=sh.levels() {
        let ar = sh.arity(t) as u64;
        let me = pos >> sh.s(t - 1);
        let first = me / ar * ar;
        for m in first..first + ar {
            if m != me {
                out.extend_from_slice(&get(t - 1, m));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn faulty_signature_is_withheld() {
        let mut s = Signer::new(&slh_dsa_fv::sets::TOY_A, [1; 16], [2; 16], [3; 16]);
        assert!(s.sign(b"", b"m", None).is_ok());
        let below_root = s.top.len() - 1;
        s.top[..below_root].iter_mut().flatten().for_each(|n| n[0] ^= 1);
        assert_eq!(s.sign(b"", b"m", None), Err(SignError::SelfCheckFailed));
    }
}
