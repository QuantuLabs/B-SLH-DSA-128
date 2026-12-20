//! B-SLH-DSA-128 signer (host only).

mod lanes;

use lanes::{block44, step, step4, Search, State};
use rayon::prelude::*;
use b_slh_dsa_128::hash::*;
use b_slh_dsa_128::{bits, verify, words, wots_sum, Params};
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
    /// The random source gave no bytes for a hedged signature.
    RandomUnavailable,
    /// A randomizer or WOTS+C counter search found no value in its range.
    SearchExhausted,
    /// A value computed twice differed, a WOTS+C counter was not the smallest, or the signature did not verify;
    /// no signature was released.
    SelfCheckFailed,
}

impl core::fmt::Display for SignError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            SignError::ContextTooLong => "context longer than 255 bytes",
            SignError::RandomUnavailable => "random source unavailable",
            SignError::SearchExhausted => "counter search exhausted",
            SignError::SelfCheckFailed => "signing check failed",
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
    ///
    /// # Panics
    ///
    /// Panics if [`Params::is_valid`] returns false.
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
            .flat_map_iter(|m| s.tree_part(j, 0, m * group, group, cut, false).swap_remove(cut))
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

    /// Signs `msg` under the context `ctx`, hedged with 16 fresh random bytes when `rand` is `None`, with `rand`
    /// otherwise; `Some(PK.seed)` signs deterministically. Hedged signing of one message twice normally gives two
    /// different signatures, but not always.
    ///
    /// Each attempt computes a new `R`: one attempt, and one more each time the message counter search runs out
    /// (probability below 2^−369, see "Signing" in SPEC), at most 2^32 in all. A call refused before its first
    /// attempt (a context over 255 bytes, no random bytes) computes none. Every computation of `R` counts against
    /// the key's signature budget, failed calls included. This API keeps no count and cannot reserve inside a call:
    /// the caller bounds the total across all copies of the key.
    ///
    /// No signature is released unless `P_0`, and `P_1` when there are two layers, computed twice agree, each
    /// WOTS+C counter is the first for which the remaining chain steps sum to `T`, and the signature verifies.
    pub fn sign(&self, ctx: &[u8], msg: &[u8], rand: Option<[u8; 16]>) -> Result<Vec<u8>, SignError> {
        let rand = Zeroizing::new(rand);
        if ctx.len() > 255 {
            return Err(SignError::ContextTooLong);
        }
        let mut r = Zeroizing::new([0u8; 16]);
        match &*rand {
            Some(x) => r.copy_from_slice(x),
            None => getrandom::getrandom(&mut r[..]).map_err(|_| SignError::RandomUnavailable)?,
        }
        let mut sig = self.signature(ctx, msg, &r)?;
        if !verify(&self.p, &self.public_key(), ctx, msg, &sig) {
            return Err(SignError::SelfCheckFailed);
        }
        Ok(core::mem::take(&mut *sig))
    }

    fn signature(&self, ctx: &[u8], msg: &[u8], rand: &[u8; 16]) -> Result<Zeroizing<Vec<u8>>, SignError> {
        let p = &self.p;
        let pk = self.public_key();
        let (k, a, z) = (p.fors_trees as usize, p.fors_height as usize, p.zero_bits as usize);
        let h = p.height() as usize;

        let mut found = None;
        for outer in 0..=u32::MAX {
            let r = self.randomizer(rand, outer, ctx, msg);
            let mut st = State::new();
            st.update(&self.prefix(MSG_DIGEST, 0, 0));
            st.update(&r);
            st.update(&pk[N..]);
            st.update(&[0, ctx.len() as u8]);
            st.update(ctx);
            st.update(msg);
            let s = st.search();
            found = grind(|c| {
                let d = s.hash4([0, 1, 2, 3].map(|i| c as u32 + i));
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

        let mut sig = Zeroizing::new(Vec::with_capacity(p.signature_len()));
        sig.extend_from_slice(&r);
        sig.extend_from_slice(&ctr.to_be_bytes());
        let mut pj = self.fors(idx, &md, Some(&mut sig), false);
        if self.fors(idx, &md, None, true) != pj {
            return Err(SignError::SelfCheckFailed);
        }

        let (lgw, l) = (p.wots_bits as usize, p.wots_chains as usize);
        let d = p.layers as usize;
        let mut g = idx;
        for j in 0..d {
            let sh = self.shape(j);
            let (leaf, tree) = (g % (1 << sh.h), g >> sh.h);
            let s = self.wots_search(j, g, &pj);
            let (ctr, cw) = grind(|c| {
                let d = s.hash4([0, 1, 2, 3].map(|i| c as u32 + i));
                [0, 1, 2, 3].map(|i| {
                    let cw = words(&d[i]);
                    (wots_sum(&cw, l, lgw) == p.wots_steps as u32).then_some((c as u32 + i as u32, cw))
                })
            })
            .ok_or(SignError::SearchExhausted)?;
            if !self.first_counter(j, g, &pj, ctr) {
                return Err(SignError::SelfCheckFailed);
            }
            sig.extend_from_slice(&ctr.to_be_bytes());
            for i in 0..l {
                sig.extend_from_slice(&self.chain(j as u8, g, i as u8, bits(&cw, i * lgw, lgw)));
            }
            if j + 1 < d {
                let to = sh.levels() - 1;
                let lv = self.tree_part(j, tree, 0, 1 << sh.h, to, false);
                let next_pj = lv[to].as_flattened().to_vec();
                if self.tree_part(j, tree, 0, 1 << sh.h, to, true)[to].as_flattened() != next_pj {
                    return Err(SignError::SelfCheckFailed);
                }
                #[cfg(test)]
                let mut lv = lv;
                #[cfg(test)]
                tests::FLIP_P1_SIBLING.with(|fault| {
                    if fault.get() {
                        lv[to][1 - ((leaf >> sh.s(to)) as usize)][0] ^= 1;
                    }
                });
                auth(sh, leaf, |t, m| lv[t][m as usize], &mut sig);
                pj = next_pj;
            } else {
                let first = (leaf >> sh.s(self.cut)) << sh.s(self.cut);
                let sub = if self.cut > 0 { self.tree_part(j, 0, first, 1 << sh.s(self.cut), self.cut, false) } else { Vec::new() };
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

    /// `P_0`: the level below the roots of the FORS trees of instance `g0`, built in groups of trees. With `sig`,
    /// appends the secret value and the authentication path of leaf `bits(md, i·a, a)` of each tree `i`; with
    /// `rot`, hashes each value in another lane.
    fn fors(&self, g0: u64, md: &[u64; 5], mut sig: Option<&mut Vec<u8>>, rot: bool) -> Vec<u8> {
        let p = &self.p;
        let (k, a) = (p.fors_trees as usize, p.fors_height as usize);
        let sh = Shape { h: a, q: p.fors_quat as usize };
        let to = sh.levels() - 1;
        let group = ((FORS_PASS >> a) as usize).clamp(1, k);
        let mut pj = Vec::with_capacity(2 * N * k);
        for i0 in (0..k).step_by(group) {
            let n = group.min(k - i0);
            let lv = part(
                sh,
                (i0 as u64) << a,
                (n as u64) << a,
                to,
                |x| lane_order(rot, |o| self.fors_leaves(g0, o.map(|i| x[i]))),
                |t, m, c| lane_order(rot, |o| self.nodes4(FORS_TREE, 0, g0, t, o.map(|i| m[i]), o.map(|i| c[i]))),
            );
            if let Some(sig) = sig.as_mut() {
                for i in i0..i0 + n {
                    let x = bits(md, i * a, a);
                    sig.extend_from_slice(&self.fors_sk(g0, ((i as u64) << a) | x));
                    auth(sh, (((i - i0) as u64) << a) | x, |t, m| lv[t][m as usize], sig);
                }
            }
            pj.extend_from_slice(lv[to].as_flattened());
        }
        pj
    }

    /// The search state of the WOTS+C digest of `P_j` for key `g` of layer `j`.
    fn wots_search(&self, j: usize, g: u64, pj: &[u8]) -> Search {
        let mut st = State::new();
        st.update(&self.prefix(WOTS_DIGEST, j as u8, g));
        st.update(pj);
        st.search()
    }

    /// Whether `ctr` is the smallest counter whose WOTS+C digest of `P_j` meets the target sum, each digest computed
    /// again from `P_j` with its counter in another lane than in the search.
    fn first_counter(&self, j: usize, g: u64, pj: &[u8], ctr: u32) -> bool {
        let p = &self.p;
        let (lgw, l, t) = (p.wots_bits as usize, p.wots_chains as usize, p.wots_steps as u32);
        let s = self.wots_search(j, g, pj);
        (0..=ctr / 4).into_par_iter().all(|q| {
            let c = [1, 2, 3, 0].map(|i| 4 * q + i);
            c.into_iter().zip(s.hash4(c)).all(|(x, d)| x > ctr || (x == ctr) == (wots_sum(&words(&d), l, lgw) == t))
        })
    }

    /// `Trunc16(HMAC-SHA-256(SK.prf, rand ∥ outer ∥ 0x00 ∥ len(ctx) ∥ ctx ∥ M))`.
    fn randomizer(&self, rand: &[u8; 16], outer: u32, ctx: &[u8], msg: &[u8]) -> Node {
        let mac = Zeroizing::new(lanes::hmac(&self.sk_prf, &[rand, &outer.to_be_bytes(), &[0, ctx.len() as u8], ctx, msg]));
        mac[..N].try_into().unwrap()
    }

    /// `PK.seed′ ∥ ADRS` with bytes 7..12 zero.
    fn prefix(&self, typ: u8, layer: u8, index: u64) -> [u8; PREFIX] {
        let mut pre = [0u8; PREFIX];
        pre[..N].copy_from_slice(&self.seed);
        set_adrs(&mut pre, typ, layer, index);
        pre
    }

    /// The secret value of FORS leaf `pos` of instance `g0`.
    fn fors_sk(&self, g0: u64, pos: u64) -> Node {
        let mut b = Zeroizing::new([0u8; 64]);
        block44(&mut b, &self.pre(FORS_PRF, 0, g0, 0, pos as u32), &self.sk_seed);
        step(&mut Zeroizing::new([0; 8]), &mut b);
        b[PREFIX..PREFIX + N].try_into().unwrap()
    }

    /// Chain `i` of WOTS key `g` of layer `j` after `steps` steps from its secret value.
    fn chain(&self, j: u8, g: u64, i: u8, steps: u64) -> Node {
        let mut b = Zeroizing::new([0u8; 64]);
        let mut h = Zeroizing::new([0; 8]);
        block44(&mut b, &self.pre(WOTS_PRF, j, g, i, 0), &self.sk_seed);
        step(&mut h, &mut b);
        b[..PREFIX].copy_from_slice(&self.pre(WOTS_HASH, j, g, i, 0));
        for pos in 0..steps {
            set_b8(&mut b[..], pos as u32);
            step(&mut h, &mut b);
        }
        b[PREFIX..PREFIX + N].try_into().unwrap()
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
        let mut b = Zeroizing::new([[0u8; 64]; 4]);
        let mut h = Zeroizing::new([[0; 8]; 4]);
        for i in 0..l {
            for (bx, &gi) in b.iter_mut().zip(&g) {
                block44(bx, &self.pre(WOTS_PRF, j, gi, i as u8, 0), &self.sk_seed);
            }
            step4(&mut h, &mut b);
            for (bx, &gi) in b.iter_mut().zip(&g) {
                bx[..PREFIX].copy_from_slice(&self.pre(WOTS_HASH, j, gi, i as u8, 0));
            }
            for pos in 0..w1 {
                for bx in b.iter_mut() {
                    set_b8(bx, pos);
                }
                step4(&mut h, &mut b);
            }
            for (e, bx) in ends.iter_mut().zip(b.iter()) {
                e[PREFIX + N * i..PREFIX + N * (i + 1)].copy_from_slice(&bx[PREFIX..PREFIX + N]);
            }
        }
        let n = PREFIX + N * l;
        State::new().finish4([&ends[0][..n], &ends[1][..n], &ends[2][..n], &ends[3][..n]]).map(trunc)
    }

    /// The FORS leaves at positions `x` of instance `g0`.
    fn fors_leaves(&self, g0: u64, x: [u64; 4]) -> [Node; 4] {
        let mut b = Zeroizing::new([[0u8; 64]; 4]);
        let mut h = Zeroizing::new([[0; 8]; 4]);
        for (bx, &xi) in b.iter_mut().zip(&x) {
            block44(bx, &self.pre(FORS_PRF, 0, g0, 0, xi as u32), &self.sk_seed);
        }
        step4(&mut h, &mut b);
        for (bx, &xi) in b.iter_mut().zip(&x) {
            bx[..PREFIX].copy_from_slice(&self.pre(FORS_TREE, 0, g0, 0, xi as u32));
        }
        step4(&mut h, &mut b);
        core::array::from_fn(|i| b[i][PREFIX..PREFIX + N].try_into().unwrap())
    }

    /// Nodes `m` of level `t` of a tree (type 2) or FORS instance (type 3) from their children `c`.
    fn nodes4(&self, typ: u8, layer: u8, index: u64, t: usize, m: [u64; 4], c: [&[u8]; 4]) -> [Node; 4] {
        if c[0].len() == 4 * N {
            h4(|i| self.input::<{ PREFIX + 4 * N }>(typ, layer, index, t as u8, m[i] as u32, c[i]))
        } else {
            h4(|i| self.input::<{ PREFIX + 2 * N }>(typ, layer, index, t as u8, m[i] as u32, c[i]))
        }
    }

    /// Levels `0 ..= to` of tree `tree` of layer `j` above its `count` leaves from `first`; with `rot`, hashes each
    /// value in another lane.
    fn tree_part(&self, j: usize, tree: u64, first: u64, count: u64, to: usize, rot: bool) -> Levels {
        let sh = self.shape(j);
        part(
            sh,
            first,
            count,
            to,
            |x| lane_order(rot, |o| self.wots_leaves(j as u8, o.map(|i| (tree << sh.h) | x[i]))),
            |t, m, c| lane_order(rot, |o| self.nodes4(TREE, j as u8, tree, t, o.map(|i| m[i]), o.map(|i| c[i]))),
        )
    }
}

/// `f(o)`, lane `i` hashing item `o[i]`, with the result in item order; with `rot`, item `i` moves to lane `i − 1 mod 4`.
fn lane_order(rot: bool, f: impl FnOnce([usize; 4]) -> [Node; 4]) -> [Node; 4] {
    if !rot {
        return f([0, 1, 2, 3]);
    }
    let mut v = f([1, 2, 3, 0]);
    v.rotate_right(1);
    v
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
    use std::cell::Cell;

    thread_local! { pub(super) static FLIP_P1_SIBLING: Cell<bool> = const { Cell::new(false) }; }

    #[test]
    fn changed_p1_path_is_rejected() {
        let s = Signer::new(&b_slh_dsa_128::sets::TOY_A, [1; 16], [2; 16], [3; 16]);
        FLIP_P1_SIBLING.set(true);
        let faulty = s.sign(b"", b"m", Some([4; 16]));
        FLIP_P1_SIBLING.set(false);
        assert_eq!(faulty, Err(SignError::SelfCheckFailed));
        let sig = s.sign(b"", b"m", Some([4; 16])).unwrap();
        assert!(verify(&s.p, &s.public_key(), b"", b"m", &sig));
    }

    #[test]
    fn faulty_signature_is_withheld() {
        let mut s = Signer::new(&b_slh_dsa_128::sets::TOY_A, [1; 16], [2; 16], [3; 16]);
        assert!(s.sign(b"", b"m", None).is_ok());
        let below_root = s.top.len() - 1;
        s.top[..below_root].iter_mut().flatten().for_each(|n| n[0] ^= 1);
        assert_eq!(s.sign(b"", b"m", None), Err(SignError::SelfCheckFailed));
    }

    #[test]
    fn second_computations_agree() {
        for (name, p) in b_slh_dsa_128::sets::TOYS {
            let s = Signer::new(p, [1; 16], [2; 16], [3; 16]);
            let md = words(&[0xa5; 32]);
            let g0 = bits(&md, p.fors_trees as usize * p.fors_height as usize, p.height() as usize);
            let mut sig = Vec::new();
            let p0 = s.fors(g0, &md, Some(&mut sig), false);
            assert_eq!(s.fors(g0, &md, None, true), p0, "{name}");
            let sh = s.shape(0);
            let to = sh.levels() - 1;
            assert_eq!(s.tree_part(0, 0, 0, 1 << sh.h, to, true), s.tree_part(0, 0, 0, 1 << sh.h, to, false), "{name}");
        }
    }

    #[test]
    fn counter_check_accepts_only_the_first_counter() {
        for (name, p) in b_slh_dsa_128::sets::TOYS {
            let s = Signer::new(p, [1; 16], [2; 16], [3; 16]);
            let (j, pj) = (p.layers as usize - 1, [7u8; 32]);
            let meets = |c: u32| {
                let d = sha256_uncounted(&[&s.prefix(WOTS_DIGEST, j as u8, 5), &pj, &c.to_be_bytes()]);
                wots_sum(&words(&d), p.wots_chains as usize, p.wots_bits as usize) == p.wots_steps as u32
            };
            let mut hits = (0..).filter(|&c| meets(c));
            let (first, second) = (hits.next().unwrap(), hits.next().unwrap());
            for c in 0..=second {
                assert_eq!(s.first_counter(j, 5, &pj, c), c == first, "{name} counter {c}");
            }
        }
    }
}
