//! SLH-DSA-FV signer (host only).

use hmac::{Hmac, Mac};
use rayon::prelude::*;
use slh_dsa_fv::hash::*;
use slh_dsa_fv::Params;
use zeroize::Zeroizing;

type Node = [u8; N];
/// Tree levels, leaves first, root last.
type Levels = Vec<Vec<Node>>;

const BATCH: u64 = 1 << 14;
/// Randomizer counters tried before giving up.
const R_ATTEMPTS: u64 = 1 << 40;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SignError {
    /// The context is longer than 255 bytes.
    ContextTooLong,
    /// A randomizer or WOTS+C counter search found no value in its range.
    SearchExhausted,
}

impl core::fmt::Display for SignError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            SignError::ContextTooLong => "context longer than 255 bytes",
            SignError::SearchExhausted => "counter search exhausted",
        })
    }
}

impl std::error::Error for SignError {}

pub struct Signer {
    p: &'static Params,
    sk_seed: Zeroizing<[u8; 16]>,
    sk_prf: Zeroizing<[u8; 16]>,
    pk_seed: [u8; 16],
    top: Levels,
}

impl Signer {
    /// Builds the top tree (this is key generation).
    pub fn new(params: &'static Params, sk_seed: [u8; 16], sk_prf: [u8; 16], pk_seed: [u8; 16]) -> Self {
        assert!(params.is_valid(), "invalid parameters");
        let mut s = Signer { p: params, sk_seed: Zeroizing::new(sk_seed), sk_prf: Zeroizing::new(sk_prf), pk_seed, top: Vec::new() };
        s.top = s.tree(params.tree_heights.len() - 1, 0);
        s
    }

    pub fn public_key(&self) -> [u8; 32] {
        let mut pk = [0u8; 32];
        pk[..N].copy_from_slice(&self.pk_seed);
        pk[N..].copy_from_slice(&self.top.last().unwrap()[0]);
        pk
    }

    /// `rand = None` signs deterministically (rand = PK.seed).
    pub fn sign(&self, ctx: &[u8], msg: &[u8], rand: Option<[u8; 16]>) -> Result<Vec<u8>, SignError> {
        if ctx.len() > 255 {
            return Err(SignError::ContextTooLong);
        }
        let p = self.p;
        let pk = self.public_key();
        let rand = rand.unwrap_or(self.pk_seed);
        let (k, a, bf) = (p.fors_trees as usize, p.fors_height as usize, p.fors_bits as u32);
        let h = p.height() as usize;

        let r = grind(R_ATTEMPTS, |c| {
            let mut mac = Hmac::<sha2::Sha256>::new_from_slice(self.sk_prf.as_slice()).unwrap();
            mac.update(&rand);
            mac.update(&c.to_be_bytes());
            mac.update(&[0, ctx.len() as u8]);
            mac.update(ctx);
            mac.update(msg);
            let r: Node = mac.finalize().into_bytes()[..N].try_into().unwrap();
            let d = message_digest_uncounted(&pk, &r, ctx, msg)?;
            zero_bits(&d, k * a + h, p.zero_bits as usize).then_some((r, d))
        })
        .ok_or(SignError::SearchExhausted)?;
        let (r, d) = r;
        let idx = bits(&d, k * a, h);

        let mut sig = Vec::with_capacity(p.signature_len());
        sig.extend_from_slice(&r);
        let mut roots = Vec::with_capacity(N * k);
        for i in 0..k {
            let base = (i as u64) << a;
            let leaves = (0..1u64 << a)
                .into_par_iter()
                .map(|x| self.h(FORS_TREE, 0, idx, 0, (base | x) as u32, &self.fors_sk(idx, base | x)))
                .collect();
            let lv = levels(leaves, bf, a / bf as usize, |t, m, c| {
                self.h(FORS_TREE, 0, idx, t, ((base >> (bf * t as u32)) + m) as u32, c)
            });
            let x = bits(&d, i * a, a);
            sig.extend_from_slice(&self.fors_sk(idx, base | x));
            auth(&lv, x, bf, &mut sig);
            roots.extend_from_slice(&lv.last().unwrap()[0]);
        }
        let mut node = self.h(FORS_PK, 0, idx, 0, 0, &roots);

        let (lgw, l) = (p.wots_bits as usize, p.wots_chains as usize);
        let mut s = 0;
        for (j, &hj) in p.tree_heights.iter().enumerate() {
            let g = idx >> s;
            let built;
            let lv = if j + 1 == p.tree_heights.len() {
                &self.top
            } else {
                built = self.tree(j, g >> hj);
                &built
            };
            let (ctr, dg) = grind(1 << 32, |c| {
                let c = c as u32;
                let dg = self.wots_digest(j as u8, g, c, &node);
                (wots_sum(&dg, l, lgw) == p.wots_steps as u32).then_some((c, dg))
            })
            .ok_or(SignError::SearchExhausted)?;
            sig.extend_from_slice(&ctr.to_be_bytes());
            for i in 0..l {
                let v = self.chain(j as u8, g, i as u8, self.wots_sk(j as u8, g, i as u8), 0, bits(&dg, i * lgw, lgw));
                sig.extend_from_slice(&v);
            }
            auth(lv, g & ((1 << hj) - 1), p.tree_bits as u32, &mut sig);
            node = lv.last().unwrap()[0];
            s += hj as u32;
        }
        Ok(sig)
    }

    /// One hash call `Trunc16(SHA-256(PK.seed ∥ ADRS ∥ payload))`.
    fn h(&self, typ: u8, layer: u8, index: u64, b7: u8, b8: u32, payload: &[u8]) -> Node {
        let mut pre = [0u8; PREFIX];
        pre[..N].copy_from_slice(&self.pk_seed);
        set_adrs(&mut pre, typ, layer, index);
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

    fn wots_digest(&self, j: u8, g: u64, ctr: u32, node: &Node) -> [u8; 32] {
        let mut pre = [0u8; PREFIX];
        pre[..N].copy_from_slice(&self.pk_seed);
        set_adrs(&mut pre, WOTS_DIGEST, j, g);
        sha256_uncounted(&[&pre, &ctr.to_be_bytes(), node])
    }

    /// Applies the chain steps for positions `start .. start + steps` to `v`.
    fn chain(&self, j: u8, g: u64, i: u8, mut v: Node, start: u64, steps: u64) -> Node {
        for pos in start..start + steps {
            v = self.h(WOTS_HASH, j, g, i, pos as u32, &v);
        }
        v
    }

    fn wots_leaf(&self, j: u8, g: u64) -> Node {
        let w1 = (1u64 << self.p.wots_bits) - 1;
        let mut ends = Vec::with_capacity(N * self.p.wots_chains as usize);
        for i in 0..self.p.wots_chains {
            ends.extend_from_slice(&self.chain(j, g, i, self.wots_sk(j, g, i), 0, w1));
        }
        self.h(WOTS_PK, j, g, 0, 0, &ends)
    }

    /// Builds tree `tree` of layer `j`.
    fn tree(&self, j: usize, tree: u64) -> Levels {
        let hj = self.p.tree_heights[j] as u32;
        let bx = self.p.tree_bits as u32;
        let leaves = (0..1u64 << hj).into_par_iter().map(|x| self.wots_leaf(j as u8, (tree << hj) | x)).collect();
        levels(leaves, bx, (hj / bx) as usize, |t, m, c| self.h(TREE, j as u8, tree, t, m as u32, c))
    }
}

/// Value of `f` at the smallest counter in `0..limit` for which it returns one.
fn grind<T: Send>(limit: u64, f: impl Fn(u64) -> Option<T> + Sync) -> Option<T> {
    let mut base = 0u64;
    while base < limit {
        let end = limit.min(base + BATCH);
        if let Some(v) = (base..end).into_par_iter().find_map_first(&f) {
            return Some(v);
        }
        base = end;
    }
    None
}

/// Hashes `n` levels of arity `2^b` above `leaves`; `node(t, m, children)` hashes node m of level t.
fn levels(leaves: Vec<Node>, b: u32, n: usize, node: impl Fn(u8, u64, &[u8]) -> Node + Sync) -> Levels {
    let mut lv = vec![leaves];
    for t in 1..=n {
        let next = lv[t - 1].par_chunks(1 << b).enumerate().map(|(m, c)| node(t as u8, m as u64, c.as_flattened())).collect();
        lv.push(next);
    }
    lv
}

/// Appends the siblings of leaf `pos` at every level, in increasing position.
fn auth(lv: &Levels, pos: u64, b: u32, out: &mut Vec<u8>) {
    for t in 1..lv.len() as u32 {
        let me = (pos >> (b * (t - 1))) as usize;
        let first = (me >> b) << b;
        for (c, v) in lv[t as usize - 1][first..first + (1 << b)].iter().enumerate() {
            if first + c != me {
                out.extend_from_slice(v);
            }
        }
    }
}
