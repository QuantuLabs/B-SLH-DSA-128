mod common;

use common::*;
use b_slh_dsa_128::sets::{TOY_A, TOY_B, TOY_C};
use b_slh_dsa_128::{verify, Params, CALLS};
use b_slh_dsa_128_sign::{SignError, Signer};
use std::sync::atomic::Ordering;
use std::sync::Mutex;
use std::time::Instant;

static LOCK: Mutex<()> = Mutex::new(());

fn signer(p: &Params) -> Signer {
    Signer::new(p, [1; 16], [2; 16], [3; 16])
}

fn calls(f: impl FnOnce() -> bool) -> (bool, usize) {
    let before = CALLS.load(Ordering::SeqCst);
    let ok = f();
    (ok, CALLS.load(Ordering::SeqCst) - before)
}

fn negatives(p: &Params, pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8], every_bit: bool) {
    let step = if every_bit { 1 } else { sig.len() * 8 / 7 };
    for b in (0..sig.len() * 8).step_by(step) {
        let mut s = sig.to_vec();
        s[b / 8] ^= 0x80 >> (b % 8);
        assert!(!verify(p, pk, ctx, msg, &s), "bit flip at {b} accepted");
    }
    let mut m = msg.to_vec();
    m.push(0);
    assert!(!verify(p, pk, ctx, &m, sig));
    let mut c = ctx.to_vec();
    if c.is_empty() { c.push(0) } else { c[0] ^= 1 }
    assert!(!verify(p, pk, &c, msg, sig));
    for b in [0, 31] {
        let mut k = *pk;
        k[b] ^= 0x80;
        assert!(!verify(p, &k, ctx, msg, sig));
    }
    assert!(!verify(p, pk, ctx, msg, &sig[..sig.len() - 1]));
    let mut e = sig.to_vec();
    e.push(0);
    assert!(!verify(p, pk, ctx, msg, &e));
    assert!(!verify(p, pk, &[0; 256], msg, sig));
}

#[test]
fn toy_sets() {
    let _g = LOCK.lock().unwrap();
    let ctx255 = [0x5au8; 255];
    let msgs: [Vec<u8>; 4] = [vec![], vec![7], (0..32).collect(), (0..300).map(|i| i as u8).collect()];
    for (name, p) in TOYS {
        assert!(p.is_valid(), "{name}");
        let s = signer(p);
        let pk = s.public_key();
        let seed = Some(pk[..16].try_into().unwrap());
        for ctx in [&[][..], &ctx255[..]] {
            for msg in &msgs {
                let sig = s.sign(ctx, msg, seed).unwrap();
                assert_eq!(sig.len(), p.signature_len(), "{name}");
                assert_eq!(sig, s.sign(ctx, msg, seed).unwrap(), "{name} deterministic");
                let (h1, h2) = (s.sign(ctx, msg, None).unwrap(), s.sign(ctx, msg, None).unwrap());
                assert!(h1 != h2 && h1 != sig, "{name} hedged");
                assert!(verify(p, &pk, ctx, msg, &h1) && verify(p, &pk, ctx, msg, &h2), "{name} hedged");
                let (ok, n) = calls(|| verify(p, &pk, ctx, msg, &sig));
                assert!(ok, "{name} verify");
                assert_eq!(n, p.hash_calls(), "{name} hash calls");
                let r = s.sign(ctx, msg, Some([9; 16])).unwrap();
                assert_ne!(r, sig);
                assert!(verify(p, &pk, ctx, msg, &r));
                negatives(p, &pk, ctx, msg, &sig, msg.len() == 32);
            }
        }
    }
}

/// Sets that differ from a toy set in one field (two for the FORS shape) and keep its signature length and top
/// tree, so that without the parameter binding they would share its public key.
fn neighbours(p: &Params) -> [Params; 5] {
    [
        Params { zero_bits: p.zero_bits - 1, ..*p },
        Params { zero_bits: p.zero_bits + 1, ..*p },
        Params { wots_steps: p.wots_steps - 1, ..*p },
        Params { wots_steps: p.wots_steps + 1, ..*p },
        Params { fors_height: p.fors_height + p.fors_quat, fors_quat: 0, ..*p },
    ]
}

#[test]
fn neighbouring_sets_reject_each_other() {
    let _g = LOCK.lock().unwrap();
    for base in [TOY_A, TOY_C] {
        let a = signer(&base);
        let pk = a.public_key();
        let sig = a.sign(b"", b"m", None).unwrap();
        for nb in neighbours(&base) {
            assert!(nb.is_valid() && nb.signature_len() == base.signature_len());
            let b = signer(&nb);
            let pk_b = b.public_key();
            assert_eq!(pk_b[..16], pk[..16]);
            assert_ne!(pk_b[16..], pk[16..]);
            assert!(!verify(&nb, &pk, b"", b"m", &sig));
            let sig_b = b.sign(b"", b"m", None).unwrap();
            assert!(!verify(&base, &pk_b, b"", b"m", &sig_b));
            assert!(!verify(&base, &pk, b"", b"m", &sig_b));
        }
    }
}

#[test]
fn invalid_params_rejected() {
    let _g = LOCK.lock().unwrap();
    let a = TOY_A;
    let c = TOY_C;
    let bad = [
        Params { layers: 0, ..a },
        Params { layers: 3, ..a },
        Params { layers: 1, ..a },
        Params { tree_heights: [0, 4], ..a },
        Params { tree_heights: [3, 33], tree_quat: [1, 0], ..a },
        Params { tree_heights: [2, 4], ..a },
        Params { tree_quat: [1, 3], ..a },
        Params { tree_heights: [10, 31], tree_quat: [0, 0], ..a },
        Params { tree_heights: [6, 0], tree_quat: [3, 1], ..c },
        Params { fors_trees: 0, ..a },
        Params { fors_trees: 17, ..a },
        Params { fors_height: 0, fors_quat: 0, ..a },
        Params { fors_trees: 2, fors_height: 32, ..a },
        Params { fors_height: 33, fors_trees: 1, ..a },
        Params { fors_height: 2, ..a },
        Params { zero_bits: 25, ..a },
        Params { fors_trees: 16, fors_height: 15, zero_bits: 24, ..a },
        Params { wots_bits: 0, ..a },
        Params { wots_bits: 9, wots_chains: 16, wots_steps: 1, ..a },
        Params { wots_chains: 129, wots_bits: 1, wots_steps: 1, ..a },
        Params { wots_chains: 63, ..a },
        Params { wots_bits: 4, wots_chains: 65, ..a },
        Params { wots_steps: 0, ..a },
        Params { wots_steps: 64 * 3, ..a },
    ];
    let s = signer(&a);
    let sig = s.sign(b"", b"m", None).unwrap();
    assert!(verify(&a, &s.public_key(), b"", b"m", &sig));
    for (n, b) in bad.iter().enumerate() {
        assert!(!b.is_valid(), "case {n}");
        assert_eq!(b.signature_len(), 0, "case {n}");
        assert_eq!(b.hash_calls(), 0, "case {n}");
        assert!(!verify(b, &s.public_key(), b"", b"m", &sig), "case {n}");
    }
    assert!(Params { tree_heights: [8, 32], tree_quat: [0, 0], ..a }.is_valid());
    assert!(!Params { tree_heights: [9, 32], tree_quat: [0, 0], ..a }.is_valid());
}

fn vectors() -> &'static str {
    let file = include_str!("../../vectors/vectors.jsonl");
    assert_eq!(file.lines().count(), TOYS.len() + FULL.len());
    for ((name, _), line) in TOYS.into_iter().chain(FULL).zip(file.lines()) {
        assert!(line.starts_with(&format!("{{\"set\":\"{name}\",")), "{name}");
    }
    file
}

#[test]
fn vectors_regression() {
    let _g = LOCK.lock().unwrap();
    let file = vectors();
    for ((name, p), line) in TOYS.into_iter().zip(file.lines()) {
        assert_eq!(vector_line(name, p), line, "{name}");
    }
}

#[test]
#[ignore]
fn full_sets() {
    let _g = LOCK.lock().unwrap();
    for (name, p) in FULL {
        let t = Instant::now();
        let s = signer(p);
        let pk = s.public_key();
        println!("{name}: keygen {:.2} s", t.elapsed().as_secs_f64());
        for (i, msg) in [&b"first"[..], &b"second"[..]].into_iter().enumerate() {
            let t = Instant::now();
            let sig = s.sign(b"ctx", msg, None).unwrap();
            println!("{name}: sign {i} {:.2} s, {} bytes", t.elapsed().as_secs_f64(), sig.len());
            assert_eq!(sig.len(), p.signature_len());
            let (ok, n) = calls(|| verify(p, &pk, b"ctx", msg, &sig));
            assert!(ok, "{name} verify");
            assert_eq!(n, p.hash_calls());
            negatives(p, &pk, b"ctx", msg, &sig, false);
        }
    }
    let file = vectors();
    for ((name, p), line) in FULL.into_iter().zip(file.lines().skip(TOYS.len())) {
        assert_eq!(vector_line(name, p), line, "{name}");
    }
}

#[test]
fn sign_counts_only_its_self_check() {
    let _g = LOCK.lock().unwrap();
    let s = signer(&TOY_B);
    let before = CALLS.load(Ordering::SeqCst);
    s.sign(b"ctx", b"msg", None).unwrap();
    s.sign(b"", b"msg", Some([5; 16])).unwrap();
    assert_eq!(CALLS.load(Ordering::SeqCst), before + 2 * TOY_B.hash_calls());
}

#[test]
fn long_context_is_an_error() {
    let _g = LOCK.lock().unwrap();
    assert_eq!(signer(&TOY_A).sign(&[0; 256], b"m", None), Err(SignError::ContextTooLong));
}
