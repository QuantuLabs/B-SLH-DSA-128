mod common;

use common::*;
use slh_dsa_fv::{verify, Params, CALLS};
use slh_dsa_fv_sign::{SignError, Signer};
use std::sync::atomic::Ordering;
use std::sync::Mutex;
use std::time::Instant;

static LOCK: Mutex<()> = Mutex::new(());

fn signer(p: &'static Params) -> Signer {
    Signer::new(p, [1; 16], [2; 16], [3; 16])
}

fn calls(f: impl FnOnce() -> bool) -> (bool, usize) {
    let before = CALLS.load(Ordering::SeqCst);
    let ok = f();
    (ok, CALLS.load(Ordering::SeqCst) - before)
}

fn negatives(p: &Params, pk: &[u8; 32], ctx: &[u8], msg: &[u8], sig: &[u8], every_byte: bool) {
    let step = if every_byte { 1 } else { sig.len() / 7 };
    for pos in (0..sig.len()).step_by(step) {
        let mut s = sig.to_vec();
        s[pos] ^= 1 << (pos % 8);
        assert!(!verify(p, pk, ctx, msg, &s), "bit flip at {pos} accepted");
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
        for ctx in [&[][..], &ctx255[..]] {
            for msg in &msgs {
                let sig = s.sign(ctx, msg, None).unwrap();
                assert_eq!(sig.len(), p.signature_len(), "{name}");
                assert_eq!(sig, s.sign(ctx, msg, None).unwrap(), "{name} deterministic");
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

#[test]
fn invalid_params_rejected() {
    let _g = LOCK.lock().unwrap();
    let bad = Params { fors_bits: 3, ..TOY_A };
    assert!(!bad.is_valid());
    assert_eq!(bad.signature_len(), 0);
    let sig = signer(&TOY_A).sign(b"", b"m", None).unwrap();
    assert!(!verify(&bad, &signer(&TOY_A).public_key(), b"", b"m", &sig));
}

#[test]
fn vectors_regression() {
    let _g = LOCK.lock().unwrap();
    let file = include_str!("../../vectors/fv-vectors.jsonl");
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
    let file = include_str!("../../vectors/fv-vectors.jsonl");
    let lines: Vec<&str> = file.lines().collect();
    for (name, p, line) in [("FV_128_4K", &slh_dsa_fv::FV_128_4K, lines[4]), ("FV_128_8K", &slh_dsa_fv::FV_128_8K, lines[5])] {
        assert_eq!(vector_line(name, p), line, "{name}");
    }
}

#[test]
fn zero_tree_height_rejected() {
    assert!(!Params { tree_heights: &[0, 3], ..TOY_A }.is_valid());
    assert!(!Params { tree_heights: &[0], tree_bits: 1, ..TOY_C }.is_valid());
}

#[test]
fn sign_does_not_count_hashes() {
    let _g = LOCK.lock().unwrap();
    let s = signer(&TOY_B);
    let before = CALLS.load(Ordering::SeqCst);
    s.sign(b"ctx", b"msg", None).unwrap();
    s.sign(b"", b"msg", Some([5; 16])).unwrap();
    assert_eq!(CALLS.load(Ordering::SeqCst), before);
}

#[test]
fn long_context_is_an_error() {
    let _g = LOCK.lock().unwrap();
    assert_eq!(signer(&TOY_A).sign(&[0; 256], b"m", None), Err(SignError::ContextTooLong));
}
