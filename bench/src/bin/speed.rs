//! Native verification speed, on this machine, of B34_37C and of the post-quantum signatures Anza ran as native
//! transaction signatures (ML-DSA-44, SLH-DSA-SHA2-128s, Falcon-512), all timed the same way: thread CPU time on one
//! core, then all cores together (wall time and summed thread CPU time).
//!
//! Usage: `speed OUT [SECONDS]`. The PQClean lanes (Falcon-512, and C cross-checks of the two others) are
//! built when the `PQCLEAN` environment variable names a PQClean tree at build time.

use fips204::{ml_dsa_44, traits::Signer as _, traits::Verifier as _};
use fips205::{slh_dsa_sha2_128s, traits::Signer as _, traits::Verifier as _};
use slh_dsa_fv::{sets::B34_37C, verify};
use slh_dsa_fv_sign::Signer;
use std::{fs::File, io::Write, sync::{Barrier, OnceLock}, thread, time::Instant};

extern "C" {
    fn clock_gettime(clock: i32, tp: *mut [i64; 2]) -> i32;
    fn getloadavg(loadavg: *mut f64, nelem: i32) -> i32;
}

#[cfg(target_os = "macos")]
const THREAD_CPU: i32 = 16;
#[cfg(not(target_os = "macos"))]
const THREAD_CPU: i32 = 3;

/// CPU time of the calling thread, in seconds.
fn cpu() -> f64 {
    let mut t = [0i64; 2];
    // SAFETY: `t` has the layout of a 64-bit `timespec`.
    unsafe { clock_gettime(THREAD_CPU, &mut t) };
    t[0] as f64 + t[1] as f64 * 1e-9
}

/// One-minute load average.
fn load() -> f64 {
    let mut l = [0.0f64; 3];
    // SAFETY: `l` holds the three values requested.
    unsafe { getloadavg(l.as_mut_ptr(), 3) };
    l[0]
}

struct Lane {
    scheme: &'static str,
    imp: &'static str,
    pk: usize,
    sig: usize,
    n: usize,
    verify: Box<dyn Fn(usize) -> bool + Sync>,
}

/// Verifies the lane's signatures in turn for `secs` seconds: (verifications, thread CPU seconds, wall seconds).
fn spin(l: &Lane, secs: f64, t: Instant) -> (u64, f64, f64) {
    let c = cpu();
    let mut k = 0;
    while t.elapsed().as_secs_f64() < secs {
        for i in 0..l.n {
            assert!((l.verify)(std::hint::black_box(i)), "{} rejected its own signature", l.scheme);
        }
        k += l.n as u64;
    }
    (k, cpu() - c, t.elapsed().as_secs_f64())
}

fn msgs(n: usize) -> Vec<[u8; 32]> {
    (0..n).map(|i| [i as u8 ^ 0x5a; 32]).collect()
}

fn ours(n: usize) -> Lane {
    let signer = Signer::new(&B34_37C, [1; 16], [2; 16], [3; 16]);
    let pk = signer.public_key();
    let m = msgs(n);
    let sigs: Vec<Vec<u8>> = m.iter().map(|x| signer.sign(b"", x, None).expect("sign")).collect();
    let mut bad = sigs[0].clone();
    bad[100] ^= 1;
    assert!(!verify(&B34_37C, &pk, &[], &m[0], &bad));
    Lane { scheme: "B34_37C", imp: "this repository, Rust", pk: 32, sig: sigs[0].len(), n,
        verify: Box::new(move |i| verify(&B34_37C, &pk, &[], &m[i], &sigs[i])) }
}

fn ml_dsa(n: usize) -> Lane {
    let (pk, sk) = ml_dsa_44::try_keygen().expect("keygen");
    let m = msgs(n);
    let sigs: Vec<_> = m.iter().map(|x| sk.try_sign(x, &[]).expect("sign")).collect();
    let mut bad = sigs[0];
    bad[100] ^= 1;
    assert!(!pk.verify(&m[0], &bad, &[]));
    Lane { scheme: "ML-DSA-44", imp: "fips204 0.4.6, Rust", pk: ml_dsa_44::PK_LEN, sig: ml_dsa_44::SIG_LEN, n,
        verify: Box::new(move |i| pk.verify(&m[i], &sigs[i], &[])) }
}

fn slh_dsa(n: usize) -> Lane {
    let (pk, sk) = slh_dsa_sha2_128s::try_keygen().expect("keygen");
    let m = msgs(n);
    let sigs: Vec<_> = m.iter().map(|x| sk.try_sign(x, &[], true).expect("sign")).collect();
    let mut bad = sigs[0];
    bad[100] ^= 1;
    assert!(!pk.verify(&m[0], &bad, &[]));
    Lane { scheme: "SLH-DSA-SHA2-128s", imp: "fips205 0.5.0, Rust", pk: slh_dsa_sha2_128s::PK_LEN,
        sig: slh_dsa_sha2_128s::SIG_LEN, n, verify: Box::new(move |i| pk.verify(&m[i], &sigs[i], &[])) }
}

#[cfg(pqclean)]
mod pq {
    extern "C" {
        #[cfg_attr(target_arch = "aarch64", link_name = "PQCLEAN_FALCONPADDED512_AARCH64_crypto_sign_keypair")]
        #[cfg_attr(not(target_arch = "aarch64"), link_name = "PQCLEAN_FALCONPADDED512_CLEAN_crypto_sign_keypair")]
        pub fn falcon_keypair(pk: *mut u8, sk: *mut u8) -> i32;
        #[cfg_attr(target_arch = "aarch64", link_name = "PQCLEAN_FALCONPADDED512_AARCH64_crypto_sign_signature")]
        #[cfg_attr(not(target_arch = "aarch64"), link_name = "PQCLEAN_FALCONPADDED512_CLEAN_crypto_sign_signature")]
        pub fn falcon_sign(sig: *mut u8, len: *mut usize, m: *const u8, mlen: usize, sk: *const u8) -> i32;
        #[cfg_attr(target_arch = "aarch64", link_name = "PQCLEAN_FALCONPADDED512_AARCH64_crypto_sign_verify")]
        #[cfg_attr(not(target_arch = "aarch64"), link_name = "PQCLEAN_FALCONPADDED512_CLEAN_crypto_sign_verify")]
        pub fn falcon_verify(sig: *const u8, len: usize, m: *const u8, mlen: usize, pk: *const u8) -> i32;
        #[cfg_attr(target_arch = "aarch64", link_name = "PQCLEAN_MLDSA44_AARCH64_crypto_sign_keypair")]
        #[cfg_attr(not(target_arch = "aarch64"), link_name = "PQCLEAN_MLDSA44_CLEAN_crypto_sign_keypair")]
        pub fn mldsa_keypair(pk: *mut u8, sk: *mut u8) -> i32;
        #[cfg_attr(target_arch = "aarch64", link_name = "PQCLEAN_MLDSA44_AARCH64_crypto_sign_signature_ctx")]
        #[cfg_attr(not(target_arch = "aarch64"), link_name = "PQCLEAN_MLDSA44_CLEAN_crypto_sign_signature_ctx")]
        pub fn mldsa_sign(sig: *mut u8, len: *mut usize, m: *const u8, mlen: usize, ctx: *const u8, ctxlen: usize,
            sk: *const u8) -> i32;
        #[cfg_attr(target_arch = "aarch64", link_name = "PQCLEAN_MLDSA44_AARCH64_crypto_sign_verify_ctx")]
        #[cfg_attr(not(target_arch = "aarch64"), link_name = "PQCLEAN_MLDSA44_CLEAN_crypto_sign_verify_ctx")]
        pub fn mldsa_verify(sig: *const u8, len: usize, m: *const u8, mlen: usize, ctx: *const u8, ctxlen: usize,
            pk: *const u8) -> i32;
        #[link_name = "PQCLEAN_SPHINCSSHA2128SSIMPLE_CLEAN_crypto_sign_keypair"]
        pub fn sphincs_keypair(pk: *mut u8, sk: *mut u8) -> i32;
        #[link_name = "PQCLEAN_SPHINCSSHA2128SSIMPLE_CLEAN_crypto_sign_signature"]
        pub fn sphincs_sign(sig: *mut u8, len: *mut usize, m: *const u8, mlen: usize, sk: *const u8) -> i32;
        #[link_name = "PQCLEAN_SPHINCSSHA2128SSIMPLE_CLEAN_crypto_sign_verify"]
        pub fn sphincs_verify(sig: *const u8, len: usize, m: *const u8, mlen: usize, pk: *const u8) -> i32;
    }
    pub const IMP: &str = if cfg!(target_arch = "aarch64") { "PQClean aarch64, C" } else { "PQClean clean, C" };
}

/// A PQClean lane: key and signature lengths, then keypair, sign and verify wrapped to (m, out) / (sig, m, pk).
#[cfg(pqclean)]
fn pqclean(
    scheme: &'static str,
    imp: &'static str,
    (pk_len, sk_len, sig_len): (usize, usize, usize),
    n: usize,
    keypair: unsafe extern "C" fn(*mut u8, *mut u8) -> i32,
    sign: impl Fn(&mut [u8], &[u8], &[u8]) -> usize,
    check: impl Fn(&[u8], &[u8], &[u8]) -> bool + Sync + 'static,
) -> Lane {
    let (mut pk, mut sk) = (vec![0u8; pk_len], vec![0u8; sk_len]);
    // SAFETY: both buffers have the lengths of the scheme's API.
    assert_eq!(unsafe { keypair(pk.as_mut_ptr(), sk.as_mut_ptr()) }, 0);
    let m = msgs(n);
    let sigs: Vec<Vec<u8>> = m
        .iter()
        .map(|x| {
            let mut s = vec![0u8; sig_len];
            let len = sign(&mut s, x, &sk);
            s.truncate(len);
            s
        })
        .collect();
    let mut bad = sigs[0].clone();
    bad[100] ^= 1;
    assert!(!check(&bad, &m[0], &pk));
    Lane { scheme, imp, pk: pk_len, sig: sigs[0].len(), n, verify: Box::new(move |i| check(&sigs[i], &m[i], &pk)) }
}

#[cfg(pqclean)]
fn pqclean_lanes() -> Vec<Lane> {
    use pq::*;
    // SAFETY (all closures): pointers and lengths come from live slices sized by the scheme's API.
    vec![
        pqclean("Falcon-512 (padded, 666 B)", IMP, (897, 1281, 666), 64, falcon_keypair,
            |s, m, sk| { let mut l = 0; assert_eq!(unsafe { falcon_sign(s.as_mut_ptr(), &mut l, m.as_ptr(), m.len(), sk.as_ptr()) }, 0); l },
            |s, m, pk| unsafe { falcon_verify(s.as_ptr(), s.len(), m.as_ptr(), m.len(), pk.as_ptr()) } == 0),
        pqclean("ML-DSA-44", IMP, (1312, 2560, 2420), 64, mldsa_keypair,
            |s, m, sk| { let mut l = 0; assert_eq!(unsafe { mldsa_sign(s.as_mut_ptr(), &mut l, m.as_ptr(), m.len(), [].as_ptr(), 0, sk.as_ptr()) }, 0); l },
            |s, m, pk| unsafe { mldsa_verify(s.as_ptr(), s.len(), m.as_ptr(), m.len(), [].as_ptr(), 0, pk.as_ptr()) } == 0),
        pqclean("SPHINCS+-SHA2-128s-simple", "PQClean clean, C", (32, 64, 7856), 2, sphincs_keypair,
            |s, m, sk| { let mut l = 0; assert_eq!(unsafe { sphincs_sign(s.as_mut_ptr(), &mut l, m.as_ptr(), m.len(), sk.as_ptr()) }, 0); l },
            |s, m, pk| unsafe { sphincs_verify(s.as_ptr(), s.len(), m.as_ptr(), m.len(), pk.as_ptr()) } == 0),
    ]
}

#[cfg(not(pqclean))]
fn pqclean_lanes() -> Vec<Lane> {
    eprintln!("PQClean lanes not built (set PQCLEAN at build time)");
    Vec::new()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let out = args.get(1).expect("usage: speed OUT [SECONDS]");
    let secs: f64 = args.get(2).map_or(3.0, |s| s.parse().expect("seconds"));
    let threads = thread::available_parallelism().map_or(1, |n| n.get());
    let mut f = File::create(out).expect("output file");
    let mut lanes = vec![ours(32), ml_dsa(64), slh_dsa(4)];
    lanes.extend(pqclean_lanes());
    println!("{:<27} {:<22} {:>5} {:>5} | {:>9} {:>8} | {:>10} {:>9} {:>6}  load",
        "scheme", "implementation", "pk", "sig", "1 core/s", "us/ver", "all/s wall", "per cpu s", "thr");
    for l in &lanes {
        let load0 = load();
        let (k1, c1, w1) = spin(l, secs, Instant::now());
        let ready = Barrier::new(threads);
        let start = OnceLock::new();
        let all: Vec<(u64, f64, f64)> = thread::scope(|s| {
            let hs: Vec<_> = (0..threads).map(|_| s.spawn(|| {
                ready.wait();
                spin(l, secs, *start.get_or_init(Instant::now))
            })).collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let (ka, ca) = all.iter().fold((0, 0.0), |a, x| (a.0 + x.0, a.1 + x.1));
        let wa = all.iter().map(|x| x.2).fold(0.0, f64::max);
        let load1 = load();
        println!("{:<27} {:<22} {:>5} {:>5} | {:>9.0} {:>8.1} | {:>10.0} {:>9.0} {:>6}  {load0:.1}->{load1:.1}",
            l.scheme, l.imp, l.pk, l.sig, k1 as f64 / c1, 1e6 * c1 / k1 as f64, ka as f64 / wa, ka as f64 / ca, threads);
        writeln!(f, "{{\"scheme\":\"{}\",\"impl\":\"{}\",\"pk_bytes\":{},\"sig_bytes\":{},\"signatures\":{},\
            \"one_core\":{{\"verifications\":{k1},\"cpu_s\":{c1:.4},\"wall_s\":{w1:.4},\"per_cpu_s\":{:.1},\"us_per_verification\":{:.3}}},\
            \"all_cores\":{{\"threads\":{threads},\"verifications\":{ka},\"cpu_s\":{ca:.4},\"wall_s\":{wa:.4},\"per_wall_s\":{:.1},\"per_cpu_s\":{:.1}}},\
            \"load_before\":{load0:.2},\"load_after\":{load1:.2}}}",
            l.scheme, l.imp, l.pk, l.sig, l.n, k1 as f64 / c1, 1e6 * c1 / k1 as f64, ka as f64 / wa, ka as f64 / ca)
            .expect("write");
    }
}
