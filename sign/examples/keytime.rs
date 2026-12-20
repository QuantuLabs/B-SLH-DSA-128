//! Key generation and signing times of one set: `keytime SET THREADS[,THREADS..] [COUNT [TOP]]`.
//! SET is a name of `sets::ALL` or `h0,h1,q0,q1,k,a,fq,z,lgw,l,t`; TOP replaces the top-tree height.

use rayon::ThreadPoolBuilder;
use sha2::digest::generic_array::GenericArray;
use b_slh_dsa_128::hash::{N, PREFIX};
use b_slh_dsa_128::{sets::ALL, Params};
use b_slh_dsa_128_sign::Signer;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::time::Instant;

/// Heap bytes in use and the highest value since the last `mark`.
static HEAP: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);

struct Counting;

// SAFETY: every call is forwarded to `System` with the same arguments.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let p = System.alloc(l);
        if !p.is_null() {
            PEAK.fetch_max(HEAP.fetch_add(l.size(), Relaxed) + l.size(), Relaxed);
        }
        p
    }

    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        System.dealloc(p, l);
        HEAP.fetch_sub(l.size(), Relaxed);
    }
}

#[global_allocator]
static ALLOC: Counting = Counting;

fn mark() -> usize {
    let now = HEAP.load(Relaxed);
    PEAK.store(now, Relaxed);
    now
}

fn mib(bytes: usize) -> f64 {
    bytes as f64 / (1 << 20) as f64
}

extern "C" {
    fn getloadavg(loadavg: *mut f64, nelem: i32) -> i32;
    fn getrusage(who: i32, usage: *mut [i64; 18]) -> i32;
}

/// One-minute load average.
fn load() -> f64 {
    let mut l = [0.0f64; 3];
    // SAFETY: `l` holds the three values requested.
    unsafe { getloadavg(l.as_mut_ptr(), 3) };
    l[0]
}

/// User and system CPU seconds of this process.
fn cpu() -> f64 {
    let mut r = [0i64; 18];
    // SAFETY: `r` has the size of `struct rusage` on 64-bit macOS, Linux and Android.
    unsafe { getrusage(0, &mut r) };
    let tv = |i: usize| r[i] as f64 + (r[i + 1] as i32) as f64 * 1e-6;
    tv(0) + tv(2)
}

/// SHA-256 compressions of key generation: the leaves and nodes of the top tree.
fn keygen_work(p: &Params) -> f64 {
    let j = p.layers as usize - 1;
    let (h, q, l) = (p.tree_heights[j] as u32, p.tree_quat[j] as u32, p.wots_chains as usize);
    let leaf = ((l as u64) << p.wots_bits) + (PREFIX + N * l + 9).div_ceil(64) as u64;
    let (mut nodes, mut width) = (0u64, 1u64 << h);
    for t in 0..h - q {
        width >>= if t < q { 2 } else { 1 };
        nodes += width;
    }
    ((leaf << h) + 2 * nodes) as f64
}

/// Single-lane rate of `sha2::compress256`, compressions per second.
fn sha2_rate() -> f64 {
    let (mut s, b, n) = ([0u32; 8], [GenericArray::default()], 1u32 << 22);
    let t = Instant::now();
    for _ in 0..n {
        sha2::compress256(&mut s, &b);
    }
    std::hint::black_box(s);
    n as f64 / t.elapsed().as_secs_f64()
}

fn main() {
    let usage = "usage: keytime SET THREADS[,THREADS..] [COUNT [TOP]]";
    let a: Vec<String> = std::env::args().collect();
    let name = a.get(1).expect(usage);
    let mut p = match ALL.iter().find(|(n, _)| n == name) {
        Some(&(_, p)) => *p,
        None => {
            let v: Vec<u16> = name.split(',').map(|x| x.parse().expect(usage)).collect();
            assert_eq!(v.len(), 11, "{usage}");
            let b = |i: usize| u8::try_from(v[i]).expect("parameters before T must fit in u8");
            Params {
                layers: if b(1) == 0 { 1 } else { 2 },
                tree_heights: [b(0), b(1)],
                tree_quat: [b(2), b(3)],
                fors_trees: b(4),
                fors_height: b(5),
                fors_quat: b(6),
                zero_bits: b(7),
                wots_bits: b(8),
                wots_chains: b(9),
                wots_steps: v[10],
            }
        }
    };
    let threads: Vec<usize> = a.get(2).expect(usage).split(',').map(|t| t.parse().expect(usage)).collect();
    let count: usize = a.get(3).map_or(30, |c| c.parse().expect(usage));
    assert!(!threads.contains(&0), "thread counts must be positive");
    assert!(count > 0, "sample count must be positive");
    if let Some(top) = a.get(4) {
        p.tree_heights[p.layers as usize - 1] = top.parse().expect(usage);
    }
    assert!(p.is_valid(), "invalid parameters");
    #[cfg(target_arch = "aarch64")]
    let hw = std::arch::is_aarch64_feature_detected!("sha2");
    #[cfg(not(target_arch = "aarch64"))]
    let hw = false;
    let work = keygen_work(&p);
    println!(
        "{name} h={:?} q={:?} sig {} B | keygen {:.3e} compressions | sha2 detected {hw}, sha2 crate one lane {:.1} Mc/s",
        p.tree_heights,
        p.tree_quat,
        p.signature_len(),
        work,
        sha2_rate() / 1e6
    );
    for &t in &threads {
        let pool = ThreadPoolBuilder::new().num_threads(t).build().expect("pool");
        let (l0, base, c0) = (load(), mark(), cpu());
        let start = Instant::now();
        let signer = pool.install(|| Signer::new(&p, [1; 16], [2; 16], [3; 16]));
        let kg = start.elapsed().as_secs_f64();
        let kg_cpu = cpu() - c0;
        let (kg_peak, held) = (PEAK.load(Relaxed) - base, HEAP.load(Relaxed) - base);
        let (l1, base, c1) = (load(), mark(), cpu());
        let mut ms: Vec<f64> = (0..count)
            .map(|i| {
                let mut msg = [0u8; 32];
                msg[..8].copy_from_slice(&(i as u64).to_le_bytes());
                let t = Instant::now();
                pool.install(|| signer.sign(b"", &msg, None)).expect("sign");
                t.elapsed().as_secs_f64() * 1e3
            })
            .collect();
        let sign_peak = PEAK.load(Relaxed) - base;
        let sign_cpu = (cpu() - c1) * 1e3 / count as f64;
        ms.sort_by(f64::total_cmp);
        let rank = |f: f64| ms[((f * ms.len() as f64).ceil() as usize).max(1) - 1];
        println!(
            "threads {t:>2} | keygen {kg:8.2} s, {:6.1} Mc/s ({:5.1} per thread, {:5.1} per CPU-s), peak {:5.1} MiB, signer {:5.1} MiB, \
             load {l0:.1} | sign median {:7.1} p95 {:7.1} max {:7.1} ms, {sign_cpu:7.1} CPU-ms each, peak {:5.1} MiB, load {l1:.1} -> {:.1}",
            work / kg / 1e6,
            work / kg / 1e6 / t as f64,
            work / kg_cpu / 1e6,
            mib(kg_peak),
            mib(held),
            rank(0.5),
            rank(0.95),
            rank(1.0),
            mib(sign_peak),
            load()
        );
    }
}
