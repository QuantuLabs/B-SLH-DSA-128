use litesvm::LiteSVM;
use rayon::ThreadPoolBuilder;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use b_slh_dsa_128::sets::ALL;
use b_slh_dsa_128_sign::Signer as FvSigner;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{error::InstructionError, AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::{v1, VersionedMessage};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;
use solana_transaction_error::TransactionError;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::{fs::File, io::Write, time::Instant};

const PROGRAM: Address = Address::new_from_array([0x5f; 32]);
const STAGE: Address = Address::new_from_array([0x5e; 32]);
const MAX_WIRE: usize = 4096;
/// Signatures timed on a single thread per set when `PASSES` is not set.
const SINGLE: usize = 16;
/// Context of the signature sent staged in an account: the longest allowed.
const CTX255: [u8; 255] = [0xc5; 255];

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

/// Heap bytes in use, the peak restarting from there.
fn mark() -> usize {
    let now = HEAP.load(Relaxed);
    PEAK.store(now, Relaxed);
    now
}

fn mib(bytes: usize) -> f64 {
    bytes as f64 / (1 << 20) as f64
}

struct Bench {
    svm: LiteSVM,
    payer: Keypair,
}

struct Sent {
    tx_bytes: usize,
    staged: bool,
    cu: u64,
    error: Option<TransactionError>,
}

impl Bench {
    fn tx(&self, ix: Instruction) -> (VersionedTransaction, usize) {
        let config = v1::TransactionConfig::empty().with_compute_unit_limit(1_400_000)
            .with_loaded_accounts_data_size_limit(64 * 1024 * 1024);
        let msg = v1::Message::try_compile_with_config(&self.payer.pubkey(), &[ix], self.svm.latest_blockhash(), config)
            .expect("compile");
        let tx = VersionedTransaction::try_new(VersionedMessage::V1(msg), &[&self.payer]).expect("sign tx");
        let n = wincode::serialize(&tx).expect("serialize").len();
        (tx, n)
    }

    /// Sends `head ∥ sig` inline when it fits one transaction, otherwise stages `sig` in an account.
    fn send(&mut self, head: &[u8], sig: &[u8], force_stage: Option<bool>) -> Sent {
        self.svm.expire_blockhash();
        let inline = Instruction::new_with_bytes(PROGRAM, &[head, sig].concat(), vec![]);
        let (mut tx, mut tx_bytes) = self.tx(inline);
        let staged = force_stage.unwrap_or(tx_bytes > MAX_WIRE);
        if staged {
            let lamports = self.svm.minimum_balance_for_rent_exemption(sig.len());
            let account = Account { lamports, data: sig.to_vec(), owner: PROGRAM, executable: false, rent_epoch: 0 };
            self.svm.set_account(STAGE, account).expect("stage");
            let ix = Instruction::new_with_bytes(PROGRAM, head, vec![AccountMeta::new_readonly(STAGE, false)]);
            (tx, tx_bytes) = self.tx(ix);
        }
        assert!(tx_bytes <= MAX_WIRE, "transaction has {tx_bytes} bytes");
        let (cu, error) = match self.svm.send_transaction(tx) {
            Ok(m) => (m.compute_units_consumed, None),
            Err(f) => (f.meta.compute_units_consumed, Some(f.err)),
        };
        Sent { tx_bytes, staged, cu, error }
    }
}

fn head(set: u8, ctx: &[u8], pk: &[u8; 32], msg: &[u8; 32]) -> Vec<u8> {
    [&[set, ctx.len() as u8][..], ctx, pk, msg].concat()
}

fn message(i: usize) -> [u8; 32] {
    Sha256::digest((i as u64).to_le_bytes()).into()
}

/// Adds `"scope": "verify"` and, for staged rows, `"staged_sig_bytes"`.
fn row(mut v: Value) -> Value {
    v["scope"] = json!("verify");
    if v["staged"] == json!(true) {
        v["staged_sig_bytes"] = v["sig_bytes"].clone();
    }
    v
}

fn median<T: Copy + PartialOrd>(v: &mut [T]) -> T {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[v.len() / 2]
}

/// Value of rank `ceil(p·n)` in `v` sorted.
fn rank(v: &mut [f64], p: f64) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[((p * v.len() as f64).ceil() as usize).max(1) - 1]
}

/// CPU time of this process in seconds, from `ps`.
fn cpu_s() -> f64 {
    let out = std::process::Command::new("ps").args(["-o", "time=", "-p", &std::process::id().to_string()]).output().expect("ps");
    String::from_utf8_lossy(&out.stdout).trim().split(':').fold(0.0, |t, x| t * 60.0 + x.parse::<f64>().expect("ps time"))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let elf_path = args.get(1).expect("usage: litesvm <ELF> [COUNT [SET ...]]");
    let count: usize = args.get(2).map_or(16, |c| c.parse().expect("COUNT"));
    let names = &args[args.len().min(3)..];
    for n in names {
        assert!(ALL.iter().any(|&(m, _)| m == n), "unknown set {n}");
    }
    let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
    let keygen_pool = ThreadPoolBuilder::new().num_threads(cores).build().expect("pool");
    // Extra signing passes over the same messages: `PASSES=4,1` signs every message again on 4 threads, then
    // on 1; unset, the first 16 messages on 1 thread.
    let passes: Vec<(usize, Option<usize>)> = match std::env::var("PASSES") {
        Ok(v) => v.split(',').map(|t| (t.trim().parse().expect("PASSES"), None)).collect(),
        Err(_) => vec![(1, Some(SINGLE))],
    };
    let pools: Vec<_> = passes.iter().map(|&(t, n)| (t, n, ThreadPoolBuilder::new().num_threads(t).build().expect("pool"))).collect();
    let threads = rayon::current_num_threads();
    let elf = std::fs::read(elf_path).expect("read ELF");
    let elf_sha256: String = Sha256::digest(&elf).iter().map(|b| format!("{b:02x}")).collect();
    let mut svm = LiteSVM::new().with_sigverify(true).with_blockhash_check(true);
    svm.add_program(PROGRAM, &elf).expect("load program");
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 1_000_000_000_000).expect("airdrop");
    let mut b = Bench { svm, payer };
    let out_path = concat!(env!("CARGO_MANIFEST_DIR"), "/litesvm.jsonl");
    let mut out = File::create(out_path).expect("measurements");
    let mut failures = 0;
    let mut rows = Vec::new();
    let invalid_sig = Some(TransactionError::InstructionError(0, InstructionError::Custom(1)));
    let invalid_data = Some(TransactionError::InstructionError(0, InstructionError::InvalidInstructionData));

    for (id, &(name, p)) in ALL.iter().enumerate() {
        if !names.is_empty() && !names.iter().any(|n| n == name) {
            continue;
        }
        let id = id as u8;
        let (t, cpu, heap0) = (Instant::now(), cpu_s(), mark());
        let signer = keygen_pool.install(|| FvSigner::new(p, [id + 1; 16], [id + 0x11; 16], [id + 0x21; 16]));
        let keygen_ms = t.elapsed().as_secs_f64() * 1e3;
        let keygen_cpu_s = cpu_s() - cpu;
        let (keygen_peak, held) = (PEAK.load(Relaxed) - heap0, HEAP.load(Relaxed) - heap0);
        let pk = signer.public_key();
        let seed: [u8; 16] = pk[..16].try_into().expect("seed");
        let hash_calls = p.hash_calls();
        let mut record = |v: Value| writeln!(out, "{v}").expect("write");
        let (mut cus, mut sign_ms, mut last, mut sigs) = (Vec::new(), Vec::new(), None, Vec::new());
        let mut staged_set = false;
        for i in 0..count {
            let msg = message(i);
            let t = Instant::now();
            let sig = signer.sign(b"", &msg, Some(seed)).expect("sign");
            let ms = t.elapsed().as_secs_f64() * 1e3;
            sign_ms.push(ms);
            let s = b.send(&head(id, b"", &pk, &msg), &sig, None);
            let accepted = s.error.is_none();
            if !accepted {
                failures += 1;
                eprintln!("{name} case {i}: {:?}", s.error);
            }
            staged_set = s.staged;
            cus.push(s.cu);
            record(row(json!({"set": name, "case": i, "sig_bytes": sig.len(), "tx_bytes": s.tx_bytes, "staged": s.staged,
                "cu": s.cu, "hash_calls": hash_calls, "accepted": accepted, "sign_ms": ms, "threads": threads, "keygen_ms": keygen_ms,
                "elf_bytes": elf.len(), "elf_sha256": elf_sha256})));
            sigs.push(sig.clone());
            last = Some((msg, sig, s.tx_bytes));
        }
        let staged_sig = signer.sign(&CTX255, &message(0), Some(seed)).expect("sign");
        let staged_head = head(id, &CTX255, &pk, &message(0));
        let s = b.send(&staged_head, &staged_sig, Some(true));
        if s.error.is_some() {
            failures += 1;
            eprintln!("{name} staged_ctx255: {:?}", s.error);
        }
        let staged_cu = s.cu;
        record(row(json!({"set": name, "case": "staged_ctx255", "ctx_bytes": CTX255.len(), "sig_bytes": staged_sig.len(),
            "tx_bytes": s.tx_bytes, "staged": s.staged, "cu": s.cu, "hash_calls": hash_calls, "accepted": s.error.is_none(),
            "elf_bytes": elf.len(), "elf_sha256": elf_sha256})));
        let (mut pass_stats, mut transient) = (Vec::new(), 0);
        for (threads, n, pool) in &pools {
            let mut ms = Vec::new();
            let base = mark();
            for (i, sig) in sigs.iter().take(n.unwrap_or(count)).enumerate() {
                let msg = message(i);
                let t = Instant::now();
                let again = pool.install(|| signer.sign(b"", &msg, Some(seed))).expect("sign");
                ms.push(t.elapsed().as_secs_f64() * 1e3);
                if &again != sig {
                    failures += 1;
                    eprintln!("{name} case {i}: signature differs on {threads} thread(s)");
                }
            }
            transient = transient.max(PEAK.load(Relaxed) - base);
            let med = median(&mut ms);
            pass_stats.push(json!({"threads": threads, "count": ms.len(), "median_ms": med, "p95_ms": rank(&mut ms, 0.95),
                "max_ms": rank(&mut ms, 1.0)}));
        }
        let (msg, sig, tx_bytes) = last.expect("COUNT must be positive");
        let mut flipped = sig.clone();
        flipped[sig.len() / 2] ^= 1;
        let mut wrong_pk = pk;
        wrong_pk[31] ^= 1;
        let stage = Some(staged_set);
        let mut staged_flipped = staged_sig.clone();
        staged_flipped[staged_sig.len() / 2] ^= 1;
        let negatives = [
            ("flipped_bit", head(id, b"", &pk, &msg), flipped, stage, &invalid_sig),
            ("wrong_message", head(id, b"", &pk, &message(count)), sig.clone(), stage, &invalid_sig),
            ("wrong_public_key", head(id, b"", &wrong_pk, &msg), sig.clone(), stage, &invalid_sig),
            ("unknown_set", head(ALL.len() as u8, b"", &pk, &msg), sig.clone(), stage, &invalid_data),
            ("truncated", head(id, b"", &pk, &msg)[..40].to_vec(), Vec::new(), Some(false), &invalid_data),
            ("staged_flipped_bit", staged_head, staged_flipped, Some(true), &invalid_sig),
        ];
        for (case, h, s_bytes, force, expected) in negatives {
            let s = b.send(&h, &s_bytes, force);
            let ok = &s.error == expected;
            if !ok {
                failures += 1;
                eprintln!("{name} {case}: got {:?}, expected {:?}", s.error, expected);
            }
            record(row(json!({"set": name, "case": case, "sig_bytes": s_bytes.len(), "tx_bytes": s.tx_bytes, "staged": s.staged,
                "cu": s.cu, "accepted": s.error.is_none(), "error": format!("{:?}", s.error),
                "expected": ok, "elf_bytes": elf.len(), "elf_sha256": elf_sha256})));
        }
        let (cu_min, cu_max) = (*cus.iter().min().unwrap(), *cus.iter().max().unwrap());
        let cu_median = median(&mut cus);
        let sign_ms_median = median(&mut sign_ms);
        let (sign_p95, sign_max) = (rank(&mut sign_ms, 0.95), rank(&mut sign_ms, 1.0));
        let summary = json!({"set": name, "summary": true, "count": count, "cu_min": cu_min, "cu_median": cu_median,
            "cu_max": cu_max, "tx_bytes": tx_bytes, "sig_bytes": sig.len(), "staged": staged_set, "hash_calls": hash_calls,
            "keygen_ms": keygen_ms, "keygen_cpu_s": keygen_cpu_s, "threads": threads, "sign_ms": sign_ms_median, "sign_p95_ms": sign_p95, "sign_max_ms": sign_max,
            "passes": pass_stats, "keygen_peak_mib": mib(keygen_peak), "signer_mib": mib(held), "sign_transient_mib": mib(transient),
            "staged_ctx255_cu": staged_cu, "elf_bytes": elf.len(), "elf_sha256": elf_sha256});
        record(row(summary));
        let mut extra: String = pass_stats.iter().map(|s| format!(" | t{} {:.1}/{:.1}/{:.1}", s["threads"], s["median_ms"].as_f64().unwrap(),
            s["p95_ms"].as_f64().unwrap(), s["max_ms"].as_f64().unwrap())).collect();
        extra += &format!(" | staged ctx255 {staged_cu} CU");
        rows.push((name, [cu_min, cu_median, cu_max, tx_bytes as u64, sig.len() as u64, hash_calls as u64], staged_set,
            [keygen_ms / 1e3, keygen_cpu_s, sign_ms_median, sign_p95, sign_max, mib(held)], extra));
    }

    println!("ELF {} bytes, sha256 {elf_sha256}; signing on {threads} threads, then the passes (median/p95/max ms)", elf.len());
    println!("{:<10} {:>9} {:>9} {:>9} {:>8} {:>9} {:>6} {:>6} {:>9} {:>9} {:>9} {:>9} {:>9} {:>9}",
        "set", "cu_min", "cu_med", "cu_max", "tx_B", "sig_B", "staged", "hash", "keygen_s", "kg_cpu_s", "sign_ms", "p95_ms", "max_ms",
        "signer_MiB");
    for (name, n, staged, t, extra) in rows {
        println!("{:<10} {:>9} {:>9} {:>9} {:>8} {:>9} {:>6} {:>6} {:>9.1} {:>9.0} {:>9.1} {:>9.1} {:>9.1} {:>9.1}{extra}",
            name, n[0], n[1], n[2], n[3], n[4], staged, n[5], t[0], t[1], t[2], t[3], t[4], t[5]);
    }
    if failures > 0 {
        eprintln!("{failures} expectation(s) failed");
        std::process::exit(1);
    }
}
