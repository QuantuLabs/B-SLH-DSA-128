//! Verifies B-SLH-DSA-128 signatures on a local validator over JSON-RPC and runs the same
//! transaction bytes in LiteSVM 0.18.1 for comparison.
//!
//! Usage: `slh-dsa-fv-localnet sign <FILE> [SET...]`, then, with the validator up,
//! `slh-dsa-fv-localnet send <RPC_URL> <PAYER_KEYPAIR> <PROGRAM_ID> <ELF> <FILE>`, RPC on 127.0.0.1 only.
//! `sign` also writes, in `staged/` next to FILE, one account per set holding a signature under a 255-byte
//! context, for the validator's `--account-dir`; `send` verifies it from that account.
use base64::{engine::general_purpose::STANDARD as B64, Engine};
use litesvm::LiteSVM;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use slh_dsa_fv::sets::ALL;
use slh_dsa_fv_sign::Signer as FvSigner;
use solana_account::Account;
use solana_address::Address;
use solana_hash::Hash;
use solana_instruction::{error::InstructionError, AccountMeta, Instruction};
use solana_keypair::{read_keypair_file, Keypair};
use solana_message::{v1, VersionedMessage};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;
use solana_transaction_error::TransactionError;
use std::{
    fs::File,
    io::Write,
    process::Command,
    thread::sleep,
    time::{Duration, Instant},
};

const MAX_WIRE: u64 = 4096;
const CASES: usize = 8;
const CTX: &[u8; 16] = b"slh-dsa-fv-local";
/// Context of the signature verified from an account, as in the bench.
const CTX255: [u8; 255] = [0xc5; 255];
const STAGED_LAMPORTS: u64 = 1_000_000_000;

/// The account that holds the staged signature of set `id`.
fn staged_address(id: u8) -> Address {
    let mut a = [0x5e; 32];
    a[0] = id;
    Address::new_from_array(a)
}

/// The limits of the LiteSVM bench.
fn bench_config() -> v1::TransactionConfig {
    limits(1_400_000, 64 * 1024 * 1024)
}

fn limits(cu: u32, data: u32) -> v1::TransactionConfig {
    v1::TransactionConfig::empty().with_compute_unit_limit(cu).with_loaded_accounts_data_size_limit(data)
}

struct Local {
    url: String,
    payer: Keypair,
    program: Address,
    svm: LiteSVM,
}

impl Local {
    fn rpc(&self, method: &str, params: Value) -> Value {
        let body = json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).to_string();
        let out = Command::new("curl")
            .args(["-sS", "--max-time", "30", "-H", "Content-Type: application/json", "--data-binary", &body, &self.url])
            .output()
            .expect("run curl");
        serde_json::from_slice(&out.stdout)
            .unwrap_or_else(|_| panic!("{method}: {}", String::from_utf8_lossy(&out.stderr)))
    }

    fn tx(&self, data: &[u8], accounts: Vec<AccountMeta>, config: v1::TransactionConfig) -> (VersionedTransaction, Vec<u8>) {
        let r = self.rpc("getLatestBlockhash", json!([{"commitment": "confirmed"}]));
        let blockhash: Hash = r["result"]["value"]["blockhash"].as_str().expect("blockhash").parse().expect("hash");
        let ix = Instruction::new_with_bytes(self.program, data, accounts);
        let msg = v1::Message::try_compile_with_config(&self.payer.pubkey(), &[ix], blockhash, config).expect("compile");
        let tx = VersionedTransaction::try_new(VersionedMessage::V1(msg), &[&self.payer]).expect("sign tx");
        let wire = wincode::serialize(&tx).expect("serialize");
        (tx, wire)
    }

    /// Runs one transaction in LiteSVM, then through `simulateTransaction`, then lands it with
    /// `sendTransaction` (no preflight) and reads its metadata with `getTransaction`.
    fn run(&mut self, data: &[u8], accounts: Vec<AccountMeta>, config: v1::TransactionConfig) -> Value {
        let (tx, wire) = self.tx(data, accounts, config);
        let b64 = B64.encode(&wire);
        let litesvm = if wire.len() as u64 <= MAX_WIRE {
            let (m, err) = match self.svm.send_transaction(tx) {
                Ok(m) => (m, None),
                Err(f) => (f.meta, Some(f.err)),
            };
            json!({"cu": m.compute_units_consumed, "err": err, "fee": m.fee, "loaded_bytes": m.loaded_accounts_data_size})
        } else {
            Value::Null
        };
        let r = self.rpc("simulateTransaction", json!([b64, {"encoding": "base64", "sigVerify": true, "commitment": "confirmed"}]));
        let v = &r["result"]["value"];
        let simulate = if v.is_null() {
            json!({"rpc_error": r["error"]})
        } else {
            json!({"cu": v["unitsConsumed"], "err": v["err"], "fee": v["fee"], "loaded_bytes": v["loadedAccountsDataSize"],
                "logs": if v["err"].is_null() { Value::Null } else { v["logs"].clone() }})
        };
        json!({"tx_bytes": wire.len(), "litesvm": litesvm, "simulate": simulate, "chain": self.land(&b64)})
    }

    fn land(&self, b64: &str) -> Value {
        let r = self.rpc("sendTransaction", json!([b64, {"encoding": "base64", "skipPreflight": true}]));
        let Some(sig) = r["result"].as_str() else { return json!({"rpc_error": r["error"]}) };
        let t = Instant::now();
        while t.elapsed() < Duration::from_secs(30) {
            let params = json!([sig, {"encoding": "base64", "commitment": "confirmed", "maxSupportedTransactionVersion": 1}]);
            let r = self.rpc("getTransaction", params);
            if !r["error"].is_null() {
                return json!({"signature": sig, "rpc_error": r["error"]});
            }
            let m = &r["result"]["meta"];
            if !m.is_null() {
                return json!({"signature": sig, "slot": r["result"]["slot"], "version": r["result"]["version"],
                    "cu": m["computeUnitsConsumed"], "cost_units": m["costUnits"], "fee": m["fee"], "err": m["err"],
                    "logs": if m["err"].is_null() { Value::Null } else { m["logMessages"].clone() },
                    "confirm_ms": t.elapsed().as_millis() as u64});
            }
            sleep(Duration::from_millis(200));
        }
        json!({"signature": sig, "rpc_error": "not confirmed within 30 s"})
    }
}

fn message(i: usize) -> [u8; 32] {
    Sha256::digest((i as u64).to_le_bytes()).into()
}

fn ix_data(set: u8, ctx: &[u8], pk: &[u8; 32], msg: &[u8; 32], sig: &[u8]) -> Vec<u8> {
    [&[set, ctx.len() as u8][..], ctx, pk, msg, sig].concat()
}

fn median(mut v: Vec<u64>) -> u64 {
    v.sort_unstable();
    v[v.len() / 2]
}

fn u(v: &Value) -> u64 {
    v.as_u64().unwrap_or(0)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match &args[1..] {
        [cmd, file, names @ ..] if cmd == "sign" => sign(file, names),
        [cmd, url, payer, program, elf, file] if cmd == "send" => send(url, payer, program, elf, file),
        _ => panic!("usage: slh-dsa-fv-localnet sign <FILE> [SET...] | send <RPC_URL> <PAYER_KEYPAIR> <PROGRAM_ID> <ELF> <FILE>"),
    }
}

/// Generates keys and signatures before the validator starts, so it runs only while transactions are sent.
fn sign(file: &str, names: &[String]) {
    assert!(names.iter().all(|n| ALL.iter().any(|(m, _)| m == n)), "unknown set name");
    let dir = std::path::Path::new(file).with_file_name("staged");
    std::fs::create_dir_all(&dir).expect("staged directory");
    let sets: Vec<Value> = ALL
        .iter()
        .enumerate()
        .filter(|(_, (n, _))| names.is_empty() || names.iter().any(|x| x == n))
        .map(|(id, &(name, p))| {
            let id = id as u8;
            let signer = FvSigner::new(p, [id + 1; 16], [id + 0x11; 16], [id + 0x21; 16]);
            let seed: [u8; 16] = signer.public_key()[..16].try_into().expect("seed");
            let cases: Vec<Value> = (0..CASES)
                .map(|i| {
                    let ctx: &[u8] = if i + 1 == CASES { CTX } else { b"" };
                    json!({"ctx": ctx, "msg": message(i), "sig": signer.sign(ctx, &message(i), Some(seed)).expect("sign")})
                })
                .collect();
            let sig = signer.sign(&CTX255, &message(0), Some(seed)).expect("sign");
            let account = staged_address(id);
            let dump = json!({"pubkey": account.to_string(), "account": {"lamports": STAGED_LAMPORTS, "data": [B64.encode(&sig), "base64"],
                "owner": Address::default().to_string(), "executable": false, "rentEpoch": 0, "space": sig.len()}});
            std::fs::write(dir.join(format!("{name}.json")), dump.to_string()).expect("write staged account");
            let staged = json!({"ctx": CTX255.to_vec(), "msg": message(0), "sig": sig, "account": account.to_string()});
            json!({"set": name, "id": id, "pk": signer.public_key(), "cases": cases, "staged": staged})
        })
        .collect();
    std::fs::write(file, Value::from(sets).to_string()).expect("write signatures");
}

fn send(url: &str, payer: &str, program: &str, elf_path: &str, file: &str) {
    assert!(url.starts_with("http://127.0.0.1:"), "local validator only");
    let sets: Vec<Value> = serde_json::from_str(&std::fs::read_to_string(file).expect("read signatures")).expect("signatures");
    let elf = std::fs::read(elf_path).expect("read ELF");
    let elf_sha256: String = Sha256::digest(&elf).iter().map(|b| format!("{b:02x}")).collect();
    let payer = read_keypair_file(payer).expect("payer keypair");
    let program: Address = program.parse().expect("program id");
    let mut svm = LiteSVM::new().with_sigverify(true).with_blockhash_check(false);
    svm.add_program(program, &elf).expect("load program");
    svm.airdrop(&payer.pubkey(), 1_000_000_000_000).expect("airdrop");
    let mut l = Local { url: url.to_string(), payer, program, svm };
    let version = l.rpc("getVersion", json!([]))["result"].clone();
    let bench: Vec<Value> = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../bench/measurements.jsonl"))
        .unwrap_or_default()
        .lines()
        .filter_map(|s| serde_json::from_str::<Value>(s).ok())
        .filter(|r| r["elf_sha256"] == json!(elf_sha256))
        .collect();
    let mut out = File::create(concat!(env!("CARGO_MANIFEST_DIR"), "/measurements.jsonl")).expect("measurements");
    let mut record = |v: &Value| writeln!(out, "{v}").expect("write");
    let mut failures = 0;
    let (mut summary, mut extra, mut staged) = (Vec::new(), Vec::new(), Vec::new());
    let custom1 = json!(TransactionError::InstructionError(0, InstructionError::Custom(1)));
    let bad_data = json!(TransactionError::InstructionError(0, InstructionError::InvalidInstructionData));
    record(&json!({"validator": version, "rpc": url, "program": program.to_string(), "elf_bytes": elf.len(), "elf_sha256": elf_sha256}));

    for set in &sets {
        let name = set["set"].as_str().expect("set name");
        let id = u(&set["id"]) as u8;
        let pk: [u8; 32] = serde_json::from_value(set["pk"].clone()).expect("public key");
        let mut rows = Vec::new();
        for (i, case) in set["cases"].as_array().expect("cases").iter().enumerate() {
            let ctx: Vec<u8> = serde_json::from_value(case["ctx"].clone()).expect("context");
            let msg: [u8; 32] = serde_json::from_value(case["msg"].clone()).expect("message");
            let sig: Vec<u8> = serde_json::from_value(case["sig"].clone()).expect("signature");
            let mut row = l.run(&ix_data(id, &ctx, &pk, &msg, &sig), vec![], bench_config());
            let fits = u(&row["tx_bytes"]) <= MAX_WIRE;
            let bench_cu = bench.iter().find(|r| ctx.is_empty() && r["set"] == json!(name) && r["case"] == json!(i)).map(|r| r["cu"].clone());
            let ok = if fits {
                let c = &row["chain"];
                c["err"].is_null() && c["cu"].is_u64() && row["litesvm"]["err"].is_null() && c["cu"] == row["litesvm"]["cu"]
                    && bench_cu.as_ref().is_none_or(|b| *b == row["litesvm"]["cu"])
            } else {
                !row["chain"]["rpc_error"].is_null()
            };
            if !ok {
                failures += 1;
                eprintln!("{name} case {i}: {row}");
            }
            row = json!({"set": name, "case": i, "ctx_bytes": ctx.len(), "sig_bytes": sig.len(), "fits": fits,
                "bench_cu": bench_cu, "ok": ok, "run": row});
            record(&row);
            rows.push((row, msg, sig));
        }
        summary.push((name, rows.iter().map(|r| r.0.clone()).collect::<Vec<_>>()));
        let st = &set["staged"];
        let ctx: Vec<u8> = serde_json::from_value(st["ctx"].clone()).expect("context");
        let msg: [u8; 32] = serde_json::from_value(st["msg"].clone()).expect("message");
        let sig: Vec<u8> = serde_json::from_value(st["sig"].clone()).expect("signature");
        let account: Address = st["account"].as_str().expect("account").parse().expect("account address");
        let stage = Account { lamports: STAGED_LAMPORTS, data: sig.clone(), owner: Address::default(), executable: false, rent_epoch: 0 };
        l.svm.set_account(account, stage).expect("stage");
        let r = l.run(&ix_data(id, &ctx, &pk, &msg, &[]), vec![AccountMeta::new_readonly(account, false)], bench_config());
        let bench_cu = bench.iter().find(|b| b["set"] == json!(name) && b["case"] == json!("staged_ctx255")).map(|b| b["cu"].clone());
        let c = &r["chain"];
        let ok = c["err"].is_null() && c["cu"].is_u64() && r["litesvm"]["err"].is_null() && c["cu"] == r["litesvm"]["cu"]
            && bench_cu.as_ref().is_none_or(|b| *b == r["litesvm"]["cu"]);
        if !ok {
            failures += 1;
            eprintln!("{name} staged_ctx255: {r}");
        }
        let row = json!({"set": name, "case": "staged_ctx255", "ctx_bytes": ctx.len(), "sig_bytes": sig.len(), "staged": true,
            "account": account.to_string(), "bench_cu": bench_cu, "ok": ok, "run": r});
        record(&row);
        staged.push(row);
        if !extra.is_empty() {
            continue;
        }
        let (_, msg, sig) = &rows[0];
        let mut flipped = sig.clone();
        flipped[sig.len() / 2] ^= 1;
        let mut wrong_pk = pk;
        wrong_pk[31] ^= 1;
        let good = ix_data(id, b"", &pk, msg, sig);
        let negatives = [
            ("flipped_byte", ix_data(id, b"", &pk, msg, &flipped), &custom1),
            ("wrong_message", ix_data(id, b"", &pk, &message(CASES), sig), &custom1),
            ("wrong_public_key", ix_data(id, b"", &wrong_pk, msg, sig), &custom1),
            ("unknown_set", ix_data(ALL.len() as u8, b"", &pk, msg, sig), &bad_data),
            ("truncated_signature", ix_data(id, b"", &pk, msg, &sig[..sig.len() - 16]), &custom1),
        ];
        for (case, data, expected) in negatives {
            let r = l.run(&data, vec![], bench_config());
            let ok = r["chain"]["err"] == *expected && r["litesvm"]["err"] == *expected && r["simulate"]["err"] == *expected;
            if !ok {
                failures += 1;
                eprintln!("{name} {case}: {r}");
            }
            let row = json!({"set": name, "case": case, "expected": expected, "ok": ok, "run": r});
            record(&row);
            extra.push(row);
        }
        let first = &rows[0].0["run"];
        let cu = u(&first["chain"]["cu"]) as u32;
        let loaded = first["simulate"]["loaded_bytes"].as_u64().unwrap_or(u(&first["litesvm"]["loaded_bytes"])) as u32;
        let probes = [
            ("no_limits", v1::TransactionConfig::empty()),
            ("cu_limit_only", v1::TransactionConfig::empty().with_compute_unit_limit(1_400_000)),
            ("data_limit_only", v1::TransactionConfig::empty().with_loaded_accounts_data_size_limit(64 * 1024 * 1024)),
            ("exact_limits", limits(cu, loaded)),
            ("cu_limit_minus_1", limits(cu.saturating_sub(1), loaded)),
            ("data_limit_minus_1", limits(cu, loaded.saturating_sub(1))),
        ];
        for (case, config) in probes {
            let r = l.run(&good, vec![], config);
            if case == "exact_limits" && !r["chain"]["err"].is_null() {
                failures += 1;
                eprintln!("{name} {case}: {r}");
            }
            let row = json!({"set": name, "case": case, "cu_limit": config.compute_unit_limit,
                "loaded_accounts_data_size_limit": config.loaded_accounts_data_size_limit, "run": r});
            record(&row);
            extra.push(row);
        }
    }

    println!("validator {} feature-set {} | ELF {} B sha256 {elf_sha256}", version["solana-core"], version["feature-set"], elf.len());
    println!("{:<8} {:>6} {:>6} {:>8} {:>6} {:>7} {:>7} {:>7} {:>7} {:>8} {:>5} {:>5} {:>9}",
        "set", "sig_B", "tx_B", "ctx16_B", "landed", "cu_min", "cu_med", "cu_max", "sim_med", "svm_med", "diff", "fee", "loaded_B");
    for (name, rows) in &summary {
        let landed: Vec<&Value> = rows.iter().filter(|r| r["run"]["chain"]["cu"].is_u64() && r["run"]["chain"]["err"].is_null()).collect();
        let pick = |k: &str, w: &str| landed.iter().map(|r| u(&r["run"][k][w])).collect::<Vec<_>>();
        let chain = pick("chain", "cu");
        if chain.is_empty() {
            println!("{name:<8} no transaction landed");
            continue;
        }
        let (svm, sim) = (median(pick("litesvm", "cu")), median(pick("simulate", "cu")));
        let med = median(chain.clone());
        println!("{:<8} {:>6} {:>6} {:>8} {:>6} {:>7} {:>7} {:>7} {:>7} {:>8} {:>5} {:>5} {:>9}",
            name, u(&rows[0]["sig_bytes"]), u(&rows[0]["run"]["tx_bytes"]), u(&rows[CASES - 1]["run"]["tx_bytes"]),
            format!("{}/{}", landed.len(), rows.len()), chain.iter().min().unwrap(), med, chain.iter().max().unwrap(), sim, svm,
            med as i64 - svm as i64, u(&landed[0]["run"]["chain"]["fee"]), u(&landed[0]["run"]["litesvm"]["loaded_bytes"]));
    }
    println!("{:<22} {:>5} {:>7} {:>7} {:>7} {:>5}  chain error", "case", "tx_B", "cu", "sim_cu", "svm_cu", "fee");
    for r in staged.iter().chain(&extra) {
        let x = &r["run"];
        let err = if x["chain"]["rpc_error"].is_null() { x["chain"]["err"].to_string() } else { format!("rpc: {}", x["chain"]["rpc_error"]) };
        println!("{:<22} {:>5} {:>7} {:>7} {:>7} {:>5}  {err}", r["case"].as_str().unwrap_or(""), u(&x["tx_bytes"]),
            u(&x["chain"]["cu"]), u(&x["simulate"]["cu"]), u(&x["litesvm"]["cu"]), u(&x["chain"]["fee"]));
    }
    if failures > 0 {
        eprintln!("{failures} expectation(s) failed");
        std::process::exit(1);
    }
}
