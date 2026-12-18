//! Measures the sample wallet of `../program`: bytes and compute units of SOL and SPL Token transfers authorised by a
//! B-SLH-DSA-128 signature in one version-1 transaction.
//!
//! Usage:
//! - `token-transfer-client verifier-id`
//! - `token-transfer-client litesvm <OUT> <LABEL=WALLET_ELF,VERIFIER_ELF>...`: runs every transaction in one LiteSVM
//!   per lane, the first lane being the reference. A lane whose label starts with `measure` runs a wallet built
//!   with `--features measure`, which logs the compute units around the verifier.
//! - `token-transfer-client localnet <OUT> <RPC_URL> <PAYER_KEYPAIR> <WALLET_ID> <WALLET_ELF> <VERIFIER_ELF>`: lands
//!   every transaction that fits on a local validator (127.0.0.1 only) and runs it in a LiteSVM mirror.
#![allow(clippy::needless_range_loop)]

use base64::{engine::general_purpose::STANDARD as B64, Engine};
use litesvm::LiteSVM;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use slh_dsa_fv_sign::Signer as FvSigner;
use solana_address::Address;
use solana_hash::Hash;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::{read_keypair_file, Keypair};
use solana_message::{v1, VersionedMessage};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;
use std::{
    fs::File,
    io::Write,
    process::Command,
    thread::sleep,
    time::{Duration, Instant},
};
use token_transfer_sample::{DOMAIN, SEED, SETS, VERIFIER, VERIFIER_SET};

const MAX_WIRE: usize = 4096;
const CASES: usize = 8;
const DECIMALS: u8 = 6;
const TOKEN: Address = Address::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const ATA: Address = Address::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
const SYSTEM: Address = Address::from_str_const("11111111111111111111111111111111");
const SYSVAR_INSTRUCTIONS: Address = Address::from_str_const("Sysvar1nstructions1111111111111111111111111");
const LOADER_V3: Address = Address::from_str_const("BPFLoaderUpgradeab1e11111111111111111111111");
const OPS: [&str; 3] = ["sol", "transfer", "transfer_checked"];
const PATTERNS: [&str; 3] = ["a_linked", "b_cpi", "c_sysvar"];

struct Wallet {
    name: &'static str,
    set: usize,
    signer: FvSigner,
    pk: [u8; 32],
    state: Address,
    ata: Address,
}

struct Lane {
    label: String,
    svm: LiteSVM,
}

struct Res {
    label: String,
    cu: u64,
    err: Value,
    logs: Vec<String>,
    extra: Value,
}

struct Sent {
    bytes: usize,
    bytes_fee: usize,
    layout: Value,
    res: Vec<Res>,
}

/// One summarised transaction: group, set, op, pattern, sizes, and compute units by lane (`chain` for the validator).
struct Row {
    group: &'static str,
    set: usize,
    op: usize,
    pattern: usize,
    bytes: usize,
    bytes_fee: usize,
    cu: Vec<(String, u64)>,
    verify: Vec<(String, u64)>,
}

struct Env {
    payer: Keypair,
    program: Address,
    mint: Address,
    lanes: Vec<Lane>,
    rpc: Option<String>,
    blockhash: Hash,
    count: u64,
    out: File,
    rows: Vec<Row>,
    failures: usize,
}

fn sha(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for p in parts {
        h.update(p);
    }
    h.finalize().into()
}

fn ata_of(owner: &Address, mint: &Address) -> Address {
    Address::find_program_address(&[owner.as_ref(), TOKEN.as_ref(), mint.as_ref()], &ATA).0
}

fn ata_create(payer: &Address, owner: &Address, mint: &Address) -> Instruction {
    let accounts = vec![
        AccountMeta::new(*payer, true),
        AccountMeta::new(ata_of(owner, mint), false),
        AccountMeta::new_readonly(*owner, false),
        AccountMeta::new_readonly(*mint, false),
        AccountMeta::new_readonly(SYSTEM, false),
        AccountMeta::new_readonly(TOKEN, false),
    ];
    Instruction { program_id: ATA, accounts, data: vec![1] }
}

fn pay(from: &Address, to: &Address, lamports: u64) -> Instruction {
    let data = [&2u32.to_le_bytes()[..], &lamports.to_le_bytes()].concat();
    Instruction { program_id: SYSTEM, accounts: vec![AccountMeta::new(*from, true), AccountMeta::new(*to, false)], data }
}

fn median(v: &[u64]) -> u64 {
    let mut v = v.to_vec();
    v.sort_unstable();
    v[v.len() / 2]
}

fn u(v: &Value) -> u64 {
    v.as_u64().unwrap_or(0)
}

/// Compute units of the verification: the logs of a `measure` wallet (pattern a), or what the verify program
/// consumed (patterns b and c).
fn verify_cu(logs: &[String], measure: bool, pattern: usize) -> Option<u64> {
    if pattern == 0 {
        if !measure {
            return None;
        }
        let r: Vec<u64> = logs
            .iter()
            .filter_map(|l| l.strip_prefix("Program consumption: ")?.strip_suffix(" units remaining")?.parse().ok())
            .collect();
        return (r.len() == 2).then(|| r[0] - r[1] - 100);
    }
    let prefix = format!("Program {VERIFIER} consumed ");
    logs.iter().find_map(|l| l.strip_prefix(&prefix)?.split(' ').next()?.parse().ok())
}

fn lane(label: &str, wallet_elf: &str, verifier_elf: &str, program: Address, payer: &Address) -> Lane {
    let mut svm = LiteSVM::new().with_sigverify(true).with_blockhash_check(false);
    svm.add_program(program, &std::fs::read(wallet_elf).expect("wallet ELF")).expect("load wallet");
    svm.add_program(VERIFIER, &std::fs::read(verifier_elf).expect("verifier ELF")).expect("load verifier");
    svm.airdrop(payer, 10_000_000_000_000).expect("airdrop");
    Lane { label: label.to_string(), svm }
}

fn elf_info(path: &str) -> Value {
    let elf = std::fs::read(path).expect("read ELF");
    let hex: String = Sha256::digest(&elf).iter().map(|b| format!("{b:02x}")).collect();
    json!({"path": path, "bytes": elf.len(), "sha256": hex})
}

impl Env {
    fn rpc(&self, method: &str, params: Value) -> Value {
        let url = self.rpc.as_ref().expect("rpc");
        let body = json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).to_string();
        let out = Command::new("curl")
            .args(["-sS", "--max-time", "30", "-H", "Content-Type: application/json", "--data-binary", &body, url])
            .output()
            .expect("run curl");
        serde_json::from_slice(&out.stdout).unwrap_or_else(|_| panic!("{method}: {}", String::from_utf8_lossy(&out.stderr)))
    }

    fn record(&mut self, v: Value) {
        writeln!(self.out, "{v}").expect("write");
    }

    fn fail(&mut self, what: String) {
        eprintln!("FAIL {what}");
        self.failures += 1;
        self.record(json!({"failure": what}));
    }

    /// A blockhash never used before, so that two transactions never share their bytes.
    fn fresh_blockhash(&mut self) -> Hash {
        if self.rpc.is_none() {
            self.count += 1;
            self.blockhash = Hash::new_from_array(sha(&[b"blockhash", &self.count.to_le_bytes()]));
            return self.blockhash;
        }
        loop {
            let r = self.rpc("getLatestBlockhash", json!([{"commitment": "confirmed"}]));
            let h: Hash = r["result"]["value"]["blockhash"].as_str().expect("blockhash").parse().expect("hash");
            if h != self.blockhash {
                self.blockhash = h;
                return h;
            }
            sleep(Duration::from_millis(50));
        }
    }

    fn compile(&self, ixs: &[Instruction], blockhash: Hash, fee: Option<u64>) -> (VersionedTransaction, v1::Message, Vec<u8>) {
        let mut config =
            v1::TransactionConfig::empty().with_compute_unit_limit(1_400_000).with_loaded_accounts_data_size_limit(64 << 20);
        if let Some(f) = fee {
            config = config.with_priority_fee(f);
        }
        let msg = v1::Message::try_compile_with_config(&self.payer.pubkey(), ixs, blockhash, config).expect("compile");
        let tx = VersionedTransaction::try_new(VersionedMessage::V1(msg.clone()), &[&self.payer]).expect("sign tx");
        let wire = wincode::serialize(&tx).expect("serialize");
        (tx, msg, wire)
    }

    /// Byte layout of a version-1 transaction, checked against its serialized length.
    fn layout(&self, m: &v1::Message, roles: &[(Address, &str)], wire: usize) -> Value {
        let role = |k: &Address| roles.iter().find(|r| r.0 == *k).map_or("?".to_string(), |r| r.1.to_string());
        let signatures = 64 * m.header.num_required_signatures as usize;
        let addresses: Vec<String> = m.account_keys.iter().map(role).collect();
        let ixs: Vec<Value> = m
            .instructions
            .iter()
            .map(|ix| json!({"program": role(&m.account_keys[ix.program_id_index as usize]), "header": 4,
                "account_indexes": ix.accounts.len(), "data": ix.data.len()}))
            .collect();
        let ix_bytes: usize = m.instructions.iter().map(|ix| 4 + ix.accounts.len() + ix.data.len()).sum();
        let total = signatures + 42 + m.config.size() + 32 * addresses.len() + ix_bytes;
        assert_eq!(total, wire, "layout does not add up");
        json!({"signatures": signatures, "fixed": 42, "config": m.config.size(), "addresses": addresses,
            "address_bytes": 32 * m.account_keys.len(), "instructions": ixs})
    }

    /// Runs `ixs` in every lane and, when it fits, on the validator. LiteSVM alone also runs a transaction that
    /// does not fit.
    fn send(&mut self, ixs: &[Instruction], roles: &[(Address, &str)]) -> Sent {
        let blockhash = self.fresh_blockhash();
        let (tx, wire, mut sent) = self.build(ixs, roles, blockhash);
        let mut res = Vec::new();
        if wire.len() <= MAX_WIRE || self.rpc.is_none() {
            if self.rpc.is_some() {
                res.push(self.land(&B64.encode(&wire)));
            }
            for lane in &mut self.lanes {
                let (m, err) = match lane.svm.send_transaction(tx.clone()) {
                    Ok(m) => (m, Value::Null),
                    Err(f) => (f.meta, json!(f.err)),
                };
                res.push(Res { label: lane.label.clone(), cu: m.compute_units_consumed, err, logs: m.logs, extra: Value::Null });
            }
        }
        sent.res = res;
        sent
    }

    /// The signed transaction, its bytes, and its sizes with and without a priority fee.
    fn build(&self, ixs: &[Instruction], roles: &[(Address, &str)], blockhash: Hash) -> (VersionedTransaction, Vec<u8>, Sent) {
        let (tx, msg, wire) = self.compile(ixs, blockhash, None);
        let (_, _, wire_fee) = self.compile(ixs, blockhash, Some(1));
        let layout = self.layout(&msg, roles, wire.len());
        let sent = Sent { bytes: wire.len(), bytes_fee: wire_fee.len(), layout, res: Vec::new() };
        (tx, wire, sent)
    }

    /// Lands a transaction with `sendTransaction` (no preflight) and reads its metadata with `getTransaction`.
    fn land(&self, b64: &str) -> Res {
        let t = Instant::now();
        let r = self.rpc("sendTransaction", json!([b64, {"encoding": "base64", "skipPreflight": true}]));
        let failed = |e: Value| Res { label: "chain".into(), cu: 0, err: json!({"rpc_error": e}), logs: vec![], extra: Value::Null };
        let Some(sig) = r["result"].as_str() else { return failed(r["error"].clone()) };
        while t.elapsed() < Duration::from_secs(30) {
            let params = json!([sig, {"encoding": "base64", "commitment": "confirmed", "maxSupportedTransactionVersion": 1}]);
            let r = self.rpc("getTransaction", params);
            if !r["error"].is_null() {
                return failed(r["error"].clone());
            }
            let m = &r["result"]["meta"];
            if !m.is_null() {
                let logs = m["logMessages"].as_array().map(|a| a.iter().filter_map(|l| l.as_str().map(String::from)).collect());
                return Res {
                    label: "chain".into(),
                    cu: u(&m["computeUnitsConsumed"]),
                    err: m["err"].clone(),
                    logs: logs.unwrap_or_default(),
                    extra: json!({"signature": sig, "slot": r["result"]["slot"], "version": r["result"]["version"],
                        "cost_units": m["costUnits"], "fee": m["fee"], "confirm_ms": t.elapsed().as_millis() as u64}),
                };
            }
            sleep(Duration::from_millis(200));
        }
        failed(json!(format!("{sig} not confirmed within 30 s")))
    }

    fn account(&self, a: &Address) -> Option<(u64, Vec<u8>)> {
        if self.rpc.is_none() {
            return self.lanes[0].svm.get_account(a).map(|x| (x.lamports, x.data));
        }
        let r = self.rpc("getAccountInfo", json!([a.to_string(), {"encoding": "base64", "commitment": "confirmed"}]));
        let v = &r["result"]["value"];
        let data = v["data"][0].as_str()?;
        Some((u(&v["lamports"]), B64.decode(data).expect("base64")))
    }

    fn nonce(&self, w: &Wallet) -> u64 {
        let (_, d) = self.account(&w.state).expect("state account");
        u64::from_le_bytes(d[34..42].try_into().unwrap())
    }

    fn balance(&self, op: usize, a: &Address) -> u64 {
        match self.account(a) {
            Some((lamports, _)) if op == 0 => lamports,
            Some((_, d)) if d.len() >= 72 => u64::from_le_bytes(d[64..72].try_into().unwrap()),
            _ => 0,
        }
    }

    /// Loads the validator's copy of an upgradeable program into the LiteSVM mirror.
    fn mirror(&mut self, program: Address) -> Value {
        let r = self.rpc("getAccountInfo", json!([program.to_string(), {"encoding": "base64"}]));
        let v = &r["result"]["value"];
        let owner: Address = v["owner"].as_str().expect("program owner").parse().expect("owner");
        let data = B64.decode(v["data"][0].as_str().expect("program data")).expect("base64");
        let elf = if owner == LOADER_V3 {
            let pd = Address::new_from_array(data[4..36].try_into().unwrap());
            let r = self.rpc("getAccountInfo", json!([pd.to_string(), {"encoding": "base64"}]));
            B64.decode(r["result"]["value"]["data"][0].as_str().expect("program data")).expect("base64")[45..].to_vec()
        } else {
            data
        };
        for lane in &mut self.lanes {
            lane.svm.add_program_with_loader(program, &elf, owner).expect("mirror program");
        }
        json!({"program": program.to_string(), "loader": owner.to_string(), "bytes": elf.len(),
            "sha256": Sha256::digest(&elf).iter().map(|b| format!("{b:02x}")).collect::<String>()})
    }

    /// Sends `ixs` and checks that every lane and the validator end with `expected` (null for success) and, with a
    /// validator, that the LiteSVM mirror used the same compute units.
    fn expect(&mut self, what: &str, ixs: &[Instruction], roles: &[(Address, &str)], expected: &Value) -> Sent {
        let s = self.send(ixs, roles);
        for r in &s.res {
            if r.err != *expected {
                let logs = r.logs.join("\n");
                self.fail(format!("{what} [{}]: got {}, expected {expected}\n{logs}", r.label, r.err));
            }
        }
        if let (Some(c), Some(l)) = (s.res.iter().find(|r| r.label == "chain"), s.res.iter().find(|r| r.label == "litesvm")) {
            if c.cu != l.cu {
                self.fail(format!("{what}: validator used {} compute units, LiteSVM {}", c.cu, l.cu));
            }
        }
        s
    }

    fn setup(&mut self, what: &str, ixs: &[Instruction]) {
        let s = self.expect(what, ixs, &[], &Value::Null);
        let cu: Vec<Value> = s.res.iter().map(|r| json!({"lane": r.label, "cu": r.cu, "extra": r.extra})).collect();
        self.record(json!({"setup": what, "tx_bytes": s.bytes, "results": cu}));
    }
}

/// `SHA-256(DOMAIN ∥ program id ∥ state ∥ nonce ∥ tag ∥ source ∥ destination ∥ [mint] ∥ amount ∥ [decimals])`.
#[allow(clippy::too_many_arguments)]
fn message(program: &Address, w: &Wallet, nonce: u64, tag: u8, source: &Address, dest: &Address, mint: Option<&Address>, amount: u64) -> [u8; 32] {
    let mut h = Sha256::new();
    for p in [DOMAIN, program.as_ref(), w.state.as_ref(), &nonce.to_le_bytes(), &[tag], source.as_ref(), dest.as_ref()] {
        h.update(p);
    }
    if let Some(m) = mint {
        h.update(m);
    }
    h.update(amount.to_le_bytes());
    if mint.is_some() {
        h.update([DECIMALS]);
    }
    h.finalize().into()
}

/// A transfer request: wallet, operation (0 SOL, 1 `Transfer`, 2 `TransferChecked`), pattern, destination
/// (a system account for SOL, a token account otherwise) and amount.
struct Req<'a> {
    w: &'a Wallet,
    op: usize,
    pattern: usize,
    dest: Address,
    amount: u64,
}

impl Req<'_> {
    fn tag(&self) -> u8 {
        1 + self.op as u8 + 3 * self.pattern as u8
    }

    fn source(&self) -> Address {
        if self.op == 0 {
            self.w.state
        } else {
            self.w.ata
        }
    }

    fn message(&self, env: &Env) -> [u8; 32] {
        let mint = (self.op == 2).then_some(&env.mint);
        message(&env.program, self.w, env.nonce(self.w), self.tag(), &self.source(), &self.dest, mint, self.amount)
    }

    /// The wallet instruction, preceded for pattern c by the verify instruction of `signer` for `msg`.
    fn ixs(&self, env: &Env, signer: &Wallet, msg: &[u8; 32], sig: &[u8]) -> Vec<Instruction> {
        let mut accounts = vec![AccountMeta::new(self.w.state, false)];
        match self.op {
            0 => accounts.push(AccountMeta::new(self.dest, false)),
            1 => accounts.extend([
                AccountMeta::new(self.w.ata, false),
                AccountMeta::new(self.dest, false),
                AccountMeta::new_readonly(TOKEN, false),
            ]),
            _ => accounts.extend([
                AccountMeta::new(self.w.ata, false),
                AccountMeta::new_readonly(env.mint, false),
                AccountMeta::new(self.dest, false),
                AccountMeta::new_readonly(TOKEN, false),
            ]),
        }
        match self.pattern {
            1 => accounts.push(AccountMeta::new_readonly(VERIFIER, false)),
            2 => accounts.push(AccountMeta::new_readonly(SYSVAR_INSTRUCTIONS, false)),
            _ => {}
        }
        let mut data = vec![self.tag()];
        data.extend(self.amount.to_le_bytes());
        if self.op == 2 {
            data.push(DECIMALS);
        }
        if self.pattern < 2 {
            data.extend(sig);
        }
        let ix = Instruction { program_id: env.program, accounts, data };
        if self.pattern < 2 {
            return vec![ix];
        }
        let set = VERIFIER_SET[signer.set].unwrap_or(u8::MAX);
        let data = [&[set, 0][..], &signer.pk, msg, sig].concat();
        vec![Instruction { program_id: VERIFIER, accounts: vec![], data }, ix]
    }
}

fn roles<'a>(env: &Env, ws: &'a [Wallet], extra: &[(Address, &'a str)]) -> Vec<(Address, &'a str)> {
    let mut r = vec![
        (env.payer.pubkey(), "fee payer"),
        (env.program, "wallet program"),
        (env.mint, "mint"),
        (TOKEN, "token program"),
        (ATA, "associated token program"),
        (SYSTEM, "system program"),
        (VERIFIER, "verify program"),
        (SYSVAR_INSTRUCTIONS, "instructions sysvar"),
    ];
    for w in ws {
        r.push((w.state, "wallet state"));
        r.push((w.ata, "wallet token account"));
    }
    r.extend_from_slice(extra);
    r
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let usage = "usage: token-transfer-client verifier-id | litesvm <OUT> <LABEL=WALLET_ELF,VERIFIER_ELF>... | \
        localnet <OUT> <RPC_URL> <PAYER_KEYPAIR> <WALLET_ID> <WALLET_ELF> <VERIFIER_ELF>";
    let (env, elfs) = match &args[1..] {
        [cmd] if cmd == "verifier-id" => return println!("{VERIFIER}"),
        [cmd, out, specs @ ..] if cmd == "litesvm" && !specs.is_empty() => {
            let payer = Keypair::new();
            let program = Address::new_from_array([0x77; 32]);
            let mut lanes = Vec::new();
            let mut elfs = Vec::new();
            for spec in specs {
                let (label, files) = spec.split_once('=').expect(usage);
                let (w, v) = files.split_once(',').expect(usage);
                lanes.push(lane(label, w, v, program, &payer.pubkey()));
                elfs.push(json!({"lane": label, "wallet": elf_info(w), "verifier": elf_info(v)}));
            }
            (Env::new(payer, program, lanes, None, out), elfs)
        }
        [cmd, out, url, payer, program, w, v] if cmd == "localnet" => {
            assert!(url.starts_with("http://127.0.0.1:"), "local validator only");
            let payer = read_keypair_file(payer).expect("payer keypair");
            let program: Address = program.parse().expect("wallet program id");
            let lanes = vec![lane("litesvm", w, v, program, &payer.pubkey())];
            let mut env = Env::new(payer, program, lanes, Some(url.clone()), out);
            let version = env.rpc("getVersion", json!([]))["result"].clone();
            let mirrored = [env.mirror(TOKEN), env.mirror(ATA)];
            let elfs = vec![json!({"lane": "litesvm", "wallet": elf_info(w), "verifier": elf_info(v), "validator": version,
                "rpc": url, "mirrored": mirrored})];
            (env, elfs)
        }
        _ => panic!("{usage}"),
    };
    run(env, elfs);
}

impl Env {
    fn new(payer: Keypair, program: Address, lanes: Vec<Lane>, rpc: Option<String>, out: &str) -> Env {
        let mint = Address::new_from_array(sha(&[payer.pubkey().as_ref(), b"mint", TOKEN.as_ref()]));
        let out = File::create(out).expect("output file");
        Env { payer, program, mint, lanes, rpc, blockhash: Hash::default(), count: 0, out, rows: Vec::new(), failures: 0 }
    }
}

fn keygen(env: &Env, name: &'static str, set: usize, seed: u8) -> Wallet {
    let t = Instant::now();
    let signer = FvSigner::new(SETS[set].1, [seed; 16], [seed + 0x10; 16], [seed + 0x20; 16]);
    let pk = signer.public_key();
    let state = Address::find_program_address(&[SEED, &[set as u8], &pk], &env.program).0;
    eprintln!("keygen {name} ({}) {:.1} s", SETS[set].0, t.elapsed().as_secs_f64());
    Wallet { name, set, signer, pk, state, ata: ata_of(&state, &env.mint) }
}

fn run(mut env: Env, elfs: Vec<Value>) {
    let payer = env.payer.pubkey();
    env.record(json!({"mode": if env.rpc.is_some() { "localnet" } else { "litesvm" }, "program": env.program.to_string(),
        "verifier": VERIFIER.to_string(), "elfs": elfs}));
    let ws = [keygen(&env, "W_F", 0, 1), keygen(&env, "W_F2", 0, 2), keygen(&env, "W_C", 1, 3)];

    let mut create = [&3u32.to_le_bytes()[..], payer.as_ref(), &4u64.to_le_bytes(), b"mint"].concat();
    create.extend([&10_000_000u64.to_le_bytes()[..], &82u64.to_le_bytes(), TOKEN.as_ref()].concat());
    let create = Instruction {
        program_id: SYSTEM,
        accounts: vec![AccountMeta::new(payer, true), AccountMeta::new(env.mint, false), AccountMeta::new_readonly(payer, true)],
        data: create,
    };
    let init_mint = Instruction {
        program_id: TOKEN,
        accounts: vec![AccountMeta::new(env.mint, false)],
        data: [&[20, DECIMALS][..], payer.as_ref(), &[0]].concat(),
    };
    env.setup("create mint", &[create, init_mint]);
    for w in &ws {
        let init = Instruction {
            program_id: env.program,
            accounts: vec![AccountMeta::new(payer, true), AccountMeta::new(w.state, false), AccountMeta::new_readonly(SYSTEM, false)],
            data: [&[0, w.set as u8][..], &w.pk].concat(),
        };
        env.setup(&format!("init {}", w.name), &[init]);
        let mint_to = Instruction {
            program_id: TOKEN,
            accounts: vec![AccountMeta::new(env.mint, false), AccountMeta::new(w.ata, false), AccountMeta::new_readonly(payer, true)],
            data: [&[7][..], &1_000_000_000_000u64.to_le_bytes()].concat(),
        };
        env.setup(&format!("fund {}", w.name), &[pay(&payer, &w.state, 2_000_000_000), ata_create(&payer, &w.state, &env.mint), mint_to]);
    }
    let sol_dest = Address::new_from_array(sha(&[b"sol destination"]));
    let owner = Address::new_from_array(sha(&[b"token destination owner"]));
    let token_dest = ata_of(&owner, &env.mint);
    env.setup("fund destinations", &[pay(&payer, &sol_dest, 10_000_000), ata_create(&payer, &owner, &env.mint)]);
    let dests = [sol_dest, token_dest, token_dest];
    let extra = [(sol_dest, "destination"), (token_dest, "destination token account"), (owner, "recipient owner")];

    for w in [&ws[0], &ws[2]] {
        for op in 0..3 {
            for pattern in 0..3 {
                let built_only = VERIFIER_SET[w.set].is_none() && pattern > 0;
                let before = env.balance(op, &dests[op]);
                let mut moved = 0;
                for case in 0..if built_only { 1 } else { CASES } {
                    let req = Req { w, op, pattern, dest: dests[op], amount: 1_000 + case as u64 };
                    let what = format!("{} {} {} case {case}", w.name, OPS[op], PATTERNS[pattern]);
                    let msg = req.message(&env);
                    let sig = w.signer.sign(b"", &msg, None).expect("sign");
                    let ixs = req.ixs(&env, w, &msg, &sig);
                    let r = roles(&env, &ws, &extra);
                    let s = if built_only { env.send_built(&ixs, &r) } else { env.expect(&what, &ixs, &r, &Value::Null) };
                    if !s.res.is_empty() {
                        moved += req.amount;
                    }
                    env.row("transfer", w.set, op, pattern, case, &s, sig.len());
                }
                let after = env.balance(op, &dests[op]);
                if after.checked_sub(before) != Some(moved) {
                    env.fail(format!("{} {} {}: destination went from {before} to {after}, {moved} sent", w.name, OPS[op], PATTERNS[pattern]));
                }
            }
        }
    }

    for w in [&ws[0], &ws[2]] {
        for op in 1..3 {
            for pattern in 0..3 {
                let built_only = VERIFIER_SET[w.set].is_none() && pattern > 0;
                for case in 0..if built_only { 1 } else { CASES } {
                    let owner = Address::new_from_array(sha(&[b"new recipient", &[w.set as u8, op as u8, pattern as u8, case as u8]]));
                    let dest = ata_of(&owner, &env.mint);
                    let req = Req { w, op, pattern, dest, amount: 1_000 + case as u64 };
                    let what = format!("{} {} {} with account creation, case {case}", w.name, OPS[op], PATTERNS[pattern]);
                    let msg = req.message(&env);
                    let sig = w.signer.sign(b"", &msg, None).expect("sign");
                    let mut ixs = vec![ata_create(&payer, &owner, &env.mint)];
                    ixs.extend(req.ixs(&env, w, &msg, &sig));
                    let r = roles(&env, &ws, &[(owner, "recipient owner"), (dest, "recipient token account")]);
                    let s = if built_only { env.send_built(&ixs, &r) } else { env.expect(&what, &ixs, &r, &Value::Null) };
                    if !s.res.is_empty() && env.balance(op, &dest) != req.amount {
                        env.fail(format!("{what}: recipient balance {}", env.balance(op, &dest)));
                    }
                    env.row("ata", w.set, op, pattern, case, &s, sig.len());
                }
            }
        }
    }

    let (wf, other) = (&ws[0], &ws[1]);
    for op in 0..3 {
        for pattern in 0..3 {
            let req = Req { w: wf, op, pattern, dest: dests[op], amount: 7_000 };
            let msg = req.message(&env);
            let sig = wf.signer.sign(b"", &msg, None).expect("sign");
            let index = if pattern == 2 { 1 } else { 0 };
            let refused = json!({"InstructionError": [index, {"Custom": 1}]});
            let other_dest = if op == 0 { Address::new_from_array(sha(&[b"other destination"])) } else { other.ata };
            let cases = [
                ("other_amount", Req { amount: 7_001, ..req }, &refused),
                ("other_destination", Req { dest: other_dest, ..req }, &refused),
                ("other_wallet", Req { w: other, ..req }, &refused),
                ("signed", Req { ..req }, &Value::Null),
                ("replayed", Req { ..req }, &refused),
            ];
            for (case, r, expected) in cases {
                let what = format!("{} {} {case}", OPS[op], PATTERNS[pattern]);
                let ixs = r.ixs(&env, wf, &msg, &sig);
                let rl = roles(&env, &ws, &[(other_dest, "other destination")]);
                let s = env.expect(&what, &ixs, &rl, expected);
                let res: Vec<Value> = s.res.iter().map(|x| json!({"lane": x.label, "cu": x.cu, "err": x.err, "extra": x.extra})).collect();
                env.record(json!({"negative": case, "op": OPS[op], "pattern": PATTERNS[pattern], "tx_bytes": s.bytes,
                    "expected": expected, "results": res}));
            }
        }
    }
    for w in &ws {
        env.record(json!({"wallet": w.name, "set": SETS[w.set].0, "state": w.state.to_string(), "nonce": env.nonce(w)}));
    }
    env.report();
    if env.failures > 0 {
        eprintln!("{} expectation(s) failed", env.failures);
        std::process::exit(1);
    }
}

impl Env {
    /// Builds a transaction without running it (the verify program has no compact set).
    fn send_built(&self, ixs: &[Instruction], roles: &[(Address, &str)]) -> Sent {
        self.build(ixs, roles, Hash::new_from_array([7; 32])).2
    }

    #[allow(clippy::too_many_arguments)]
    fn row(&mut self, group: &'static str, set: usize, op: usize, pattern: usize, case: usize, s: &Sent, sig_len: usize) {
        let cu: Vec<(String, u64)> = s.res.iter().map(|r| (r.label.clone(), r.cu)).collect();
        let verify: Vec<(String, u64)> = s
            .res
            .iter()
            .filter_map(|r| Some((r.label.clone(), verify_cu(&r.logs, r.label.starts_with("measure"), pattern)?)))
            .collect();
        let results: Vec<Value> = s.res.iter().map(|r| json!({"lane": r.label, "cu": r.cu, "err": r.err, "extra": r.extra})).collect();
        self.record(json!({"group": group, "set": SETS[set].0, "op": OPS[op], "pattern": PATTERNS[pattern], "case": case,
            "tx_bytes": s.bytes, "tx_bytes_priority_fee": s.bytes_fee, "fits": s.bytes <= MAX_WIRE, "sig_bytes": sig_len,
            "executed": !s.res.is_empty(), "layout": s.layout, "results": results, "verify_cu": verify}));
        self.rows.push(Row { group, set, op, pattern, bytes: s.bytes, bytes_fee: s.bytes_fee, cu, verify });
    }

    fn report(&mut self) {
        let labels: Vec<String> = match self.rpc {
            Some(_) => vec!["chain".into(), "litesvm".into()],
            None => self.lanes.iter().map(|l| l.label.clone()).collect(),
        };
        let reference = labels[0].clone();
        let mut lines = Vec::new();
        let mut summaries = Vec::new();
        for group in ["transfer", "ata"] {
            lines.push(format!(
                "\n{group}: {:<16} {:<8} {:<9} {:>5} {:>5} {:>8} {:>4}  {:>7} {:>7} {:>7} {:>7} {:>6}  {}",
                "op", "set", "pattern", "tx_B", "left", "left_fee", "fits", "cu_min", "cu_med", "cu_max", "verify", "rest",
                labels.iter().skip(1).map(|l| format!("{l:>9}")).collect::<Vec<_>>().join(" ")
            ));
            for op in 0..3 {
                for set in 0..SETS.len() {
                    for pattern in 0..3 {
                        let rows: Vec<&Row> = self
                            .rows
                            .iter()
                            .filter(|r| r.group == group && r.op == op && r.set == set && r.pattern == pattern)
                            .collect();
                        let Some(first) = rows.first() else { continue };
                        let pick = |label: &str, verify: bool| -> Vec<u64> {
                            rows.iter()
                                .filter_map(|r| (if verify { &r.verify } else { &r.cu }).iter().find(|x| x.0 == label).map(|x| x.1))
                                .collect()
                        };
                        let cu = pick(&reference, false);
                        let verify_label = if pattern == 0 { "measure" } else { reference.as_str() };
                        let verify = pick(verify_label, true);
                        let fits = first.bytes <= MAX_WIRE;
                        let left = MAX_WIRE as i64 - first.bytes as i64;
                        let left_fee = MAX_WIRE as i64 - first.bytes_fee as i64;
                        let (min, med, max) = if cu.is_empty() { (0, 0, 0) } else { (*cu.iter().min().unwrap(), median(&cu), *cu.iter().max().unwrap()) };
                        let vmed = if verify.is_empty() { 0 } else { median(&verify) };
                        let others: Vec<u64> = labels.iter().skip(1).map(|l| { let v = pick(l, false); if v.is_empty() { 0 } else { median(&v) } }).collect();
                        summaries.push(json!({"summary": group, "op": OPS[op], "set": SETS[set].0, "pattern": PATTERNS[pattern],
                            "tx_bytes": first.bytes, "left": left, "left_priority_fee": left_fee, "fits": fits, "cases": cu.len(),
                            "cu_min": min, "cu_median": med, "cu_max": max, "verify_median": vmed,
                            "rest_median": if vmed > 0 { med - vmed } else { 0 },
                            "medians": labels.iter().skip(1).zip(&others).map(|(l, c)| json!({"lane": l, "cu_median": c})).collect::<Vec<_>>()}));
                        lines.push(format!(
                            "{:>8} {:<16} {:<8} {:<9} {:>5} {:>5} {:>8} {:>4}  {:>7} {:>7} {:>7} {:>7} {:>6}  {}",
                            "", OPS[op], SETS[set].0, PATTERNS[pattern], first.bytes, left, left_fee, if fits { "yes" } else { "no" },
                            min, med, max, vmed, if vmed > 0 { med - vmed } else { 0 },
                            others.iter().map(|c| format!("{c:>9}")).collect::<Vec<_>>().join(" ")
                        ));
                    }
                }
            }
        }
        for s in summaries {
            self.record(s);
        }
        println!("{}", lines.join("\n"));
    }
}
