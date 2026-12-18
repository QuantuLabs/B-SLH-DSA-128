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
//! - `token-transfer-client devnet <OUT> <RPC_URL> <PAYER_KEYPAIR> <WALLET_ID> <WALLET_ELF> <VERIFIER_ELF>`: about 75
//!   spaced transactions of the linked pattern on devnet (genesis checked) or a local rehearsal, with compute unit and
//!   loaded-data limits taken from a LiteSVM simulation, each mirrored in LiteSVM.
//! - `token-transfer-client load <OUT> <RPC_URL> <PAYER_KEYPAIR> <WALLET_ID> <WALLET_ELF> <VERIFIER_ELF> <WALLETS>
//!   <PER_WALLET> <OP> <GAP_US>`: on a local validator, pre-signs PER_WALLET transfers (OP 0 SOL, 1 `Transfer`, 2
//!   `TransferChecked`) for each of WALLETS wallets with their own fee payers, sends them one nonce level at a time,
//!   GAP_US microseconds apart, as fast as the RPC accepts, then reads every block of the run.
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
    collections::HashMap,
    fs::File,
    io::{BufRead, BufReader, Read, Write},
    net::TcpStream,
    process::Command,
    sync::Barrier,
    thread::{self, sleep},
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
const DEVNET: &str = "https://api.devnet.solana.com";
const DEVNET_GENESIS: &str = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";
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
    cu_limit: u32,
    data_limit: u32,
    /// Take the limits of each transaction from a LiteSVM simulation, and pause after landing it.
    tight: bool,
    pause: Duration,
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
        let mut config = v1::TransactionConfig::empty()
            .with_compute_unit_limit(self.cu_limit)
            .with_loaded_accounts_data_size_limit(self.data_limit);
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
        if self.tight {
            self.tighten(ixs, blockhash);
        }
        let (tx, wire, mut sent) = self.build(ixs, roles, blockhash);
        let mut res = Vec::new();
        if wire.len() <= MAX_WIRE || self.rpc.is_none() {
            if self.rpc.is_some() {
                res.push(self.land(&B64.encode(&wire)));
                sleep(self.pause);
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

    /// The loader and ELF of a program on the validator.
    fn fetch_elf(&self, program: Address) -> (Address, Vec<u8>) {
        let r = self.rpc("getAccountInfo", json!([program.to_string(), {"encoding": "base64"}]));
        let v = &r["result"]["value"];
        let owner: Address = v["owner"].as_str().expect("program owner").parse().expect("owner");
        let data = B64.decode(v["data"][0].as_str().expect("program data")).expect("base64");
        if owner != LOADER_V3 {
            return (owner, data);
        }
        let pd = Address::new_from_array(data[4..36].try_into().unwrap());
        let r = self.rpc("getAccountInfo", json!([pd.to_string(), {"encoding": "base64"}]));
        (owner, B64.decode(r["result"]["value"]["data"][0].as_str().expect("program data")).expect("base64")[45..].to_vec())
    }

    /// Loads the validator's copy of a program into the LiteSVM mirror.
    fn mirror(&mut self, program: Address) -> Value {
        let (owner, elf) = self.fetch_elf(program);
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
        self.record(json!({"setup": what, "tx_bytes": s.bytes, "cu_limit": self.cu_limit, "loaded_limit": self.data_limit,
            "results": cu}));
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
        localnet|devnet <OUT> <RPC_URL> <PAYER_KEYPAIR> <WALLET_ID> <WALLET_ELF> <VERIFIER_ELF> | \
        load <OUT> <RPC_URL> <PAYER_KEYPAIR> <WALLET_ID> <WALLET_ELF> <VERIFIER_ELF> <WALLETS> <PER_WALLET> <OP> <GAP_US>";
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
        [cmd, out, url, payer, program, w, v] if cmd == "devnet" => {
            assert!(url == DEVNET || url.starts_with("http://127.0.0.1:"), "devnet, or a local rehearsal");
            let (env, elfs) = connect(out, url, payer, program, w, v);
            let genesis = env.rpc("getGenesisHash", json!([]))["result"].as_str().unwrap_or_default().to_string();
            assert!(url != DEVNET || genesis == DEVNET_GENESIS, "not devnet: genesis {genesis}");
            let (_, deployed) = env.fetch_elf(env.program);
            assert!(deployed == std::fs::read(w).expect("wallet ELF"), "the deployed wallet differs from {w}");
            devnet(env, elfs, genesis);
        }
        [cmd, out, url, payer, program, w, v, k, m, op, gap] if cmd == "load" => {
            assert!(url.starts_with("http://127.0.0.1:"), "local validator only");
            let env = connect(out, url, payer, program, w, v);
            let gap = Duration::from_micros(gap.parse().expect("gap"));
            load(env, k.parse().expect("wallets"), m.parse().expect("per wallet"), op.parse().expect("op"), gap);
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
        Env {
            payer,
            program,
            mint,
            lanes,
            rpc,
            blockhash: Hash::default(),
            count: 0,
            out,
            rows: Vec::new(),
            failures: 0,
            cu_limit: 1_400_000,
            data_limit: 64 << 20,
            tight: false,
            pause: Duration::ZERO,
        }
    }
}

/// Creates `env.mint` at the seeded address of the fee payer, with the fee payer as its mint authority.
fn create_mint(env: &Env) -> [Instruction; 2] {
    let payer = env.payer.pubkey();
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
    [create, init_mint]
}

fn mint_to(env: &Env, to: &Address, amount: u64) -> Instruction {
    Instruction {
        program_id: TOKEN,
        accounts: vec![AccountMeta::new(env.mint, false), AccountMeta::new(*to, false), AccountMeta::new_readonly(env.payer.pubkey(), true)],
        data: [&[7][..], &amount.to_le_bytes()].concat(),
    }
}

fn init_ix(env: &Env, w: &Wallet) -> Instruction {
    let payer = env.payer.pubkey();
    Instruction {
        program_id: env.program,
        accounts: vec![AccountMeta::new(payer, true), AccountMeta::new(w.state, false), AccountMeta::new_readonly(SYSTEM, false)],
        data: [&[0, w.set as u8][..], &w.pk].concat(),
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
    let ws = [keygen(&env, "W_B", 0, 1), keygen(&env, "W_B2", 0, 2), keygen(&env, "W_C", 1, 3)];

    env.setup("create mint", &create_mint(&env));
    for w in &ws {
        env.setup(&format!("init {}", w.name), &[init_ix(&env, w)]);
        let mint_to = mint_to(&env, &w.ata, 1_000_000_000_000);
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
            "cu_limit": self.cu_limit, "loaded_limit": self.data_limit,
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
        for group in ["transfer", "ata", "ata_2tx"] {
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

/// An environment on a validator, with a LiteSVM mirror holding the validator's Token and ATA programs.
fn connect(out: &str, url: &str, payer: &str, program: &str, w: &str, v: &str) -> (Env, Vec<Value>) {
    let payer = read_keypair_file(payer).expect("payer keypair");
    let program: Address = program.parse().expect("wallet program id");
    let lanes = vec![lane("litesvm", w, v, program, &payer.pubkey())];
    let mut env = Env::new(payer, program, lanes, Some(url.to_string()), out);
    let version = env.rpc("getVersion", json!([]))["result"].clone();
    let mirrored = [env.mirror(TOKEN), env.mirror(ATA)];
    let elfs = vec![json!({"lane": "litesvm", "wallet": elf_info(w), "verifier": elf_info(v), "validator": version,
        "rpc": url, "mirrored": mirrored})];
    (env, elfs)
}

/// Builds and signs a version-1 transaction for `payer`.
fn v1(payer: &Keypair, ixs: &[Instruction], blockhash: Hash, config: v1::TransactionConfig) -> (VersionedTransaction, Vec<u8>) {
    let msg = v1::Message::try_compile_with_config(&payer.pubkey(), ixs, blockhash, config).expect("compile");
    let tx = VersionedTransaction::try_new(VersionedMessage::V1(msg), &[payer]).expect("sign tx");
    let wire = wincode::serialize(&tx).expect("serialize");
    (tx, wire)
}

/// Compute units, rounded up to the next thousand plus one thousand, and loaded bytes, rounded up to the next
/// 32 KiB page, of `tx` simulated in LiteSVM.
fn limits(svm: &LiteSVM, tx: VersionedTransaction) -> (u32, u32) {
    let m = match svm.simulate_transaction(tx) {
        Ok(i) => i.meta,
        Err(f) => f.meta,
    };
    ((m.compute_units_consumed as u32).div_ceil(1000) * 1000 + 1000, m.loaded_accounts_data_size.div_ceil(32 << 10) * (32 << 10))
}

impl Env {
    /// Sets the limits of the next transaction from a LiteSVM simulation of it.
    fn tighten(&mut self, ixs: &[Instruction], blockhash: Hash) {
        (self.cu_limit, self.data_limit) = (1_400_000, 64 << 20);
        let (tx, _, _) = self.compile(ixs, blockhash, None);
        (self.cu_limit, self.data_limit) = limits(&self.lanes[0].svm, tx);
    }
}

fn token_ix(tag: u8, from: &Address, mint: Option<&Address>, to: &Address, owner: &Address, amount: u64) -> Instruction {
    let mut accounts = vec![AccountMeta::new(*from, false)];
    accounts.extend(mint.map(|m| AccountMeta::new_readonly(*m, false)));
    accounts.extend([AccountMeta::new(*to, false), AccountMeta::new_readonly(*owner, true)]);
    let mut data = [&[tag][..], &amount.to_le_bytes()].concat();
    data.extend(mint.map(|_| DECIMALS));
    Instruction { program_id: TOKEN, accounts, data }
}

/// The devnet measurement: 30 transfers, 10 transfers to a token account created just before, 2 attempts to create
/// the account in the same transaction, 12 negative or replay checks and 6 Ed25519 baselines, one at a time.
fn devnet(mut env: Env, elfs: Vec<Value>, genesis: String) -> ! {
    let payer = env.payer.pubkey();
    (env.tight, env.pause) = (true, Duration::from_millis(1500));
    env.record(json!({"mode": "devnet", "program": env.program.to_string(), "payer": payer.to_string(), "genesis": genesis,
        "elfs": elfs}));
    let w = keygen(&env, "W_B", 0, 1);
    let ws = std::slice::from_ref(&w);
    env.setup("create mint", &create_mint(&env));
    let payer_ata = ata_of(&payer, &env.mint);
    let sol_dest = Address::new_from_array(sha(&[b"devnet sol destination", env.program.as_ref()]));
    let owner = Address::new_from_array(sha(&[b"devnet token destination owner", env.program.as_ref()]));
    let token_dest = ata_of(&owner, &env.mint);
    env.setup("init wallet", &[init_ix(&env, &w), pay(&payer, &w.state, 20_000_000), ata_create(&payer, &w.state, &env.mint),
        mint_to(&env, &w.ata, 1_000_000_000)]);
    env.setup("fund destinations", &[pay(&payer, &sol_dest, 1_000_000), ata_create(&payer, &owner, &env.mint),
        ata_create(&payer, &payer, &env.mint), mint_to(&env, &payer_ata, 1_000_000_000)]);
    let dests = [sol_dest, token_dest, token_dest];
    let extra = [(sol_dest, "destination"), (token_dest, "destination token account"), (owner, "recipient owner")];

    for op in 0..3 {
        let before = env.balance(op, &dests[op]);
        let mut moved = 0;
        for case in 0..10 {
            let req = Req { w: &w, op, pattern: 0, dest: dests[op], amount: 1_000 + case as u64 };
            let msg = req.message(&env);
            let sig = w.signer.sign(b"", &msg, None).expect("sign");
            let s = env.expect(&format!("{} case {case}", OPS[op]), &req.ixs(&env, &w, &msg, &sig), &roles(&env, ws, &extra), &Value::Null);
            moved += req.amount;
            env.row("transfer", 0, op, 0, case, &s, sig.len());
        }
        let after = env.balance(op, &dests[op]);
        if after.checked_sub(before) != Some(moved) {
            env.fail(format!("{}: destination went from {before} to {after}, {moved} sent", OPS[op]));
        }
    }

    for case in 0..10 {
        let op = 1 + case % 2;
        let owner = Address::new_from_array(sha(&[b"devnet new recipient", env.program.as_ref(), &[case as u8]]));
        let dest = ata_of(&owner, &env.mint);
        env.setup(&format!("create recipient account {case}"), &[ata_create(&payer, &owner, &env.mint)]);
        let req = Req { w: &w, op, pattern: 0, dest, amount: 2_000 + case as u64 };
        let msg = req.message(&env);
        let sig = w.signer.sign(b"", &msg, None).expect("sign");
        let r = roles(&env, ws, &[(owner, "recipient owner"), (dest, "recipient token account")]);
        let s = env.expect(&format!("{} to a new account, case {case}", OPS[op]), &req.ixs(&env, &w, &msg, &sig), &r, &Value::Null);
        if env.balance(op, &dest) != req.amount {
            env.fail(format!("{} to a new account, case {case}: recipient balance {}", OPS[op], env.balance(op, &dest)));
        }
        env.row("ata_2tx", 0, op, 0, case, &s, sig.len());
    }

    for op in 1..3 {
        let owner = Address::new_from_array(sha(&[b"devnet oversized", env.program.as_ref(), &[op as u8]]));
        let req = Req { w: &w, op, pattern: 0, dest: ata_of(&owner, &env.mint), amount: 3_000 };
        let msg = req.message(&env);
        let sig = w.signer.sign(b"", &msg, None).expect("sign");
        let mut ixs = vec![ata_create(&payer, &owner, &env.mint)];
        ixs.extend(req.ixs(&env, &w, &msg, &sig));
        let blockhash = env.fresh_blockhash();
        env.tighten(&ixs, blockhash);
        let (_, _, wire) = env.compile(&ixs, blockhash, None);
        let r = env.rpc("sendTransaction", json!([B64.encode(&wire), {"encoding": "base64", "skipPreflight": true}]));
        eprintln!("{} with account creation in the same transaction, {} bytes: {}", OPS[op], wire.len(), r);
        env.record(json!({"oversized": OPS[op], "tx_bytes": wire.len(), "rpc": r}));
        sleep(env.pause);
    }

    for op in 0..3 {
        let req = Req { w: &w, op, pattern: 0, dest: dests[op], amount: 7_000 };
        let msg = req.message(&env);
        let sig = w.signer.sign(b"", &msg, None).expect("sign");
        let refused = json!({"InstructionError": [0, {"Custom": 1}]});
        let other = Address::new_from_array(sha(&[b"devnet other destination", env.program.as_ref(), &[op as u8]]));
        let cases = [
            ("other_amount", Req { amount: 7_001, ..req }, &refused),
            ("other_destination", Req { dest: other, ..req }, &refused),
            ("signed", Req { ..req }, &Value::Null),
            ("replayed", Req { ..req }, &refused),
        ];
        for (case, r, expected) in cases {
            let ixs = r.ixs(&env, &w, &msg, &sig);
            let s = env.expect(&format!("{} {case}", OPS[op]), &ixs, &roles(&env, ws, &[(other, "other destination")]), expected);
            let res: Vec<Value> = s.res.iter().map(|x| json!({"lane": x.label, "cu": x.cu, "err": x.err, "extra": x.extra})).collect();
            env.record(json!({"negative": case, "op": OPS[op], "pattern": PATTERNS[0], "tx_bytes": s.bytes, "expected": expected,
                "cu_limit": env.cu_limit, "loaded_limit": env.data_limit, "results": res}));
        }
    }

    for k in 0..2u64 {
        env.setup(&format!("ed25519 sol {k}"), &[pay(&payer, &sol_dest, 1_000 + k)]);
        env.setup(&format!("ed25519 transfer {k}"), &[token_ix(3, &payer_ata, None, &token_dest, &payer, 1_000 + k)]);
        let ix = token_ix(12, &payer_ata, Some(&env.mint), &token_dest, &payer, 1_000 + k);
        env.setup(&format!("ed25519 transfer_checked {k}"), &[ix]);
    }
    env.record(json!({"wallet": w.name, "set": SETS[w.set].0, "state": w.state.to_string(), "nonce": env.nonce(&w)}));
    env.report();
    if env.failures > 0 {
        eprintln!("{} expectation(s) failed", env.failures);
        std::process::exit(1);
    }
    std::process::exit(0);
}

/// A keep-alive HTTP/1.1 JSON-RPC connection to a local validator.
struct Conn {
    stream: BufReader<TcpStream>,
    host: String,
}

impl Conn {
    fn new(url: &str) -> Conn {
        let host = url.strip_prefix("http://").expect("http URL").trim_end_matches('/').to_string();
        let stream = TcpStream::connect(&host).expect("connect");
        stream.set_nodelay(true).expect("nodelay");
        Conn { stream: BufReader::new(stream), host }
    }

    fn call(&mut self, body: &str) -> Value {
        let head = format!("POST / HTTP/1.1\r\nHost: {}\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n", self.host, body.len());
        let s = self.stream.get_mut();
        s.write_all(head.as_bytes()).and_then(|_| s.write_all(body.as_bytes())).expect("send");
        let (mut len, mut chunked, mut line) = (0, false, String::new());
        loop {
            line.clear();
            self.stream.read_line(&mut line).expect("read");
            let l = line.to_ascii_lowercase();
            if l == "\r\n" {
                break;
            }
            if let Some(v) = l.strip_prefix("content-length:") {
                len = v.trim().parse().expect("length");
            }
            chunked |= l.starts_with("transfer-encoding:") && l.contains("chunked");
        }
        let mut body = Vec::new();
        if chunked {
            loop {
                line.clear();
                self.stream.read_line(&mut line).expect("read");
                let n = usize::from_str_radix(line.trim(), 16).expect("chunk");
                let mut chunk = vec![0; n + 2];
                self.stream.read_exact(&mut chunk).expect("read");
                if n == 0 {
                    break;
                }
                body.extend(&chunk[..n]);
            }
        } else {
            body.resize(len, 0);
            self.stream.read_exact(&mut body).expect("read");
        }
        serde_json::from_slice(&body).expect("JSON")
    }
}

fn load_avg() -> f64 {
    extern "C" {
        fn getloadavg(loadavg: *mut f64, nelem: i32) -> i32;
    }
    let mut l = [0.0f64; 3];
    // SAFETY: `l` holds the three values requested.
    unsafe { getloadavg(l.as_mut_ptr(), 3) };
    l[0]
}

/// The sustained-rate run on a local validator: `k` wallets with their own fee payers, `m` pre-signed transfers each,
/// sent one nonce level at a time, `gap` apart, with a priority fee that falls with the nonce, so that each wallet's
/// transfers reach the scheduler in order.
fn load(env: (Env, Vec<Value>), k: usize, m: usize, op: usize, gap: Duration) -> ! {
    let (mut env, elfs) = env;
    let url = env.rpc.clone().expect("rpc");
    let payer = env.payer.pubkey();
    env.record(json!({"mode": "load", "program": env.program.to_string(), "wallets": k, "per_wallet": m, "op": OPS[op],
        "elfs": elfs, "load_avg": load_avg()}));
    env.setup("create mint", &create_mint(&env));
    let ws: Vec<Wallet> = (0..k).map(|i| keygen(&env, Box::leak(format!("L{i}").into_boxed_str()), 0, 0x40 + i as u8)).collect();
    let fee_payers: Vec<Keypair> = (0..k).map(|_| Keypair::new()).collect();
    let owners: Vec<Address> = (0..k).map(|i| Address::new_from_array(sha(&[b"load owner", &[i as u8]]))).collect();
    let dests: Vec<Address> = (0..k).map(|i| if op == 0 { owners[i] } else { ata_of(&owners[i], &env.mint) }).collect();
    for (j, chunk) in fee_payers.chunks(32).enumerate() {
        let ixs: Vec<Instruction> = chunk.iter().map(|f| pay(&payer, &f.pubkey(), 100_000_000_000)).collect();
        env.setup(&format!("fund fee payers {j}"), &ixs);
    }
    for (i, w) in ws.iter().enumerate() {
        let mut ixs = vec![init_ix(&env, w), pay(&payer, &w.state, 10_000_000 + 10_000 * m as u64)];
        if op == 0 {
            ixs.push(pay(&payer, &dests[i], 1_000_000));
        } else {
            ixs.extend([ata_create(&payer, &w.state, &env.mint), mint_to(&env, &w.ata, 10_000 * m as u64), ata_create(&payer, &owners[i], &env.mint)]);
        }
        env.setup(&format!("init {}", w.name), &ixs);
    }
    if env.failures > 0 {
        eprintln!("{} setup transaction(s) failed", env.failures);
        std::process::exit(1);
    }

    let t = Instant::now();
    let tag = 1 + op as u8;
    let mint = (op == 2).then_some(env.mint);
    let mut signed = Vec::with_capacity(k * m);
    for r in 0..m {
        for (i, w) in ws.iter().enumerate() {
            let source = if op == 0 { w.state } else { w.ata };
            let msg = message(&env.program, w, r as u64, tag, &source, &dests[i], mint.as_ref(), 1_000 + r as u64);
            signed.push((i, r, w.signer.sign(b"", &msg, None).expect("sign")));
        }
    }
    let sign_s = t.elapsed().as_secs_f64();
    eprintln!("signed {} transfers in {sign_s:.1} s", signed.len());

    let ixs_of = |env: &Env, (i, r, sig): &(usize, usize, Vec<u8>)| {
        Req { w: &ws[*i], op, pattern: 0, dest: dests[*i], amount: 1_000 + *r as u64 }.ixs(env, &ws[*i], &[0; 32], sig)
    };
    let config = |cu: u32, data: u32, r: usize| {
        v1::TransactionConfig::empty().with_compute_unit_limit(cu).with_loaded_accounts_data_size_limit(data).with_priority_fee(10 * (m - r) as u64)
    };
    let probe = v1(&fee_payers[0], &ixs_of(&env, &signed[0]), env.fresh_blockhash(), config(1_400_000, 64 << 20, 0)).0;
    let (cu, data) = limits(&env.lanes[0].svm, probe);
    let blockhash = env.fresh_blockhash();
    let txs: Vec<(String, String, usize)> = signed
        .iter()
        .map(|x| {
            let (tx, wire) = v1(&fee_payers[x.0], &ixs_of(&env, x), blockhash, config(cu, data, x.1));
            (B64.encode(&wire), tx.signatures[0].to_string(), wire.len())
        })
        .collect();
    let slot = |env: &Env| u(&env.rpc("getSlot", json!([{"commitment": "processed"}]))["result"]);
    let load0 = load_avg();
    let (slot0, t0) = (slot(&env), Instant::now());
    const THREADS: usize = 8;
    let barrier = Barrier::new(THREADS);
    let sent: Vec<(usize, Value)> = thread::scope(|s| {
        let hs: Vec<_> = (0..THREADS)
            .map(|t| {
                let (txs, barrier, url) = (&txs, &barrier, &url);
                s.spawn(move || {
                    let mut c = Conn::new(url);
                    let mut out = Vec::new();
                    for level in (0..txs.len()).step_by(k) {
                        for j in (level + t..level + k).step_by(THREADS) {
                            let body = json!({"jsonrpc": "2.0", "id": j, "method": "sendTransaction",
                                "params": [txs[j].0, {"encoding": "base64", "skipPreflight": true}]});
                            out.push((j, c.call(&body.to_string())));
                        }
                        barrier.wait();
                        sleep(gap);
                    }
                    out
                })
            })
            .collect();
        hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    let send_s = t0.elapsed().as_secs_f64();
    let refused: Vec<&Value> = sent.iter().filter(|x| x.1["result"].is_null()).map(|x| &x.1["error"]).collect();
    eprintln!("sent {} in {send_s:.2} s, {} refused by the RPC", sent.len(), refused.len());

    let mut seen: HashMap<String, (f64, Value)> = HashMap::new();
    while seen.len() < txs.len() && t0.elapsed().as_secs_f64() < send_s + 90.0 {
        for chunk in txs.chunks(256) {
            let sigs: Vec<&str> = chunk.iter().map(|x| x.1.as_str()).filter(|x| !seen.contains_key(*x)).collect();
            if sigs.is_empty() {
                continue;
            }
            let r = env.rpc("getSignatureStatuses", json!([sigs]));
            for (sig, st) in sigs.iter().zip(r["result"]["value"].as_array().expect("statuses")) {
                if !st.is_null() {
                    seen.insert(sig.to_string(), (t0.elapsed().as_secs_f64(), st["err"].clone()));
                }
            }
        }
        sleep(Duration::from_millis(200));
    }
    let (slot1, wall) = (slot(&env), t0.elapsed().as_secs_f64());
    let load1 = load_avg();
    let ours: HashMap<&str, usize> = txs.iter().enumerate().map(|(j, x)| (x.0.as_str(), j)).collect();
    let blocks = env.rpc("getBlocks", json!([slot0, slot1]))["result"].as_array().expect("blocks").clone();
    let (mut first, mut last, mut ok, mut failed, mut errors) = (u64::MAX, 0, 0, 0, HashMap::<String, usize>::new());
    let (mut fails, mut first_logs) = (Vec::new(), Vec::new());
    let mut per_block = Vec::new();
    for b in blocks.iter().map(u) {
        let r = env.rpc("getBlock", json!([b, {"encoding": "base64", "transactionDetails": "full", "rewards": false,
            "maxSupportedTransactionVersion": 1, "commitment": "confirmed"}]));
        let txs_b = r["result"]["transactions"].as_array().cloned().unwrap_or_default();
        let (mut n, mut n_ok, mut cu_sum, mut cost_sum, mut bytes) = (0, 0, 0, 0, 0);
        for t in &txs_b {
            let b64 = t["transaction"][0].as_str().unwrap_or_default();
            cu_sum += u(&t["meta"]["computeUnitsConsumed"]);
            cost_sum += u(&t["meta"]["costUnits"]);
            bytes += B64.decode(b64).map_or(0, |w| w.len());
            if let Some(&j) = ours.get(b64) {
                n += 1;
                let err = &t["meta"]["err"];
                if err.is_null() {
                    n_ok += 1;
                } else {
                    if !errors.contains_key(&err.to_string()) {
                        first_logs.push(json!({"err": err, "logs": t["meta"]["logMessages"]}));
                    }
                    *errors.entry(err.to_string()).or_default() += 1;
                    if fails.len() < 200 {
                        fails.push(json!({"wallet": j % k, "nonce": j / k, "block": b, "err": err}));
                    }
                }
            }
        }
        if n > 0 {
            (first, last) = (first.min(b), last.max(b));
        }
        (ok, failed) = (ok + n_ok, failed + n - n_ok);
        let row = json!({"block": b, "txs": txs_b.len(), "ours": n, "ours_ok": n_ok, "cu": cu_sum, "cost_units": cost_sum,
            "bytes": bytes, "block_time": r["result"]["blockTime"]});
        env.record(row.clone());
        per_block.push(row);
    }
    let slot_ms = 1000.0 * wall / (slot1 - slot0).max(1) as f64;
    let span = if last >= first { last - first + 1 } else { 0 };
    let busy: Vec<&Value> = per_block.iter().filter(|b| u(&b["ours"]) > 0).collect();
    let max = |key: &str| busy.iter().map(|b| u(&b[key])).max().unwrap_or(0);
    let tps = ok as f64 / (span as f64 * slot_ms / 1000.0).max(1e-9);
    let summary = json!({"summary": "load", "op": OPS[op], "wallets": k, "per_wallet": m, "transactions": txs.len(),
        "tx_bytes": txs[0].2, "cu_limit": cu, "loaded_limit": data, "sign_s": sign_s, "send_s": send_s, "gap_us": gap.as_micros(),
        "send_rate": txs.len() as f64 / send_s, "rpc_refused": refused.len(),
        "landed_ok": ok, "landed_failed": failed, "errors": errors, "not_seen": txs.len() - seen.len(), "slots": [slot0, slot1],
        "wall_s": wall, "slot_ms": slot_ms, "blocks_with_ours": busy.len(), "span_slots": span, "tps_ok": tps,
        "max_ours_per_block": max("ours_ok"), "max_cu_per_block": max("cu"), "max_cost_units_per_block": max("cost_units"),
        "max_bytes_per_block": max("bytes"), "load_avg": [load0, load1]});
    println!("{summary}");
    env.record(summary);
    env.record(json!({"fails": fails, "first_logs": first_logs}));
    std::process::exit(0);
}
