//! Measures the example wallet of `../program`: bytes and compute units of SOL, SPL Token and Token-2022 transfers
//! authorised by a B-SLH-DSA-128 signature in one version-1 transaction, and the requests the wallet must refuse.
//!
//! Usage:
//! - `token-transfer-client litesvm <OUT> <HOOK_ELF> <LABEL=WALLET_ELF>...`: runs the executable cases in one LiteSVM per
//!   lane, the first lane being the reference, with the transfer hook of `../hook`. The lane labelled
//!   `measure` runs a wallet built with `--features measure`, which logs the compute units around the verifier.
//! - `token-transfer-client localnet <OUT> <RPC_URL> <PAYER_KEYPAIR> <WALLET_ID> <WALLET_ELF> <HOOK_ID>`: lands the cases
//!   that fit on a local validator (127.0.0.1 only) and runs them in a LiteSVM mirror.
//! - `token-transfer-client devnet <OUT> <RPC_URL> <PAYER_KEYPAIR> <WALLET_ID> <WALLET_ELF>`: about 100 spaced
//!   transactions on devnet (genesis checked) or a local rehearsal, each mirrored in LiteSVM.
//! - `token-transfer-client load <OUT> <RPC_URL> <PAYER_KEYPAIR> <WALLET_ID> <WALLET_ELF> <WALLETS> <PER_WALLET> <OP>
//!   <GAP_US>`: on a local validator, pre-signs PER_WALLET transfers (OP 0 SOL, 1 `Transfer`, 2 `TransferChecked`)
//!   for each of WALLETS wallets with their own fee payers, sends them one nonce level at a time, GAP_US
//!   microseconds apart, as fast as the RPC accepts, then reads every block of the run.
//!
//! Localnet and devnet set both limits from each transaction's LiteSVM simulation. Load setup uses
//! 1,400,000 compute units and 64 MiB of loaded data. All load transfers share the first transfer's limits.
#![allow(clippy::needless_range_loop)]

use base64::{engine::general_purpose::STANDARD as B64, Engine};
use litesvm::LiteSVM;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use b_slh_dsa_128_sign::Signer as BSlhSigner;
use solana_address::Address;
use solana_hash::Hash;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::{read_keypair_file, Keypair};
use solana_message::{v1, VersionedMessage};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;
use std::{
    cell::Cell,
    collections::{HashMap, HashSet},
    fs::File,
    io::{BufRead, BufReader, Read, Write},
    net::TcpStream,
    process::Command,
    thread::{self, sleep},
    time::{Duration, Instant},
};
use token_transfer_sample::{CONTEXT, DOMAIN, INVALID_SIGNATURE, MEMO, SEED, SETS, TOKEN, TOKEN_2022};

const MAX_WIRE: usize = 4096;
const CASES: usize = 8;
const DECIMALS: u8 = 6;
const ATA: Address = Address::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
const SYSTEM: Address = Address::from_str_const("11111111111111111111111111111111");
const LOADER_V3: Address = Address::from_str_const("BPFLoaderUpgradeab1e11111111111111111111111");
/// Operations: SOL; SPL Token; Token-2022 on a mint without extensions, on a mint with a transfer fee
/// (`TransferCheckedWithFee`), on a mint with a transfer hook, and to an account that requires incoming memos; then
/// three that Token-2022 refuses: `Transfer` on the fee mint and on the hook mint, and no memo to that account.
const OPS: [&str; 11] = [
    "sol",
    "transfer",
    "transfer_checked",
    "t22_transfer",
    "t22_transfer_checked",
    "t22_fee",
    "t22_hook",
    "t22_memo",
    "t22_transfer_fee_mint",
    "t22_transfer_hook_mint",
    "t22_no_memo",
];
/// Operations that succeed: the first eight.
const TRANSFERS: usize = 8;
/// Wallet tag of each operation.
const TAGS: [u8; 11] = [1, 2, 3, 2, 3, 4, 3, 3, 2, 2, 3];
/// Transfer fee of the fee mint: 0.5 %, at most one token.
const FEE_BPS: u64 = 50;
const MAX_FEE: u64 = 1_000_000;
/// The memo of `t22_memo`: 6 bytes, so that the transaction still fits with a priority fee.
const MEMO_TEXT: &[u8] = b"inv 42";
const DEVNET: &str = "https://api.devnet.solana.com";
const DEVNET_GENESIS: &str = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";

struct Wallet {
    name: &'static str,
    signer: BSlhSigner,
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

/// One summarised transaction: group, op, sizes, compute units by lane (`chain` for the validator), those of the
/// token program, and the validator's cost units.
struct Row {
    group: &'static str,
    op: usize,
    bytes: usize,
    bytes_fee: usize,
    cu: Vec<(String, u64)>,
    verify: Vec<(String, u64)>,
    token: Vec<(String, u64)>,
    cost: Option<u64>,
}

struct Env {
    payer: Keypair,
    program: Address,
    /// SPL Token mint; Token-2022 mints without extension, with a transfer fee, with a transfer hook.
    mint: Address,
    mint22: Address,
    mint_fee: Address,
    mint_hook: Address,
    hook: Address,
    lanes: Vec<Lane>,
    rpc: Option<String>,
    /// The highest slot of a landed transaction: account reads wait for the node to reach it.
    slot: Cell<u64>,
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

fn ata_of(owner: &Address, mint: &Address, token: &Address) -> Address {
    Address::find_program_address(&[owner.as_ref(), token.as_ref(), mint.as_ref()], &ATA).0
}

fn ata_create(payer: &Address, owner: &Address, mint: &Address, token: &Address) -> Instruction {
    let accounts = vec![
        AccountMeta::new(*payer, true),
        AccountMeta::new(ata_of(owner, mint, token), false),
        AccountMeta::new_readonly(*owner, false),
        AccountMeta::new_readonly(*mint, false),
        AccountMeta::new_readonly(SYSTEM, false),
        AccountMeta::new_readonly(*token, false),
    ];
    Instruction { program_id: ATA, accounts, data: vec![1] }
}

/// The address `CreateAccountWithSeed` derives from `base`, `seed` and `owner`.
fn seeded(base: &Address, seed: &str, owner: &Address) -> Address {
    Address::new_from_array(sha(&[base.as_ref(), seed.as_bytes(), owner.as_ref()]))
}

fn token_of(op: usize) -> Address {
    if op < 3 {
        TOKEN
    } else {
        TOKEN_2022
    }
}

fn memo_of(op: usize) -> &'static [u8] {
    if op == 7 {
        MEMO_TEXT
    } else {
        b""
    }
}

/// The fee the fee mint withholds from `amount`.
fn fee_of(op: usize, amount: u64) -> u64 {
    if TAGS[op] == 4 {
        (amount * FEE_BPS).div_ceil(10_000).min(MAX_FEE)
    } else {
        0
    }
}

/// Compute units of every invocation of `program` in `logs`.
fn consumed(logs: &[String], program: &Address) -> u64 {
    let prefix = format!("Program {program} consumed ");
    logs.iter().filter_map(|l| l.strip_prefix(&prefix)?.split(' ').next()?.parse::<u64>().ok()).sum()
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

/// Compute units of the verification, from the logs of a `measure` wallet.
fn verify_cu(logs: &[String]) -> Option<u64> {
    let r: Vec<u64> = logs
        .iter()
        .filter_map(|l| l.strip_prefix("Program consumption: ")?.strip_suffix(" units remaining")?.parse().ok())
        .collect();
    (r.len() == 2).then(|| r[0] - r[1] - 100)
}

fn lane(label: &str, wallet_elf: &str, program: Address, payer: &Address) -> Lane {
    let mut svm = LiteSVM::new().with_sigverify(true).with_blockhash_check(false);
    svm.add_program(program, &std::fs::read(wallet_elf).expect("wallet ELF")).expect("load wallet");
    svm.airdrop(payer, 10_000_000_000_000).expect("airdrop");
    Lane { label: label.to_string(), svm }
}

fn elf_info(path: &str) -> Value {
    let elf = std::fs::read(path).expect("read ELF");
    let hex: String = Sha256::digest(&elf).iter().map(|b| format!("{b:02x}")).collect();
    json!({"path": path, "bytes": elf.len(), "sha256": hex})
}

impl Env {
    /// A JSON-RPC call, repeated after a growing pause while the node limits the rate (429), has not reached the
    /// context slot asked for (-32016) or gives no answer.
    fn rpc(&self, method: &str, params: Value) -> Value {
        let url = self.rpc.as_ref().expect("rpc");
        let body = json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).to_string();
        let mut wait = 1;
        loop {
            let out = Command::new("curl")
                .args(["-sS", "--max-time", "30", "-H", "Content-Type: application/json", "--data-binary", &body, url])
                .output()
                .expect("run curl");
            let v: Value = serde_json::from_slice(&out.stdout).unwrap_or(Value::Null);
            if !v.is_null() && v["error"]["code"] != 429 && v["error"]["code"] != -32016 {
                return v;
            }
            let answer = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
            assert!(wait <= 64, "{method}: {answer}");
            eprintln!("{method}: {}, again in {wait} s", answer.trim());
            sleep(Duration::from_secs(wait));
            wait *= 2;
        }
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
        let mut last = Value::Null;
        while t.elapsed() < Duration::from_secs(60) {
            let params = json!([sig, {"encoding": "base64", "commitment": "confirmed", "maxSupportedTransactionVersion": 1}]);
            let r = self.rpc("getTransaction", params);
            let m = &r["result"]["meta"];
            if !m.is_null() {
                self.slot.set(self.slot.get().max(u(&r["result"]["slot"])));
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
            last = r["error"].clone();
            sleep(Duration::from_millis(200));
        }
        failed(json!(format!("{sig} not confirmed within 60 s, last error {last}")))
    }

    fn account(&self, a: &Address) -> Option<(u64, Vec<u8>)> {
        if self.rpc.is_none() {
            return self.lanes[0].svm.get_account(a).map(|x| (x.lamports, x.data));
        }
        let config = json!({"encoding": "base64", "commitment": "confirmed", "minContextSlot": self.slot.get()});
        let r = self.rpc("getAccountInfo", json!([a.to_string(), config]));
        let v = &r["result"]["value"];
        let data = v["data"][0].as_str()?;
        Some((u(&v["lamports"]), B64.decode(data).expect("base64")))
    }

    fn nonce(&self, w: &Wallet) -> u64 {
        let (_, d) = self.account(&w.state).expect("state account");
        u64::from_le_bytes(d[33..41].try_into().unwrap())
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
        let cu: Vec<Value> = s.res.iter().map(|r| json!({"lane": r.label, "cu": r.cu, "err": r.err, "extra": r.extra})).collect();
        self.record(json!({"setup": what, "tx_bytes": s.bytes, "cu_limit": self.cu_limit, "loaded_limit": self.data_limit,
            "results": cu}));
    }
}

/// A transfer request: wallet, operation (index in `OPS`), destination (a system account for SOL, a token account
/// otherwise) and amount.
#[derive(Clone, Copy)]
struct Req<'a> {
    w: &'a Wallet,
    op: usize,
    dest: Address,
    amount: u64,
}

impl Req<'_> {
    fn tag(&self) -> u8 {
        TAGS[self.op]
    }

    fn source(&self, env: &Env) -> Address {
        if self.op == 0 {
            self.w.state
        } else {
            ata_of(&self.w.state, &env.mint_of(self.op), &token_of(self.op))
        }
    }

    /// `amount ∥ [decimals] ∥ [fee] ∥ memo`, as signed and sent.
    fn fields(&self) -> Vec<u8> {
        let mut f = self.amount.to_le_bytes().to_vec();
        if self.tag() >= 3 {
            f.push(DECIMALS);
        }
        if self.tag() == 4 {
            f.extend(fee_of(self.op, self.amount).to_le_bytes());
        }
        f.extend(memo_of(self.op));
        f
    }

    /// `SHA-256(DOMAIN ∥ program id ∥ state ∥ nonce ∥ tag ∥ source ∥ destination ∥ [token program] ∥ [mint] ∥ fields)`.
    fn message_at(&self, env: &Env, nonce: u64) -> [u8; 32] {
        let mut h = Sha256::new();
        for p in [DOMAIN, env.program.as_ref(), self.w.state.as_ref(), &nonce.to_le_bytes(), &[self.tag()]] {
            h.update(p);
        }
        h.update(self.source(env));
        h.update(self.dest);
        if self.op > 0 {
            h.update(token_of(self.op));
        }
        if self.tag() >= 3 {
            h.update(env.mint_of(self.op));
        }
        h.update(self.fields());
        h.finalize().into()
    }

    fn message(&self, env: &Env) -> [u8; 32] {
        self.message_at(env, env.nonce(self.w))
    }

    /// The wallet instruction carrying `sig`.
    fn ix(&self, env: &Env, sig: &[u8]) -> Instruction {
        let mut accounts = vec![AccountMeta::new(self.w.state, false)];
        if self.op > 0 {
            accounts.push(AccountMeta::new(self.source(env), false));
        }
        if self.tag() >= 3 {
            accounts.push(AccountMeta::new_readonly(env.mint_of(self.op), false));
        }
        accounts.push(AccountMeta::new(self.dest, false));
        if self.op > 0 {
            accounts.push(AccountMeta::new_readonly(token_of(self.op), false));
        }
        if !memo_of(self.op).is_empty() {
            accounts.push(AccountMeta::new_readonly(MEMO, false));
        }
        if self.op == 6 {
            accounts.push(AccountMeta::new_readonly(env.hook, false));
        }
        Instruction { program_id: env.program, accounts, data: [&[self.tag()][..], &self.fields(), sig].concat() }
    }
}

fn roles<'a>(env: &Env, ws: &'a [Wallet], extra: &[(Address, &'a str)]) -> Vec<(Address, &'a str)> {
    let mut r = vec![
        (env.payer.pubkey(), "fee payer"),
        (env.program, "wallet program"),
        (env.mint, "mint"),
        (env.mint22, "mint"),
        (env.mint_fee, "mint"),
        (env.mint_hook, "mint"),
        (TOKEN, "token program"),
        (TOKEN_2022, "token program"),
        (MEMO, "memo program"),
        (env.hook, "transfer hook program"),
        (ATA, "associated token program"),
        (SYSTEM, "system program"),
    ];
    for w in ws {
        r.push((w.state, "wallet state"));
        r.extend((1..OPS.len()).map(|op| (ata_of(&w.state, &env.mint_of(op), &token_of(op)), "wallet token account")));
    }
    r.extend_from_slice(extra);
    r
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let usage = "usage: token-transfer-client litesvm <OUT> <HOOK_ELF> <LABEL=WALLET_ELF>... | \
        localnet <OUT> <RPC_URL> <PAYER_KEYPAIR> <WALLET_ID> <WALLET_ELF> <HOOK_ID> | \
        devnet <OUT> <RPC_URL> <PAYER_KEYPAIR> <WALLET_ID> <WALLET_ELF> | \
        load <OUT> <RPC_URL> <PAYER_KEYPAIR> <WALLET_ID> <WALLET_ELF> <WALLETS> <PER_WALLET> <OP> <GAP_US>";
    let (env, elfs) = match &args[1..] {
        [cmd, out, hook, specs @ ..] if cmd == "litesvm" && !specs.is_empty() => {
            let payer = Keypair::new();
            let program = Address::new_from_array([0x77; 32]);
            let hook_id = Address::new_from_array([0x55; 32]);
            let mut lanes = Vec::new();
            let mut elfs = vec![json!({"hook": elf_info(hook)})];
            for spec in specs {
                let (label, w) = spec.split_once('=').expect(usage);
                assert!(!label.starts_with("measure") || label == "measure", "use the exact label measure");
                let mut l = lane(label, w, program, &payer.pubkey());
                l.svm.add_program(hook_id, &std::fs::read(hook).expect("hook ELF")).expect("load hook");
                lanes.push(l);
                elfs.push(json!({"lane": label, "wallet": elf_info(w)}));
            }
            let mut env = Env::new(payer, program, lanes, None, out);
            env.hook = hook_id;
            (env, elfs)
        }
        [cmd, out, url, payer, program, w] if cmd == "devnet" => {
            assert!(url == DEVNET || url.starts_with("http://127.0.0.1:"), "devnet, or a local rehearsal");
            let (mut env, mut elfs) = connect(out, url, payer, program, w);
            elfs.push(json!({"mirrored": [env.mirror(TOKEN_2022)]}));
            let genesis = env.rpc("getGenesisHash", json!([]))["result"].as_str().unwrap_or_default().to_string();
            assert!(url != DEVNET || genesis == DEVNET_GENESIS, "not devnet: genesis {genesis}");
            let (_, deployed) = env.fetch_elf(env.program);
            assert!(deployed == std::fs::read(w).expect("wallet ELF"), "the deployed wallet differs from {w}");
            devnet(env, elfs, genesis);
        }
        [cmd, out, url, payer, program, w, k, m, op, gap] if cmd == "load" => {
            assert!(url.starts_with("http://127.0.0.1:"), "local validator only");
            let env = connect(out, url, payer, program, w);
            let gap = Duration::from_micros(gap.parse().expect("gap"));
            load(env, k.parse().expect("wallets"), m.parse().expect("per wallet"), op.parse().expect("op"), gap);
        }
        [cmd, out, url, payer, program, w, hook] if cmd == "localnet" => {
            assert!(url.starts_with("http://127.0.0.1:"), "local validator only");
            let (mut env, mut elfs) = connect(out, url, payer, program, w);
            env.hook = hook.parse().expect("hook program id");
            let mirrored: Vec<Value> = [TOKEN_2022, MEMO, env.hook].into_iter().map(|p| env.mirror(p)).collect();
            elfs.push(json!({"mirrored": mirrored}));
            env.tight = true;
            (env, elfs)
        }
        _ => panic!("{usage}"),
    };
    run(env, elfs);
}

impl Env {
    fn new(payer: Keypair, program: Address, lanes: Vec<Lane>, rpc: Option<String>, out: &str) -> Env {
        let p = payer.pubkey();
        let out = File::create(out).expect("output file");
        Env {
            mint: seeded(&p, "mint", &TOKEN),
            mint22: seeded(&p, "mint22", &TOKEN_2022),
            mint_fee: seeded(&p, "mint fee", &TOKEN_2022),
            mint_hook: seeded(&p, "mint hook", &TOKEN_2022),
            hook: SYSTEM,
            payer,
            program,
            lanes,
            rpc,
            slot: Cell::new(0),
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

    fn mint_of(&self, op: usize) -> Address {
        match op {
            0..3 => self.mint,
            5 | 8 => self.mint_fee,
            6 | 9 => self.mint_hook,
            _ => self.mint22,
        }
    }

    /// Token program and mint of each mint.
    fn mints(&self) -> [(Address, Address); 4] {
        [(TOKEN, self.mint), (TOKEN_2022, self.mint22), (TOKEN_2022, self.mint_fee), (TOKEN_2022, self.mint_hook)]
    }
}

/// `CreateAccountWithSeed`: `space` bytes owned by `owner` at the address seeded from the fee payer with `seed`.
fn create_seeded(env: &Env, seed: &str, space: u64, owner: &Address) -> Instruction {
    let payer = env.payer.pubkey();
    let mut data = [&3u32.to_le_bytes()[..], payer.as_ref(), &(seed.len() as u64).to_le_bytes(), seed.as_bytes()].concat();
    data.extend([&10_000_000u64.to_le_bytes()[..], &space.to_le_bytes(), owner.as_ref()].concat());
    let accounts =
        vec![AccountMeta::new(payer, true), AccountMeta::new(seeded(&payer, seed, owner), false), AccountMeta::new_readonly(payer, true)];
    Instruction { program_id: SYSTEM, accounts, data }
}

/// Creates the mint of `token` seeded from the fee payer with `seed`, with the fee payer as its mint authority:
/// `extensions`, Token-2022 instructions on the mint, initialise extensions that take `space` bytes in all first.
fn create_mint(env: &Env, seed: &str, token: &Address, space: u64, extensions: &[Vec<u8>]) -> Vec<Instruction> {
    let mint = seeded(&env.payer.pubkey(), seed, token);
    let on_mint = |data: Vec<u8>| Instruction { program_id: *token, accounts: vec![AccountMeta::new(mint, false)], data };
    let mut ixs = vec![create_seeded(env, seed, space, token)];
    ixs.extend(extensions.iter().cloned().map(on_mint));
    ixs.push(on_mint([&[20, DECIMALS][..], env.payer.pubkey().as_ref(), &[0]].concat()));
    ixs
}

/// Token-2022 `InitializeTransferFeeConfig`: 0.5 %, at most one token, no fee authorities.
fn fee_config() -> Vec<u8> {
    [&[26, 0, 0, 0][..], &(FEE_BPS as u16).to_le_bytes(), &MAX_FEE.to_le_bytes()].concat()
}

/// The four mints of `env.mints()`: SPL Token; Token-2022 without extension, with a 0.5 % transfer fee (no fee
/// authorities, 278 bytes), and with the transfer hook `env.hook` (no hook authority, 234 bytes).
fn create_mints(env: &Env) -> Vec<Instruction> {
    let hook = [&[36, 0][..], &[0; 32], env.hook.as_ref()].concat();
    [
        create_mint(env, "mint", &TOKEN, 82, &[]),
        create_mint(env, "mint22", &TOKEN_2022, 82, &[]),
        create_mint(env, "mint fee", &TOKEN_2022, 278, &[fee_config()]),
        create_mint(env, "mint hook", &TOKEN_2022, 234, &[hook]),
    ]
    .concat()
}

fn mint_to(env: &Env, token: &Address, mint: &Address, to: &Address, amount: u64) -> Instruction {
    Instruction {
        program_id: *token,
        accounts: vec![AccountMeta::new(*mint, false), AccountMeta::new(*to, false), AccountMeta::new_readonly(env.payer.pubkey(), true)],
        data: [&[7][..], &amount.to_le_bytes()].concat(),
    }
}

fn init_ix(env: &Env, w: &Wallet) -> Instruction {
    let payer = env.payer.pubkey();
    Instruction {
        program_id: env.program,
        accounts: vec![AccountMeta::new(payer, true), AccountMeta::new(w.state, false), AccountMeta::new_readonly(SYSTEM, false)],
        data: [&[0][..], &w.pk].concat(),
    }
}

/// A test key: its three seeds are `seed` and a counter, so anyone who reads this file can sign for the wallet. Never fund
/// a wallet made with it outside a test; a real key comes from a secure random source.
fn keygen(env: &Env, name: &'static str, seed: u64) -> Wallet {
    let t = Instant::now();
    let s = |k: u64| (u128::from(k) << 64 | u128::from(seed)).to_le_bytes();
    let signer = BSlhSigner::new(SETS[0].1, s(0), s(1), s(2));
    let pk = signer.public_key();
    let state = Address::find_program_address(&[SEED, &pk], &env.program).0;
    eprintln!("keygen {name} ({}) {:.1} s", SETS[0].0, t.elapsed().as_secs_f64());
    Wallet { name, signer, pk, state, ata: ata_of(&state, &env.mint, &TOKEN) }
}

fn run(mut env: Env, elfs: Vec<Value>) {
    let payer = env.payer.pubkey();
    env.record(json!({"mode": if env.rpc.is_some() { "localnet" } else { "litesvm" }, "program": env.program.to_string(),
        "hook": env.hook.to_string(), "elfs": elfs}));
    let ws = [keygen(&env, "W_B_SLH_DSA_128", 1), keygen(&env, "W_B_SLH_DSA_128_2", 2)];

    env.setup("create mints", &create_mints(&env));
    for w in &ws {
        env.setup(&format!("init {}", w.name), &[init_ix(&env, w)]);
        let mut ixs = vec![pay(&payer, &w.state, 2_000_000_000)];
        for (token, mint) in env.mints() {
            let ata = ata_of(&w.state, &mint, &token);
            ixs.extend([ata_create(&payer, &w.state, &mint, &token), mint_to(&env, &token, &mint, &ata, 1_000_000_000_000)]);
        }
        env.setup(&format!("fund {}", w.name), &ixs);
    }
    let sol_dest = Address::new_from_array(sha(&[b"sol destination"]));
    let owner = Address::new_from_array(sha(&[b"token destination owner"]));
    // A Token-2022 account of the fee payer, on the mint without extension, that requires incoming memos.
    let memo_dest = seeded(&payer, "memo", &TOKEN_2022);
    let mut ixs = vec![pay(&payer, &sol_dest, 10_000_000)];
    ixs.extend(env.mints().iter().map(|(token, mint)| ata_create(&payer, &owner, mint, token)));
    ixs.extend([
        create_seeded(&env, "memo", 171, &TOKEN_2022),
        Instruction {
            program_id: TOKEN_2022,
            accounts: vec![AccountMeta::new(memo_dest, false), AccountMeta::new_readonly(env.mint22, false)],
            data: [&[18][..], payer.as_ref()].concat(),
        },
        Instruction {
            program_id: TOKEN_2022,
            accounts: vec![AccountMeta::new(memo_dest, false), AccountMeta::new_readonly(payer, true)],
            data: vec![30, 0],
        },
    ]);
    env.setup("fund destinations", &ixs);
    let mut dests: Vec<Address> = (0..OPS.len()).map(|op| ata_of(&owner, &env.mint_of(op), &token_of(op))).collect();
    (dests[0], dests[7]) = (sol_dest, memo_dest);
    let mut extra = vec![(sol_dest, "destination"), (memo_dest, "destination token account"), (owner, "recipient owner")];
    extra.extend(dests[1..7].iter().map(|d| (*d, "destination token account")));

    let w = &ws[0];
    for op in 0..TRANSFERS {
        let before = env.balance(op, &dests[op]);
        let mut moved = 0;
        for case in 0..CASES {
            let req = Req { w, op, dest: dests[op], amount: 1_000 + case as u64 };
            let sig = w.signer.sign(CONTEXT, &req.message(&env), None).expect("sign");
            let s = env.expect(&format!("{} {} case {case}", w.name, OPS[op]), &[req.ix(&env, &sig)], &roles(&env, &ws, &extra), &Value::Null);
            if !s.res.is_empty() {
                moved += req.amount - fee_of(op, req.amount);
            }
            env.row("transfer", op, case, &s, sig.len());
        }
        let after = env.balance(op, &dests[op]);
        if after.checked_sub(before) != Some(moved) {
            env.fail(format!("{} {}: destination went from {before} to {after}, {moved} received", w.name, OPS[op]));
        }
    }

    for op in 1..5 {
        for case in 0..CASES {
            let owner = Address::new_from_array(sha(&[b"new recipient", &[op as u8, case as u8]]));
            let (token, mint) = (token_of(op), env.mint_of(op));
            let dest = ata_of(&owner, &mint, &token);
            let req = Req { w, op, dest, amount: 1_000 + case as u64 };
            let what = format!("{} {} with account creation, case {case}", w.name, OPS[op]);
            let sig = w.signer.sign(CONTEXT, &req.message(&env), None).expect("sign");
            let ixs = [ata_create(&payer, &owner, &mint, &token), req.ix(&env, &sig)];
            let r = roles(&env, &ws, &[(owner, "recipient owner"), (dest, "recipient token account")]);
            let s = env.expect(&what, &ixs, &r, &Value::Null);
            if !s.res.is_empty() && env.balance(op, &dest) != req.amount {
                env.fail(format!("{what}: recipient balance {}", env.balance(op, &dest)));
            }
            env.row("ata", op, case, &s, sig.len());
        }
    }
    env.sized(&ws);

    for (op, dest, error) in [(8, dests[5], 31), (9, dests[6], 31), (10, memo_dest, 36)] {
        let req = Req { w: &ws[0], op, dest, amount: 1_000 };
        let sig = ws[0].signer.sign(CONTEXT, &req.message(&env), None).expect("sign");
        let expected = json!({"InstructionError": [0, {"Custom": error}]});
        let s = env.expect(&format!("{} refused", OPS[op]), &[req.ix(&env, &sig)], &roles(&env, &ws, &extra), &expected);
        let res: Vec<Value> = s.res.iter().map(|x| json!({"lane": x.label, "cu": x.cu, "err": x.err, "extra": x.extra})).collect();
        env.record(json!({"refused": OPS[op], "tx_bytes": s.bytes, "expected": expected, "results": res}));
    }

    let (wf, other) = (&ws[0], &ws[1]);
    for op in 0..TRANSFERS {
        let req = Req { w: wf, op, dest: dests[op], amount: 7_000 };
        let sig = wf.signer.sign(CONTEXT, &req.message(&env), None).expect("sign");
        let other_dest = match op {
            0 => Address::new_from_array(sha(&[b"other destination"])),
            _ => ata_of(&other.state, &env.mint_of(op), &token_of(op)),
        };
        let r = roles(&env, &ws, &[(other_dest, "other destination")]);
        env.negatives(req, &sig, Some(other), other_dest, &r);
    }
    for w in &ws {
        env.record(json!({"wallet": w.name, "set": SETS[0].0, "state": w.state.to_string(), "nonce": env.nonce(w)}));
    }
    env.report();
    if env.failures > 0 {
        eprintln!("{} expectation(s) failed", env.failures);
        std::process::exit(1);
    }
}

impl Env {
    /// Requests around one signed transfer `req`: another amount, destination, wallet (`other`), token program or memo,
    /// a changed signature, all refused; the signed request, accepted; then its replay, refused.
    fn negatives<'a>(&mut self, req: Req<'a>, sig: &[u8], other: Option<&'a Wallet>, other_dest: Address, roles: &[(Address, &str)]) {
        let refused = json!({"InstructionError": [0, {"Custom": INVALID_SIGNATURE}]});
        let incorrect_program = json!({"InstructionError": [0, "IncorrectProgramId"]});
        let mut changed = sig.to_vec();
        *changed.last_mut().expect("signature") ^= 1;
        let mut cases = vec![
            ("other_amount", Req { amount: req.amount + 1, ..req }.ix(self, sig), &refused),
            ("other_destination", Req { dest: other_dest, ..req }.ix(self, sig), &refused),
        ];
        if let Some(w) = other {
            cases.push(("other_wallet", Req { w, ..req }.ix(self, sig), &refused));
        }
        if req.op > 0 {
            let mut ix = req.ix(self, sig);
            let token = ix.accounts.iter_mut().find(|a| a.pubkey == token_of(req.op)).expect("token program");
            token.pubkey = if token.pubkey == TOKEN { TOKEN_2022 } else { TOKEN };
            cases.push(("other_token_program", ix, if req.tag() == 4 { &incorrect_program } else { &refused }));
        }
        if !memo_of(req.op).is_empty() {
            let mut ix = req.ix(self, sig);
            let last = ix.data.len() - sig.len() - 1;
            ix.data[last] ^= 1;
            cases.push(("other_memo", ix, &refused));
        }
        cases.extend([
            ("changed_signature", req.ix(self, &changed), &refused),
            ("signed", req.ix(self, sig), &Value::Null),
            ("replayed", req.ix(self, sig), &refused),
        ]);
        for (case, ix, expected) in cases {
            let sent = self.expect(&format!("{} {case}", OPS[req.op]), &[ix], roles, expected);
            let res: Vec<Value> = sent.res.iter().map(|x| json!({"lane": x.label, "cu": x.cu, "err": x.err, "extra": x.extra})).collect();
            self.record(json!({"negative": case, "op": OPS[req.op], "set": SETS[0].0, "tx_bytes": sent.bytes, "expected": expected,
                "cu_limit": self.cu_limit, "loaded_limit": self.data_limit, "results": res}));
        }
    }

    /// Transactions measured in bytes only, never sent: the recipient's token account created by the wallet through a
    /// CPI to the associated token program (`ata_cpi`: the fee payer, the owner, the System program and that program
    /// added to the wallet instruction, and the mint for `Transfer`), or at an address of the wallet program, funded
    /// from the wallet (`own_account`: the System program and the mint for `Transfer` added, and the owner in the
    /// data); the same with the fee payer as the owner (`ata_cpi_payer`, `own_account_payer`); and the transfer hook
    /// with its validation account (`hook_validation`).
    fn sized(&mut self, ws: &[Wallet]) {
        let sig = vec![0; SETS[0].1.signature_len()];
        let owner = Address::new_from_array(sha(&[b"new recipient"]));
        let p = self.payer.pubkey();
        let payer = AccountMeta::new(p, true);
        let ro = |a: Address| AccountMeta::new_readonly(a, false);
        let r = roles(self, ws, &[(owner, "recipient owner")]);
        let mut cases = Vec::new();
        for op in 1..5 {
            let mint = (TAGS[op] == 2).then(|| ro(self.mint_of(op)));
            for (ata_group, own_group, o) in [("ata_cpi", "own_account", owner), ("ata_cpi_payer", "own_account_payer", p)] {
                let req = Req { w: &ws[0], op, dest: ata_of(&o, &self.mint_of(op), &token_of(op)), amount: 1_000 };
                let owner_meta = (o != p).then(|| ro(o));
                let mut ix = req.ix(self, &sig);
                let added = [payer.clone()].into_iter().chain(owner_meta).chain([ro(SYSTEM), ro(ATA)]);
                ix.accounts.extend(added.chain(mint.clone()));
                cases.push((ata_group, op, ix));
                let mut ix = req.ix(self, &sig);
                if o == p {
                    ix.accounts.push(payer.clone());
                } else {
                    ix.data.extend(o.as_ref());
                }
                ix.accounts.extend([ro(SYSTEM)].into_iter().chain(mint.clone()));
                cases.push((own_group, op, ix));
            }
        }
        let mut ix = Req { w: &ws[0], op: 6, dest: ata_of(&owner, &self.mint_hook, &TOKEN_2022), amount: 1_000 }.ix(self, &sig);
        let validation = Address::find_program_address(&[b"extra-account-metas", self.mint_hook.as_ref()], &self.hook).0;
        ix.accounts.push(ro(validation));
        cases.push(("hook_validation", 6, ix));
        for (group, op, ix) in cases {
            let (_, _, s) = self.build(&[ix], &r, self.blockhash);
            self.row(group, op, 0, &s, sig.len());
        }
    }

    fn row(&mut self, group: &'static str, op: usize, case: usize, s: &Sent, sig_len: usize) {
        let cu: Vec<(String, u64)> = s.res.iter().map(|r| (r.label.clone(), r.cu)).collect();
        let verify: Vec<(String, u64)> =
            s.res.iter().filter(|r| r.label == "measure").filter_map(|r| Some((r.label.clone(), verify_cu(&r.logs)?))).collect();
        let token: Vec<(String, u64)> = s.res.iter().map(|r| (r.label.clone(), consumed(&r.logs, &token_of(op)))).collect();
        let cost = s.res.iter().find(|r| r.label == "chain").map(|r| u(&r.extra["cost_units"]));
        let results: Vec<Value> = s
            .res
            .iter()
            .map(|r| json!({"lane": r.label, "cu": r.cu, "err": r.err, "extra": r.extra, "token_cu": consumed(&r.logs, &token_of(op)),
                "memo_cu": consumed(&r.logs, &MEMO), "hook_cu": consumed(&r.logs, &self.hook)}))
            .collect();
        self.record(json!({"group": group, "set": SETS[0].0, "op": OPS[op], "case": case,
            "tx_bytes": s.bytes, "tx_bytes_priority_fee": s.bytes_fee, "fits": s.bytes <= MAX_WIRE, "sig_bytes": sig_len,
            "cu_limit": self.cu_limit, "loaded_limit": self.data_limit,
            "executed": !s.res.is_empty(), "layout": s.layout, "results": results, "verify_cu": verify}));
        self.rows.push(Row { group, op, bytes: s.bytes, bytes_fee: s.bytes_fee, cu, verify, token, cost });
    }

    fn report(&mut self) {
        let labels: Vec<String> = match self.rpc {
            Some(_) => vec!["chain".into(), "litesvm".into()],
            None => self.lanes.iter().map(|l| l.label.clone()).collect(),
        };
        let reference = labels[0].clone();
        let mut lines = Vec::new();
        let mut summaries = Vec::new();
        for group in ["transfer", "ata", "ata_2tx", "ata_cpi", "ata_cpi_payer", "own_account", "own_account_payer", "hook_validation"] {
            if !self.rows.iter().any(|r| r.group == group) {
                continue;
            }
            lines.push(format!(
                "\n{group}: {:<20} {:<8} {:>5} {:>5} {:>8} {:>4}  {:>7} {:>7} {:>7} {:>7} {:>6} {:>6} {:>6}  {}",
                "op", "set", "tx_B", "left", "left_fee", "fits", "cu_min", "cu_med", "cu_max", "verify", "token", "rest", "cost",
                labels.iter().skip(1).map(|l| format!("{l:>9}")).collect::<Vec<_>>().join(" ")
            ));
            for op in 0..OPS.len() {
                let rows: Vec<&Row> = self.rows.iter().filter(|r| r.group == group && r.op == op).collect();
                let Some(first) = rows.first() else { continue };
                let pick = |label: &str, v: fn(&Row) -> &Vec<(String, u64)>| -> Vec<u64> {
                    rows.iter().filter_map(|r| v(r).iter().find(|x| x.0 == label).map(|x| x.1)).collect()
                };
                let med_of = |v: &[u64]| if v.is_empty() { 0 } else { median(v) };
                let cu = pick(&reference, |r| &r.cu);
                let fits = first.bytes <= MAX_WIRE;
                let left = MAX_WIRE as i64 - first.bytes as i64;
                let left_fee = MAX_WIRE as i64 - first.bytes_fee as i64;
                let (min, med, max) = if cu.is_empty() { (0, 0, 0) } else { (*cu.iter().min().unwrap(), median(&cu), *cu.iter().max().unwrap()) };
                let vmed = med_of(&pick("measure", |r| &r.verify));
                let tmed = med_of(&pick(&reference, |r| &r.token));
                let rest = med_of(&rows.iter().filter_map(|r| {
                    let total = r.cu.iter().find(|x| x.0 == reference)?.1;
                    let token = r.token.iter().find(|x| x.0 == reference)?.1;
                    let verify = r.verify.iter().find(|x| x.0 == "measure")?.1;
                    Some(total.saturating_sub(verify + token))
                }).collect::<Vec<_>>());
                let cost = med_of(&rows.iter().filter_map(|r| r.cost).collect::<Vec<_>>());
                let others: Vec<u64> = labels.iter().skip(1).map(|l| med_of(&pick(l, |r| &r.cu))).collect();
                summaries.push(json!({"summary": group, "op": OPS[op], "set": SETS[0].0,
                    "tx_bytes": first.bytes, "left": left, "left_priority_fee": left_fee, "fits": fits, "cases": cu.len(),
                    "cu_min": min, "cu_median": med, "cu_max": max, "verify_median": vmed, "token_median": tmed,
                    "rest_median": rest, "cost_units_median": cost,
                    "medians": labels.iter().skip(1).zip(&others).map(|(l, c)| json!({"lane": l, "cu_median": c})).collect::<Vec<_>>()}));
                lines.push(format!(
                    "{:>8} {:<20} {:<8} {:>5} {:>5} {:>8} {:>4}  {:>7} {:>7} {:>7} {:>7} {:>6} {:>6} {:>6}  {}",
                    "", OPS[op], SETS[0].0, first.bytes, left, left_fee, if fits { "yes" } else { "no" },
                    min, med, max, vmed, tmed, rest, cost,
                    others.iter().map(|c| format!("{c:>9}")).collect::<Vec<_>>().join(" ")
                ));
            }
        }
        for s in summaries {
            self.record(s);
        }
        println!("{}", lines.join("\n"));
    }
}

/// An environment on a validator, with a LiteSVM mirror holding the validator's Token and ATA programs.
fn connect(out: &str, url: &str, payer: &str, program: &str, w: &str) -> (Env, Vec<Value>) {
    let payer = read_keypair_file(payer).expect("payer keypair");
    let program: Address = program.parse().expect("wallet program id");
    let lanes = vec![lane("litesvm", w, program, &payer.pubkey())];
    let mut env = Env::new(payer, program, lanes, Some(url.to_string()), out);
    let version = env.rpc("getVersion", json!([]))["result"].clone();
    let mirrored = [env.mirror(TOKEN), env.mirror(ATA)];
    let elfs = vec![json!({"lane": "litesvm", "wallet": elf_info(w), "validator": version, "rpc": url, "mirrored": mirrored})];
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

/// The devnet measurement: 50 transfers (SOL, SPL Token `Transfer` and `TransferChecked`, Token-2022
/// `TransferChecked` and `TransferCheckedWithFee`), 10 transfers to a token account created just before, 2 attempts
/// to create the account in the same transaction, 23 refused, accepted or replayed requests and 6 Ed25519 baselines,
/// one at a time. Each run has a wallet and mints of its own, labelled with the slot at its start.
fn devnet(mut env: Env, elfs: Vec<Value>, genesis: String) -> ! {
    let payer = env.payer.pubkey();
    (env.tight, env.pause) = (true, Duration::from_millis(1500));
    let run = u(&env.rpc("getSlot", json!([]))["result"]);
    let seeds = ["mint", "mint22", "mint fee"].map(|s| format!("{s} {run}"));
    (env.mint, env.mint22, env.mint_fee) =
        (seeded(&payer, &seeds[0], &TOKEN), seeded(&payer, &seeds[1], &TOKEN_2022), seeded(&payer, &seeds[2], &TOKEN_2022));
    env.record(json!({"mode": "devnet", "program": env.program.to_string(), "payer": payer.to_string(), "genesis": genesis,
        "run": run, "elfs": elfs}));
    let w = keygen(&env, "W_B_SLH_DSA_128", run);
    let ws = std::slice::from_ref(&w);
    let mints = [
        create_mint(&env, &seeds[0], &TOKEN, 82, &[]),
        create_mint(&env, &seeds[1], &TOKEN_2022, 82, &[]),
        create_mint(&env, &seeds[2], &TOKEN_2022, 278, &[fee_config()]),
    ];
    env.setup("create mints", &mints.concat());
    let payer_ata = ata_of(&payer, &env.mint, &TOKEN);
    let sol_dest = Address::new_from_array(sha(&[b"devnet sol destination", env.program.as_ref()]));
    let owner = Address::new_from_array(sha(&[b"devnet token destination owner", env.program.as_ref()]));
    let token_dest = ata_of(&owner, &env.mint, &TOKEN);
    let mut ixs = vec![init_ix(&env, &w), pay(&payer, &w.state, 20_000_000), ata_create(&payer, &w.state, &env.mint, &TOKEN),
        mint_to(&env, &TOKEN, &env.mint, &w.ata, 1_000_000_000)];
    for m in [env.mint22, env.mint_fee] {
        let ata = ata_of(&w.state, &m, &TOKEN_2022);
        ixs.extend([ata_create(&payer, &w.state, &m, &TOKEN_2022), mint_to(&env, &TOKEN_2022, &m, &ata, 1_000_000_000)]);
    }
    env.setup("init wallet", &ixs);
    env.setup("fund destinations", &[pay(&payer, &sol_dest, 1_000_000), ata_create(&payer, &owner, &env.mint, &TOKEN),
        ata_create(&payer, &payer, &env.mint, &TOKEN), mint_to(&env, &TOKEN, &env.mint, &payer_ata, 1_000_000_000),
        ata_create(&payer, &owner, &env.mint22, &TOKEN_2022), ata_create(&payer, &owner, &env.mint_fee, &TOKEN_2022)]);
    let mut dests: Vec<Address> = (0..6).map(|op| ata_of(&owner, &env.mint_of(op), &token_of(op))).collect();
    dests[0] = sol_dest;
    let extra = [(sol_dest, "destination"), (token_dest, "destination token account"), (dests[4], "destination token account"),
        (dests[5], "destination token account"), (owner, "recipient owner")];

    for op in [0, 1, 2, 4, 5] {
        let before = env.balance(op, &dests[op]);
        let mut moved = 0;
        for case in 0..10 {
            let req = Req { w: &w, op, dest: dests[op], amount: 1_000 + case as u64 };
            let sig = w.signer.sign(CONTEXT, &req.message(&env), None).expect("sign");
            let s = env.expect(&format!("{} case {case}", OPS[op]), &[req.ix(&env, &sig)], &roles(&env, ws, &extra), &Value::Null);
            moved += req.amount - fee_of(op, req.amount);
            env.row("transfer", op, case, &s, sig.len());
        }
        let after = env.balance(op, &dests[op]);
        if after.checked_sub(before) != Some(moved) {
            env.fail(format!("{}: destination went from {before} to {after}, {moved} sent", OPS[op]));
        }
    }

    for case in 0..10 {
        let op = 1 + case % 2;
        let owner = Address::new_from_array(sha(&[b"devnet new recipient", env.program.as_ref(), &[case as u8]]));
        let dest = ata_of(&owner, &env.mint, &TOKEN);
        env.setup(&format!("create recipient account {case}"), &[ata_create(&payer, &owner, &env.mint, &TOKEN)]);
        let req = Req { w: &w, op, dest, amount: 2_000 + case as u64 };
        let sig = w.signer.sign(CONTEXT, &req.message(&env), None).expect("sign");
        let r = roles(&env, ws, &[(owner, "recipient owner"), (dest, "recipient token account")]);
        let s = env.expect(&format!("{} to a new account, case {case}", OPS[op]), &[req.ix(&env, &sig)], &r, &Value::Null);
        if env.balance(op, &dest) != req.amount {
            env.fail(format!("{} to a new account, case {case}: recipient balance {}", OPS[op], env.balance(op, &dest)));
        }
        env.row("ata_2tx", op, case, &s, sig.len());
    }

    for op in 1..3 {
        let owner = Address::new_from_array(sha(&[b"devnet oversized", env.program.as_ref(), &[op as u8]]));
        let req = Req { w: &w, op, dest: ata_of(&owner, &env.mint, &TOKEN), amount: 3_000 };
        let sig = w.signer.sign(CONTEXT, &req.message(&env), None).expect("sign");
        let ixs = [ata_create(&payer, &owner, &env.mint, &TOKEN), req.ix(&env, &sig)];
        let blockhash = env.fresh_blockhash();
        env.tighten(&ixs, blockhash);
        let (_, _, wire) = env.compile(&ixs, blockhash, None);
        let r = env.rpc("sendTransaction", json!([B64.encode(&wire), {"encoding": "base64", "skipPreflight": true}]));
        eprintln!("{} with account creation in the same transaction, {} bytes: {}", OPS[op], wire.len(), r);
        env.record(json!({"oversized": OPS[op], "tx_bytes": wire.len(), "rpc": r}));
        let message = r["error"]["message"].as_str().unwrap_or_default().to_ascii_lowercase();
        if !message.contains("too large") {
            env.fail(format!("{} expected a size rejection: {r}", OPS[op]));
        }
        sleep(env.pause);
    }

    for op in [0, 1, 2, 4] {
        let req = Req { w: &w, op, dest: dests[op], amount: 7_000 };
        let sig = w.signer.sign(CONTEXT, &req.message(&env), None).expect("sign");
        let other = Address::new_from_array(sha(&[b"devnet other destination", env.program.as_ref(), &[op as u8]]));
        let r = roles(&env, ws, &[(other, "other destination")]);
        env.negatives(req, &sig, None, other, &r);
    }

    for k in 0..2u64 {
        env.setup(&format!("ed25519 sol {k}"), &[pay(&payer, &sol_dest, 1_000 + k)]);
        env.setup(&format!("ed25519 transfer {k}"), &[token_ix(3, &payer_ata, None, &token_dest, &payer, 1_000 + k)]);
        let ix = token_ix(12, &payer_ata, Some(&env.mint), &token_dest, &payer, 1_000 + k);
        env.setup(&format!("ed25519 transfer_checked {k}"), &[ix]);
    }
    env.record(json!({"wallet": w.name, "set": SETS[0].0, "state": w.state.to_string(), "nonce": env.nonce(&w)}));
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
        let timeout = Duration::from_secs(10);
        let stream = TcpStream::connect_timeout(&host.parse().expect("local address"), timeout).expect("connect");
        stream.set_read_timeout(Some(timeout)).expect("read timeout");
        stream.set_write_timeout(Some(timeout)).expect("write timeout");
        stream.set_nodelay(true).expect("nodelay");
        Conn { stream: BufReader::new(stream), host }
    }

    fn call(&mut self, body: &str) -> std::io::Result<Value> {
        let head = format!("POST / HTTP/1.1\r\nHost: {}\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n", self.host, body.len());
        let s = self.stream.get_mut();
        s.write_all(head.as_bytes()).and_then(|_| s.write_all(body.as_bytes()))?;
        let (mut len, mut chunked, mut line) = (0, false, String::new());
        loop {
            line.clear();
            if self.stream.read_line(&mut line)? == 0 {
                return Err(std::io::ErrorKind::UnexpectedEof.into());
            }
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
                if self.stream.read_line(&mut line)? == 0 {
                    return Err(std::io::ErrorKind::UnexpectedEof.into());
                }
                let n = usize::from_str_radix(line.trim(), 16).expect("chunk");
                let mut chunk = vec![0; n + 2];
                self.stream.read_exact(&mut chunk)?;
                if n == 0 {
                    break;
                }
                body.extend(&chunk[..n]);
            }
        } else {
            body.resize(len, 0);
            self.stream.read_exact(&mut body)?;
        }
        Ok(serde_json::from_slice(&body)?)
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
    env.setup("create mint", &create_mint(&env, "mint", &TOKEN, 82, &[]));
    let ws: Vec<Wallet> = (0..k).map(|i| keygen(&env, Box::leak(format!("L{i}").into_boxed_str()), 0x40 + i as u64)).collect();
    let fee_payers: Vec<Keypair> = (0..k).map(|_| Keypair::new()).collect();
    let owners: Vec<Address> = (0..k).map(|i| Address::new_from_array(sha(&[b"load owner", &[i as u8]]))).collect();
    let dests: Vec<Address> = (0..k).map(|i| if op == 0 { owners[i] } else { ata_of(&owners[i], &env.mint, &TOKEN) }).collect();
    for (j, chunk) in fee_payers.chunks(32).enumerate() {
        let ixs: Vec<Instruction> = chunk.iter().map(|f| pay(&payer, &f.pubkey(), 100_000_000_000)).collect();
        env.setup(&format!("fund fee payers {j}"), &ixs);
    }
    for (i, w) in ws.iter().enumerate() {
        let mut ixs = vec![init_ix(&env, w), pay(&payer, &w.state, 10_000_000 + 10_000 * m as u64)];
        if op == 0 {
            ixs.push(pay(&payer, &dests[i], 1_000_000));
        } else {
            ixs.extend([ata_create(&payer, &w.state, &env.mint, &TOKEN), mint_to(&env, &TOKEN, &env.mint, &w.ata, 10_000 * m as u64), ata_create(&payer, &owners[i], &env.mint, &TOKEN)]);
        }
        env.setup(&format!("init {}", w.name), &ixs);
    }
    if env.failures > 0 {
        eprintln!("{} setup transaction(s) failed", env.failures);
        std::process::exit(1);
    }

    let t = Instant::now();
    let mut signed = Vec::with_capacity(k * m);
    for r in 0..m {
        for (i, w) in ws.iter().enumerate() {
            let msg = Req { w, op, dest: dests[i], amount: 1_000 + r as u64 }.message_at(&env, r as u64);
            signed.push((i, r, w.signer.sign(CONTEXT, &msg, None).expect("sign")));
        }
    }
    let sign_s = t.elapsed().as_secs_f64();
    eprintln!("signed {} transfers in {sign_s:.1} s", signed.len());

    let ixs_of = |env: &Env, (i, r, sig): &(usize, usize, Vec<u8>)| {
        [Req { w: &ws[*i], op, dest: dests[*i], amount: 1_000 + *r as u64 }.ix(env, sig)]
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
    let slot = |env: &Env| u(&env.rpc("getSlot", json!([{"commitment": "confirmed"}]))["result"]);
    let load0 = load_avg();
    let (slot0, t0) = (slot(&env), Instant::now());
    const THREADS: usize = 8;
    let mut connections: Vec<_> = (0..THREADS).map(|_| Conn::new(&url)).collect();
    let mut sent = Vec::with_capacity(txs.len());
    for level in (0..txs.len()).step_by(k) {
        thread::scope(|s| {
            let mut workers = Vec::new();
            for (t, c) in connections.iter_mut().enumerate() {
                let txs = &txs;
                workers.push(s.spawn(move || {
                    let mut out = Vec::new();
                    for j in (level + t..level + k).step_by(THREADS) {
                        let body = json!({"jsonrpc": "2.0", "id": j, "method": "sendTransaction",
                            "params": [txs[j].0, {"encoding": "base64", "skipPreflight": true}]});
                        out.push(c.call(&body.to_string()).expect("sendTransaction"));
                    }
                    out
                }));
            }
            for worker in workers {
                sent.extend(worker.join().unwrap());
            }
        });
        sleep(gap);
    }
    let send_s = t0.elapsed().as_secs_f64();
    let refused: Vec<&Value> = sent.iter().filter(|x| x["result"].is_null()).map(|x| &x["error"]).collect();
    eprintln!("sent {} in {send_s:.2} s, {} refused by the RPC", sent.len(), refused.len());

    let mut seen = HashSet::new();
    let mut confirmed_ok = 0;
    while seen.len() < txs.len() && t0.elapsed().as_secs_f64() < send_s + 90.0 {
        for chunk in txs.chunks(256) {
            let sigs: Vec<&str> = chunk.iter().map(|x| x.1.as_str()).filter(|x| !seen.contains(*x)).collect();
            if sigs.is_empty() {
                continue;
            }
            let r = env.rpc("getSignatureStatuses", json!([sigs]));
            for (sig, st) in sigs.iter().zip(r["result"]["value"].as_array().expect("statuses")) {
                if matches!(st["confirmationStatus"].as_str(), Some("confirmed" | "finalized"))
                    && seen.insert(*sig) && st["err"].is_null()
                {
                    confirmed_ok += 1;
                }
            }
        }
        sleep(Duration::from_millis(200));
    }
    let (slot1, wall) = (slot(&env), t0.elapsed().as_secs_f64());
    let load1 = load_avg();
    let ours: HashMap<&str, usize> = txs.iter().enumerate().map(|(j, x)| (x.0.as_str(), j)).collect();
    let blocks = env.rpc("getBlocks", json!([slot0, slot1, {"commitment": "confirmed"}]))["result"].as_array().expect("blocks").clone();
    let (mut first, mut last, mut ok, mut failed, mut errors) = (u64::MAX, 0, 0, 0, HashMap::<String, usize>::new());
    let (mut fails, mut first_logs) = (Vec::new(), Vec::new());
    let mut per_block = Vec::new();
    let mut missing = Vec::new();
    let mut missing_meta = 0;
    for b in blocks.iter().map(u) {
        let r = env.rpc("getBlock", json!([b, {"encoding": "base64", "transactionDetails": "full", "rewards": false,
            "maxSupportedTransactionVersion": 1, "commitment": "confirmed"}]));
        let Some(txs_b) = r["result"]["transactions"].as_array() else {
            missing.push(b);
            continue;
        };
        let (mut n, mut n_ok, mut cu_sum, mut cost_sum, mut bytes) = (0, 0, 0, 0, 0);
        for t in txs_b {
            let b64 = t["transaction"][0].as_str().unwrap_or_default();
            let meta = &t["meta"];
            let (Some(cu), Some(cost)) = (meta["computeUnitsConsumed"].as_u64(), meta["costUnits"].as_u64()) else {
                missing_meta += 1;
                continue;
            };
            cu_sum += cu;
            cost_sum += cost;
            bytes += B64.decode(b64).map_or(0, |w| w.len());
            if let Some(&j) = ours.get(b64) {
                let Some(err) = meta.get("err") else {
                    missing_meta += 1;
                    continue;
                };
                n += 1;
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
    let complete = missing.is_empty() && missing_meta == 0 && ok == confirmed_ok
        && ok + failed == seen.len() && seen.len() == txs.len();
    let tps = complete.then(|| ok as f64 / (span as f64 * slot_ms / 1000.0).max(1e-9));
    let summary = json!({"summary": "load", "complete": complete, "missing_blocks": missing, "confirmed_ok": confirmed_ok,
        "op": OPS[op], "wallets": k, "per_wallet": m, "transactions": txs.len(),
        "tx_bytes": txs[0].2, "cu_limit": cu, "loaded_limit": data, "sign_s": sign_s, "send_s": send_s, "gap_us": gap.as_micros(),
        "missing_meta": missing_meta, "send_rate": complete.then(|| txs.len() as f64 / send_s), "rpc_refused": refused.len(),
        "landed_ok": ok, "landed_failed": failed, "errors": errors, "not_seen": txs.len() - seen.len(), "slots": [slot0, slot1],
        "wall_s": wall, "slot_ms": slot_ms, "blocks_with_ours": busy.len(), "span_slots": span, "tps_ok": tps,
        "max_ours_per_block": max("ours_ok"), "max_cu_per_block": max("cu"), "max_cost_units_per_block": max("cost_units"),
        "max_bytes_per_block": max("bytes"), "load_avg": [load0, load1]});
    println!("{summary}");
    env.record(summary);
    env.record(json!({"fails": fails, "first_logs": first_logs}));
    std::process::exit(if complete { 0 } else { 1 });
}

#[cfg(test)]
mod tests {
    use super::*;

    fn signed_checked(
        env: &Env,
        wallet: &Wallet,
        source: Address,
        destination: Address,
        amount: u64,
        nonce: u64,
        fee: Option<u64>,
    ) -> Instruction {
        let tag = if fee.is_some() { 4 } else { 3 };
        let mut fields = amount.to_le_bytes().to_vec();
        fields.push(DECIMALS);
        if let Some(fee) = fee {
            fields.extend_from_slice(&fee.to_le_bytes());
        }
        let nonce_le = nonce.to_le_bytes();
        let tag_byte = [tag];
        let message = sha(&[
            DOMAIN,
            env.program.as_ref(),
            wallet.state.as_ref(),
            &nonce_le,
            &tag_byte,
            source.as_ref(),
            destination.as_ref(),
            TOKEN_2022.as_ref(),
            env.mint_fee.as_ref(),
            &fields,
        ]);
        let signature = wallet.signer.sign(CONTEXT, &message, None).expect("sign");
        Instruction {
            program_id: env.program,
            accounts: vec![
                AccountMeta::new(wallet.state, false),
                AccountMeta::new(source, false),
                AccountMeta::new_readonly(env.mint_fee, false),
                AccountMeta::new(destination, false),
                AccountMeta::new_readonly(TOKEN_2022, false),
            ],
            data: [&tag_byte[..], &fields, &signature].concat(),
        }
    }

    #[test]
    #[ignore = "needs WALLET_ELF; scripts/sample.sh runs it"]
    fn fee_change_after_signing() {
        let elf = std::env::var("WALLET_ELF").expect("WALLET_ELF");
        let out = "/dev/null";
        let payer = Keypair::new();
        let program = Address::new_from_array([0x77; 32]);
        let lane = lane("probe", &elf, program, &payer.pubkey());
        let mut env = Env::new(payer, program, vec![lane], None, out);
        let wallet = keygen(&env, "fee-change", 0xabcdee);
        let owner = Address::new_from_array(sha(&[b"security fee recipient 2"]));
        let source = ata_of(&wallet.state, &env.mint_fee, &TOKEN_2022);
        let destination = ata_of(&owner, &env.mint_fee, &TOKEN_2022);

        let mut fee_config = vec![26, 0, 1];
        fee_config.extend_from_slice(env.payer.pubkey().as_ref());
        fee_config.push(1);
        fee_config.extend_from_slice(env.payer.pubkey().as_ref());
        fee_config.extend_from_slice(&0u16.to_le_bytes());
        fee_config.extend_from_slice(&1_000u64.to_le_bytes());
        env.setup("create mutable fee mint", &create_mint(&env, "mint fee", &TOKEN_2022, 278, &[fee_config]));
        env.setup(
            "fund mutable fee wallet",
            &[
                init_ix(&env, &wallet),
                pay(&env.payer.pubkey(), &wallet.state, 2_000_000_000),
                ata_create(&env.payer.pubkey(), &wallet.state, &env.mint_fee, &TOKEN_2022),
                mint_to(&env, &TOKEN_2022, &env.mint_fee, &source, 10_000),
                ata_create(&env.payer.pubkey(), &owner, &env.mint_fee, &TOKEN_2022),
            ],
        );
        assert_eq!(env.failures, 0);
        let plain_checked = signed_checked(&env, &wallet, source, destination, 1_000, 0, None);
        let accepted = env.send(&[plain_checked], &[]);
        assert_eq!(accepted.res[0].err, Value::Null);
        assert_eq!(env.nonce(&wallet), 1);
        assert_eq!(env.balance(5, &destination), 1_000);
        assert_eq!(env.balance(5, &source), 9_000);
        let plain_checked = signed_checked(&env, &wallet, source, destination, 1_000, 1, None);
        let fee_checked = signed_checked(&env, &wallet, source, destination, 1_000, 1, Some(0));

        let mut change_data = vec![26, 5];
        change_data.extend_from_slice(&10_000u16.to_le_bytes());
        change_data.extend_from_slice(&1_000u64.to_le_bytes());
        let change_fee = Instruction {
            program_id: TOKEN_2022,
            accounts: vec![
                AccountMeta::new(env.mint_fee, false),
                AccountMeta::new_readonly(env.payer.pubkey(), true),
            ],
            data: change_data,
        };
        env.setup("increase fee to 100 percent", &[change_fee]);
        assert_eq!(env.failures, 0);
        let svm = &mut env.lanes[0].svm;
        let clock_id: Address = "SysvarC1ock11111111111111111111111111111111".parse().unwrap();
        let mut clock = svm.get_account(&clock_id).unwrap();
        let epoch = u64::from_le_bytes(clock.data[16..24].try_into().unwrap());
        clock.data[16..24].copy_from_slice(&(epoch + 2).to_le_bytes());
        svm.set_account(clock_id, clock).unwrap();

        for ix in [plain_checked, fee_checked] {
            let refused = env.send(&[ix], &[]);
            assert_ne!(refused.res[0].err, Value::Null);
            assert!(refused.res[0].logs.iter().any(|log| log.contains("Calculated fee does not match expected fee")));
            assert_eq!(env.nonce(&wallet), 1);
            assert_eq!(env.balance(5, &destination), 1_000);
            assert_eq!(env.balance(5, &source), 9_000);
        }
    }
}
