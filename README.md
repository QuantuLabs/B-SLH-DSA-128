# B-SLH-DSA-128

B-SLH-DSA-128 is a stateless hash-based signature scheme derived from SLH-DSA-SHA2-128s (FIPS 205)
for verification onchain on Solana. It keeps SHA-256 as its only primitive, 16-byte hash values, a
32-byte public key and the NIST category 1 target, and caps the number of signatures per key, so that
a 3,692-byte signature verifies in one transaction for about 55,600 compute units. This repository is
the scheme as a building block (specification, verifier crate, Solana program, signer, test vectors,
proofs), not a wallet.

## The numbers

| | `B34_37C` (base set) | `B32_37` |
| --- | --- | --- |
| Signatures per key (budget) | 2^34, about 17.2 billion | 2^32, about 4.3 billion |
| Public key, signature | 32 B, 3,692 B | 32 B, 3,692 B |
| Transaction: key, 32-byte message, signature | 3,940 B of 4,096 | 3,940 B of 4,096 |
| SHA-256 calls per verification | 430 | 426 |
| Compute units, median (range) | 55,644 (55,527 to 55,681) | 55,071 (55,025 to 55,161) |
| Signing, 12 / 8 / 4 threads, median (p95) | 29.9 (39.4) / 37.7 (45.9) / 65.2 (82.0) ms | 21.7 (28.4) / 27.1 (38.4) / 45.8 (60.8) ms |
| Key generation, 12 / 8 / 4 threads | 4.1 / 5.4 / 9.9 s | 2.1 / 2.7 / 4.9 s |
| Security | category 1 target; best known attack about 2^127.8 SHA-256 evaluations up to the budget | the same |

- Compute units and transaction bytes, measured here with `bash scripts/bench.sh`: LiteSVM 0.18, a
  26,280-byte program built with the Solana platform tools v1.57, 16 signatures per set, each in one
  version-1 transaction (the median is the higher of the two middle values). A signature read from an
  account under a 255-byte context takes 55,767 (`B34_37C`) and 55,219 (`B32_37`) units. A local Agave
  4.5.0-rc.1 validator ran its own sample (`bash scripts/localnet.sh`). Each transaction matched its
  LiteSVM mirror in compute units.
- Signing and key generation, measured on an idle Apple M3 Pro (12 cores: 6 performance,
  6 efficiency), hedged signing with every signer check, 100 signatures, the best of three runs:
  `cargo run --release -p slh-dsa-fv-sign --example keytime -- B34_37C 12,8,4 100`. The checks take
  about 90% more CPU time per signature. The signer keeps 24 MiB (`B34_37C`) or 11 MiB (`B32_37`) of
  public top-tree nodes.
- Security, computed with `python3 scripts/params.py --named`. SLH-DSA-SHA2-128s sits at 2^127.97 at
  2^64 signatures (about 18 billion billion) under the same accounting.
  [docs/SECURITY.md](docs/SECURITY.md) explains both.

`B34_37C` is the base set. `B32_37` has a budget four times smaller and a top tree half the size, for
half the key-generation work.

Phones (estimate, from per-core SHA-256 rates measured on an Android arm64 virtual device and
published chip data): key generation takes 6 to 11 s for `B34_37C` and 3 to 5 s for `B32_37` on a
recent flagship Android phone, 12 to 17 s and 6 to 9 s on an iPhone with the A17 Pro chip. A
`B34_37C` signature takes about 40 to 80 ms on the flagship and 75 to 130 ms on the iPhone, all cores
used, counting the signer checks as 1.9 times the work of an unchecked signature. Phones without
SHA-256 instructions need minutes for key generation.

## Compared with other post-quantum signatures verified on Solana

| Scheme, verifier | Compute units | Signature + public key | Transactions | `B34_37C` uses | Rests on |
| --- | --- | --- | --- | --- | --- |
| B-SLH-DSA-128 `B34_37C`, this repository | 55,644, measured here | 3,692 + 32 B | 1 | | SHA-256 |
| SLH-DSA-SHA2-128s, four open-source verifiers (1) | 334K to 544K | 7,856 + 32 B | 3 (v1) to 12 (legacy) | 83% to 90% fewer units | SHA-256 |
| ML-DSA-44, Vector by Blueshift (2) | 260K | 2,420 + 1,312 B | 1, computed from sizes | 79% fewer units | module lattices and SHAKE |
| Falcon-512, Vector by Blueshift (2) | 165K to 175K | 666 + 897 B | 1, computed from sizes | 66% to 68% fewer units | NTRU lattices and SHAKE |

1. As published by Basalt, qvault-solana, quantum-seal-wallet and solana-pqzk-fullchain, on a local
   validator, LiteSVM or devnet ([REFERENCES](docs/REFERENCES.md#slh-dsa-sha2-128s)).
2. Measured by Vector in Mollusk for one signer's verification
   ([REFERENCES](docs/REFERENCES.md#vector-blueshift-and-other-schemes)).

Each project reports the cost of its own instruction, which may include a transfer or a state update.
The signature of B-SLH-DSA-128 is larger than those of ML-DSA-44 and Falcon-512; with its public key it
takes about as many bytes as ML-DSA-44. SLH-DSA and B-SLH-DSA-128 rest only on properties of SHA-256;
ML-DSA and Falcon rest also on the hardness of lattice problems. Vector registers for programs
(SIMD-0714, a proposal) would bring Falcon-512 to about 21K units by its authors' measurement; they do
not change the price of a SHA-256 call.

## What it gives up, what it keeps

Against SLH-DSA-SHA2-128s, B-SLH-DSA-128 keeps SHA-256 as its only primitive, 16-byte values and
category 1, the SPHINCS+ structure (WOTS keys in a hypertree certify a few-time FORS key) and its
security formula, statelessness, and the 32-byte public key. It gives up:

- **A cap on signatures.** Security is stated up to a budget of 2^34 signing operations per key
  (about 17.2 billion), not 2^64 (about 18 billion billion). Past the budget it falls gradually, and no
  signature shows the count.
- **The standard.** Keys and signatures are not those of FIPS 205 or of the draft SP 800-230: no FIPS
  validation, no interoperability with SLH-DSA libraries or hardware modules.
- **Part of the heuristic margin.** The few-time layer sits 2.8 bits above 128 at the budget, against
  5.75 for SLH-DSA-SHA2-128s at its 2^64 signatures (about 18 billion billion), so the best known
  attack costs 2^127.8 instead of 2^127.97.
- **Signer time.** The signer searches counters for the message digest and for each WOTS key, and
  computes its work twice to check it: tens of milliseconds per signature and seconds of key generation
  on a laptop.

## Differences from FIPS 205

1. A budget of 2^34 or 2^32 signing operations (about 17.2 or 4.3 billion) and 2 hypertree layers
   instead of 7 ([Parameter sets](docs/SPEC.md#parameter-sets),
   [Signature budget](docs/SPEC.md#signature-budget)).
2. WOTS+C without checksum chains, and FORS+C with 19 zero bits in the message digest
   ([Overview](docs/SPEC.md#overview)).
3. Hash inputs of a 16-byte seed, a 12-byte address and the payload, without the 64-byte padding block;
   the seed is derived from the public seed and every parameter of the set
   ([Hashing](docs/SPEC.md#hashing), [Parameter binding](docs/SPEC.md#parameter-binding)).
4. Four children per hash call on the lowest levels of the top tree, and no computation of the roots of
   the FORS trees and of the lower tree ([Tree shape](docs/SPEC.md#tree-shape),
   [Verification](docs/SPEC.md#verification)).
5. Mandatory checks of the signer's work before release, and hedged signing by default
   ([Signer integrity](docs/SPEC.md#signer-integrity), [Randomiser](docs/SPEC.md#randomiser)).

[SECURITY.md](docs/SECURITY.md#5-differences-from-fips-205) gives the argument for each difference, and
the choices not taken with their reasons.

## Signature budget

The budget counts every computation of the randomiser `R` with a key, on every device: published
signatures, repeats, signatures never published and failed operations. 2^34 (about 17.2 billion) is 136
signing operations per second for 4 years; 2^32 (about 4.3 billion) is 34 per second for 4 years.
Neither a verifier nor a program can see the count, and a forgery made after overuse looks like a
genuine signature. Past the budget security falls gradually: about 126.4 bits at twice the budget, 122.5
at four times and 111.5 at sixteen times (computed). A deployment records each computation of `R`
durably before making it (a unit a crash leaves unused still counts), or bounds the count by each
holder's highest rate of computing `R` times the time it holds the key, and moves the key's authority
to a new key before the count or the bound reaches the budget. The rule is in
[Signature budget](docs/SPEC.md#signature-budget).

## Throughput on Solana

Today the signature travels as instruction data and a program verifies it, so compute, not bytes,
limits throughput. The [token-transfer example](examples/token-transfer/README.md) moves SOL or SPL
tokens on one `B34_37C` signature in one version-1 transaction:

| Transfer | Bytes | Compute units | Cost units | Per block, 50M | Per second | Per block, 100M | Per second |
| --- | --- | --- | --- | --- | --- | --- | --- |
| SOL | 3,949 | 56,039 | 58,600 | 853 | 4,265 / 3,931 | 1,706 | 8,530 / 7,862 |
| SPL Token `Transfer` | 4,015 | 57,491 | 60,376 | 828 | 4,140 / 3,816 | 1,656 | 8,280 / 7,631 |
| SPL Token `TransferChecked` | 4,049 | 57,617 | 60,502 | 826 | 4,130 / 3,806 | 1,652 | 8,260 / 7,613 |

Run `python3 scripts/tps_model.py` from the repository root to reproduce the table. All medians
here and on devnet use the higher of the two middle observations.

- Bytes, compute units and cost units come from eight transfers per row on a local Agave 4.5.0-rc.1
  validator ([localnet.jsonl](examples/token-transfer/localnet.jsonl)). Each matched its LiteSVM
  mirror in compute units. The table uses median compute and cost units.
- Per block: computed, 50 million cost units (the mainnet block limit) or 100 million divided by the
  median cost units of one transfer, rounded down, for transfers on independent writable accounts (the
  model also prints each operation's ceiling for one wallet, under the limit of 20 million cost units
  per writable account). Measured locally by filling the blocks of a local validator
  (`bash scripts/tps.sh`): full blocks held 853 SOL or 828 `Transfer` transfers under 50 million, and
  1,707 SOL transfers under 100 million (cost units vary by a few tens with the signature).
- Per second: computed, transfers per block divided by the slot time, 200 ms (nominal) / 217 ms (the
  mainnet average on 18 December 2026, from `getRecentPerformanceSamples`).

On devnet, on 19 December 2026, the same program (`5Lps1YY5ibGB7gqcuSQxoJkCDwZnYoheqW4daueHce3M`)
landed ten transfers of each kind above and ten each of Token-2022 `TransferChecked` and
`TransferCheckedWithFee`, one at a time. Bytes and median compute units, measured on devnet: SOL 3,949
and 55,996; SPL Token `Transfer` 4,015 and 57,504, `TransferChecked` 4,049 and 57,646; Token-2022
`TransferChecked` 4,049 and 59,600, `TransferCheckedWithFee` 4,057 and 61,236. Every transaction used
exactly the compute units of the same transaction run locally in LiteSVM with copies of devnet's token
programs. The transaction ids are in
[examples/token-transfer/devnet.jsonl](examples/token-transfer/devnet.jsonl)
(`TPS_DEVNET=1 TPS_PARTS=devnet bash scripts/tps.sh`). This run measures the cost of each transaction,
not a rate.

If validators checked the scheme themselves, as typed transaction signers would allow
([SIMD-0759](docs/REFERENCES.md#simd-0759-typed-transaction-signers)), bytes would limit throughput
instead. A transfer would take 3,890 bytes, against 3,898 for ML-DSA-44 (a 164-byte version-1 System
transfer with its compute and data limits, plus the typed signer), so about 21,000 transfers per second
in Anza's post-quantum prototype cluster (computed: 21,000 × 3,898 / 3,890, from Anza's ML-DSA-44
figure).
Anza reports 21,000 per second with ML-DSA-44 and 11,000 with SLH-DSA-SHA2-128s on
that cluster (post on X, 16 December 2026), and about 18,400 where Falcon-512 signs transactions and
block data ([Anza blog, 3 December 2026](https://www.anza.xyz/blog/solanas-post-quantum-path-in-the-ai-era));
these figures are Anza's, not reproduced here
([REFERENCES](docs/REFERENCES.md#anzas-post-quantum-prototype-cluster)).

`bash scripts/tps.sh` runs the throughput measurements, and `TPS_PARTS` selects among them, for
example `TPS_PARTS=speed,model bash scripts/tps.sh`. Each part writes its records to the run directory
(`TPS_OUT`):

- `speed`: native verification speed on the machine at hand, one core and all cores, of `B34_37C`
  and of the signatures Anza ran natively: ML-DSA-44 and SLH-DSA-SHA2-128s (Rust crates `fips204` and
  `fips205`), and Falcon-512 with C builds of the other two, from PQClean. The PQClean rows need the
  optional PQClean sources, which the script takes from cargo's cache (crate `pqcrypto-mldsa` 0.1.2);
  without them the run has the three Rust rows. The program is `bench/src/bin/speed.rs`, built with
  the `speed` profile (fat LTO, one codegen unit).
- `slots` and `load`: the slot times of a throwaway local validator, then its full blocks under a
  sustained rate of transfers: SOL and `Transfer` at 50 million cost units per block, SOL at 100 million.
- `devnet`: the devnet run above, sent only with `TPS_DEVNET=1`.
- `model` runs `python3 scripts/tps_model.py` with the run directory as an extra argument to include
  fresh measurements separately. Run `python3 scripts/tps_model.py` alone for the published localnet
  table, devnet samples and typed-signer estimates without starting a validator.

## Use

```rust
use slh_dsa_fv::{sets::B34_37C, verify};
use slh_dsa_fv_sign::Signer;

// SK.seed, SK.prf and PK.seed: three independent 16-byte values from a secure random source.
let signer = Signer::new(&B34_37C, sk_seed, sk_prf, pk_seed); // key generation
let pk: [u8; 32] = signer.public_key();
let sig = signer.sign(ctx, msg, None)?; // hedged, checked before release
assert!(verify(&B34_37C, &pk, ctx, msg, &sig));
```

The verifier crate (`verify/`, package `slh-dsa-fv`) is `no_std` and allocates nothing. For an accepted
signature it makes the fixed number of SHA-256 calls of its set; a rejected one may stop earlier. The
program (`program/`) verifies one signature per instruction
([Solana program](docs/SPEC.md#solana-program-informative)). A program that stores keys records the set
with each key and checks it. Hedged signing of one message twice normally gives two different
signatures, but not always, so replay protection belongs in the signed message (a nonce), never in the
signature bytes.

## Build, test, measure

Rust, Python 3 (with numpy for `scripts/params.py`), for the programs the Solana platform tools v1.57
(`cargo-build-sbf`), and for `localnet.sh`, `sample.sh` and `tps.sh` the Agave command-line tools on
macOS.

The root workspace holds the verifier, the signer, `bench/` and the example's client, with one
lockfile. `cargo build` and `cargo test` cover the verifier and the signer; `--workspace` adds the
other two. The three Solana programs, `program/` and the example's `program/` and `hook/`, are crates
of their own, each with its lockfile and its release profile. The scripts run cargo offline: fetch the
pinned crates first with `cargo fetch` for the workspace, and `cargo fetch --manifest-path` with
`program/Cargo.toml`, `examples/token-transfer/program/Cargo.toml` and
`examples/token-transfer/hook/Cargo.toml`.

```sh
cargo test                                           # verifier and signer: small sets, vectors, signer checks
cargo test -- --include-ignored                      # adds the two full sets
cargo test --workspace                               # also builds bench/ and the example's client
python3 -I scripts/ref_verify.py vectors/vectors.jsonl  # independent verifier written from the specification
cargo run --release -p slh-dsa-fv-sign --example vectors > vectors/vectors.jsonl  # regenerate the vectors
bash scripts/bench.sh                                # SBF build and LiteSVM, writes bench/litesvm.jsonl
bash scripts/localnet.sh                             # local validator, writes bench/localnet.jsonl
cargo run --release -p slh-dsa-fv-sign --example keytime -- B34_37C 12,8,4 100   # signing, key generation
python3 scripts/params.py --named                    # sizes, hash calls, security figures
python3 scripts/security_checks.py                   # sanity checks behind docs/SECURITY.md
bash scripts/sample.sh                               # token-transfer example, writes its records
bash scripts/tps.sh                                  # throughput measurements (Throughput on Solana)
```

The reference verifier uses the Python standard library only. It accepts the six vectors with the
stated number of hash calls and rejects 1,160 changed inputs.

The measured program ELF was 26,280 bytes. Its SHA-256 hash appears as `elf_sha256` in the
measurement files. The reported compute units apply to that ELF. A build from other checkout or
Cargo home paths can differ in function order, size and hash.

## Lean proofs

`proofs/` holds a Lean 4 development, rebuilt and checked by `python3 proofs/scripts/check.py`. It
transcribes verification as an executable specification and replays it on the test vectors. For a fixed
seed and a valid parameter set, distinct in-domain (address, payload) pairs give distinct hash inputs.
For every hash function, the proofs establish binding for chains, trees, FORS openings and parameter
sets, and completeness of the specified signer given successful counter searches. The Rust verifier,
translated to Lean by [Charon](docs/REFERENCES.md#charon) and [Aeneas](docs/REFERENCES.md#aeneas),
never panics, and with B34_37C or B32_37 it returns exactly the specification's result, on every input.
In a game where SHA-256 is a random oracle, an adversary with Q hash queries and at most 2^34 (about
17.2 billion) signing queries outputs a new B34_37C (context, message, signature) triple that this Rust
verifier accepts with probability at most (13Q + 3441)/2^130, about 126.3 bits.

The specification verifier accepts every signature the game's signer returns. The translated Rust
verifier does too when the signed message fits in a Rust slice. In the full specification game with
both search limits set to 2^32 (about 4.3 billion) attempts, the probability of a win or any search
failure is at most (13Q + 3441)/2^130 + 2^−8157.
[LEAN.md](LEAN.md) states each theorem, what the proofs trust (the Lean kernel, the translation, a model
of the SHA-256 syscall) and what they leave out: several keys, quantum adversaries, SHA-256's own
structure, HMAC-SHA-256, and hedged signing of one message twice.

## Status

Specification v0.3, with its implementation, test vectors and measurements. All reviews have been
internal: no third party has reviewed the scheme or the code, and it is not a NIST parameter set. Do not
protect funds with it before an external review.

## Documents

| Path | Content |
| --- | --- |
| [docs/SPEC.md](docs/SPEC.md) | Specification v0.3 (normative) |
| [docs/SECURITY.md](docs/SECURITY.md) | Claim, analysis, signer security, assurance, what is not claimed |
| [docs/REFERENCES.md](docs/REFERENCES.md) | Annotated sources and the figures taken from them |
| [LEAN.md](LEAN.md) | Lean proofs: what is machine-checked (specification, refinement of the Rust verifier, security bound), what is trusted, what is not proved |
| [examples/token-transfer/README.md](examples/token-transfer/README.md) | Token-transfer example and its measurements |

## Repository layout

- `verify/`: the `no_std` verifier (package `slh-dsa-fv`).
- `sign/`: the signer, its tests, and the `vectors` and `keytime` examples.
- `program/`: the Solana program (Pinocchio), one signature per instruction.
- `bench/`: three host programs and their records: `litesvm`, the LiteSVM benchmark
  (`litesvm.jsonl`); `localnet`, a separate sample on a local validator (`localnet.jsonl`); and
  `speed`, the native verification speed of `B34_37C` beside ML-DSA-44, SLH-DSA-SHA2-128s and
  Falcon-512.
- `examples/token-transfer/`: a program that moves SOL, SPL Token and Token-2022 tokens on one
  signature, a transfer-hook program for its Token-2022 tests, its client, and the records of its runs
  (`litesvm.jsonl`, `localnet.jsonl`, `devnet.jsonl`).
- `scripts/`: the SBF build, the benchmark, the local-validator run, the example and the throughput
  runs, the reference verifier, the parameter and security calculations, and `loopback.c`, which keeps
  the local validators on IPv4 and IPv6 loopback.
- `vectors/`: the test vectors.
- `proofs/`: the Lean development.
- `docs/`: the specification, the security analysis and the references.

## License

Copyright 2026 QuantuLabs. Licensed under the [Apache License, Version 2.0](LICENSE).
