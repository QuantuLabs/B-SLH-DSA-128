# B-SLH-DSA-128

B-SLH-DSA-128 is a hash-based signature scheme derived from SLH-DSA-SHA2-128s (FIPS 205) for
onchain verification on Solana. A program can verify a 3,692-byte signature in one transaction
using about 55,600 compute units, Solana’s measure of execution work. Signing is stateless, so
the signer does not need a record of previously used tree leaves.

## The numbers

B-SLH-DSA-128 cuts signature size by 53% and verification work on Solana by 83% to 90%.
The main trade-off is a smaller **signature budget**, the number of signing operations per key
covered by the security claim.

| Measure | B-SLH-DSA-128 | SLH-DSA-SHA2-128s | Difference for B-SLH-DSA-128 |
| --- | ---: | ---: | --- |
| Signature (bytes) | 3,692 | 7,856 | 53% smaller |
| Public key (bytes) | 32 | 32 | Same size |
| SHA-256 calls per verification | 430 | About 2,100 | About 80% fewer |
| Compute units per verification | 55,640 | 334,000 to 544,000 | 83% to 90% fewer |
| Transactions | 1 | 3 to 12 | 67% to 92% fewer |
| Signing operations per key | 2^34 (about 17.2 billion) | 2^64 (about 18 billion billion) | Reduced by a factor of 2^30 |
| Best known attack (SHA-256 evaluations) | 2^127.8 | 2^127.97 | About 11% less work |
| Standardization | Independent scheme | FIPS 205 | Separate key and signature formats |

The [specification](docs/SPEC.md) gives the sizes and hash counts. The [security analysis](docs/SECURITY.md)
compares estimated attack costs at each scheme’s budget, a difference of 0.17 bit. Both target
NIST security category 1. B-SLH-DSA-128 has no FIPS validation and its keys and signatures do
not interoperate with FIPS 205 or SP 800-230 libraries or hardware.

### How verification was measured

[LiteSVM](bench/litesvm.jsonl), a local Solana execution environment, measured 16 signatures
on 20 December 2026 in separate version-1 transactions. Verification took 55,523 to 55,677
compute units, with a median of 55,640. All reported medians use the higher middle observation
for even samples.

A context is an application label of up to 255 bytes signed with the message. Reading the
signature from an account with a 255-byte context took 55,765 compute units. In a separate
[local validator sample](bench/localnet.jsonl) on Agave 4.5.0-rc.1, each transaction used
exactly as many compute units as its LiteSVM replay.

The public key, 32-byte message and signature traveled in a 3,939-byte transaction within the
4,096-byte limit.

## Compared with other post-quantum signatures verified on Solana

The public key matters when both key and signature travel in the transaction. Together they
occupy 3,724 bytes for B-SLH-DSA-128 and 3,732 bytes for ML-DSA-44.

| Scheme | Compute units | Units saved by B-SLH-DSA-128 | Signature (bytes) | Public key (bytes) | Transactions | Security basis |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| B-SLH-DSA-128 | 55,640 | — | 3,692 | 32 | 1 | SHA-256 |
| SLH-DSA-SHA2-128s | 334,000 to 544,000 | 83% to 90% | 7,856 | 32 | 3 to 12 | SHA-256 |
| ML-DSA-44 | 260,000 | 79% | 2,420 | 1,312 | 1 | Module lattices and SHAKE |
| Falcon-512 | 165,000 to 175,000 | 66% to 68% | 666 | 897 | 1 | NTRU lattices and SHAKE |

Each project measures its own instruction, which can include a transfer or a state update.
Savings in both tables use the measured median of 55,640 units.

- [Four SLH-DSA implementations](docs/REFERENCES.md#slh-dsa-sha2-128s) report results on a local
  validator, LiteSVM or devnet. Basalt, qvault-solana, quantum-seal-wallet and solana-pqzk-fullchain
  span three version-1 transactions to twelve legacy transactions.
- [Vector by Blueshift](docs/REFERENCES.md#vector-blueshift-and-other-schemes) measured one
  signer’s verification in Mollusk. The single-transaction estimates for ML-DSA-44 and Falcon-512
  come from byte counts. With the vector registers proposed in SIMD-0714, Vector’s authors measured
  about 21,000 units for Falcon-512. The proposal leaves SHA-256 call pricing unchanged.

## What it gives up, what it keeps

The smaller signing budget and extra signer work buy shorter signatures and faster verification.
The public key stays at 32 bytes, and the security analysis follows the SPHINCS+ approach.

### Differences from FIPS 205

B-SLH-DSA-128 keeps the SPHINCS+ design and uses only SHA-256, with 16-byte hash values.
The signer does extra work so the verifier can check a shorter signature in a fixed 430 calls.
Invalid signatures can fail earlier.

- A **hypertree** stacks trees so that each layer authenticates the one below it. Two layers
  of heights 13 and 22 replace seven. The lowest two levels of the top tree hash four children
  per call. [Tree shape](docs/SPEC.md#tree-shape) describes how the nodes fit together.
- **FORS+C** signs a message digest with a key designed for a few uses. The signer searches
  for a counter that makes 19 digest bits zero, reducing the forest to eight trees of height 15.
- **WOTS+C** is a one-time signature made of hash chains. The signer searches for a counter
  that leaves exactly 136 steps across 32 base-16 chains for the verifier. This removes the
  checksum chains.
- **Folded tree tops** let the next key sign a FORS tree’s or lower hypertree layer’s
  two root children directly, saving the hash that would produce the root.
- **Parameter binding** ties the public seed to every scheme parameter. The resulting 16-byte
  seed, a 12-byte address identifying the hash operation and the payload form the
  [hash input](docs/SPEC.md#hashing), omitting the 64-byte padding block.
- **Hedged signing** mixes fresh randomness with a secret and the message by default.
  Before releasing a signature, the signer repeats key computations, checks the counters
  and [verifies the result](docs/SPEC.md#signer-integrity).

The [security analysis](docs/SECURITY.md#5-differences-from-fips-205) explains the changes.
At the respective budgets, the estimated margin above 128 bits for the few-time layer is
2.8 bits here and 5.75 bits for SLH-DSA-SHA2-128s.

## Signature budget

One key covers 2^34 signing operations, about 17.2 billion. That works out to roughly 136 per
second for four years. SLH-DSA-SHA2-128s allows 2^64, about 18 billion billion.

Each computation of the randomizer, the value that varies the message digest, counts once
across all copies of a key. Retries, failed attempts and unpublished signatures count too.
One signing call can make several attempts. The signer API keeps no count.

A deployment transfers authority to a fresh key before reaching the [budget](docs/SPEC.md#signature-budget).
It can track usage in either of two ways.

- Record each reservation durably before computing the randomizer. A reservation left unused
  by a crash still counts.
- Multiply each holder’s maximum attempt rate by the time it holds the key, then add the bounds
  across holders.

The verifier sees no count and cannot distinguish a forgery after overuse from a genuine
signature. Estimated security declines gradually beyond the budget, to about 126.4 bits at
twice the budget, 122.5 at four times and 111.5 at sixteen times.

## Signing and key generation

On an idle Apple M3 Pro, generating a key took 4.1 seconds with all 12 cores.
The signer caches 24 MiB of public top-tree nodes for subsequent signatures.

| Threads | Key generation (seconds) | Median signing time (ms) | 95th percentile signing time (ms) |
| ---: | ---: | ---: | ---: |
| 12 | 4.1 | 29.9 | 39.4 |
| 8 | 5.4 | 37.7 | 45.9 |
| 4 | 9.9 | 65.2 | 82.0 |

The table shows the best of three runs of 100 hedged signatures on six performance and six
efficiency cores. All signer checks ran, adding about 90% to CPU time per signature.

```sh
cargo run --release -p b-slh-dsa-128-sign --example keytime -- B_SLH_DSA_128 12,8,4 100
```

Phone estimates use per-core SHA-256 rates from an Android arm64 virtual device and published
chip data, with all cores active. The model puts checked signing at 1.9 times
the work of unchecked signing. A recent flagship Android phone would take 6 to 11 seconds to generate a
key and 40 to 80 ms to sign. On an iPhone with an A17 Pro, the estimates are 12 to 17 seconds
and 75 to 130 ms. Without hardware SHA-256 instructions, key generation can take minutes.

## Throughput on Solana

The [transfer example](examples/token-transfer/README.md) moves SOL or tokens with one
signature in one version-1 transaction. Compute limits throughput here. **Cost units** measure
how much of a block’s capacity a transaction consumes, including execution and scheduling overhead.

### Estimated capacity for independent accounts

| Transfer kind | Transaction (bytes) | Compute units | Cost units |
| --- | ---: | ---: | ---: |
| SOL | 3,949 | 55,989 | 58,550 |
| SPL Token Transfer | 4,015 | 57,470 | 60,355 |
| SPL Token TransferChecked | 4,049 | 57,635 | 60,520 |

| Transfer kind | Block limit (million cost units) | Transfers per block | Transfers per second at 200 ms | Transfers per second at 217 ms |
| --- | ---: | ---: | ---: | ---: |
| SOL | 50 | 853 | 4,265 | 3,931 |
| SPL Token Transfer | 50 | 828 | 4,140 | 3,816 |
| SPL Token TransferChecked | 50 | 826 | 4,130 | 3,806 |
| SOL | 100 | 1,707 | 8,535 | 7,866 |
| SPL Token Transfer | 100 | 1,656 | 8,280 | 7,631 |
| SPL Token TransferChecked | 100 | 1,652 | 8,260 | 7,613 |

- [Local measurements](examples/token-transfer/localnet.jsonl) cover eight transfers of each
  kind on Agave 4.5.0-rc.1. The table uses median compute and cost units. Every LiteSVM replay
  matched the validator’s compute count.
- The model divides the block limit by median cost and rounds down. It uses the mainnet limit
  of 50 million and a second scenario of 100 million. Shared accounts have a separate limit
  of 20 million cost units per writable account. The model also reports the ceiling for one wallet.
- Rates divide transfers per block by slot duration, the time allotted to produce a block.
  The nominal slot lasts 200 ms. Mainnet performance samples averaged 217 ms on December 18, 2026
  (`getRecentPerformanceSamples`).

In local load tests, full blocks held 854 SOL transfers or 828 SPL Token transfers at 50 million
cost units. At 100 million, a block held 1,708 SOL transfers. The cost varies by a few tens of
units with the signature, accounting for the difference from the model. In the 100 million run,
the validator executed four of the 9,600 transfers before the previous request of the same
wallet, and the nonce check refused them.

### Devnet measurements

On December 20, 2026, the example program completed ten transfers of each kind, one at a
time. This run measured individual transaction costs. Every LiteSVM replay with copies of
devnet’s token programs matched the compute count exactly.

| Transfer | Transaction (bytes) | Median compute units |
| --- | ---: | ---: |
| SOL | 3,949 | 55,956 |
| SPL Token Transfer | 4,015 | 57,458 |
| SPL Token TransferChecked | 4,049 | 57,629 |
| Token-2022 TransferChecked | 4,049 | 59,686 |
| Token-2022 TransferCheckedWithFee | 4,057 | 61,186 |

The [devnet records](examples/token-transfer/devnet.jsonl) list transaction IDs for program
`5Lps1YY5ibGB7gqcuSQxoJkCDwZnYoheqW4daueHce3M`.

### If validators verified signatures directly

[Typed transaction signers](docs/REFERENCES.md#simd-0759-typed-transaction-signers) would move
verification into validators. With bytes limiting throughput, the estimate for B-SLH-DSA-128
on [Anza’s prototype cluster](docs/REFERENCES.md#anzas-post-quantum-prototype-cluster) is
about 21,000 transfers per second.

A version-1 System transfer with compute and data limits takes 164 bytes before adding the
typed signer. The resulting sizes are 3,890 bytes for B-SLH-DSA-128 and 3,898 for ML-DSA-44.
Scaling Anza’s ML-DSA-44 rate by size gives 21,000 × 3,898 ÷ 3,890.

Anza reported 21,000 transfers per second for ML-DSA-44 and 11,000 for SLH-DSA-SHA2-128s
on December 16, 2026 on X. Its [December 3 report](https://www.anza.xyz/blog/solanas-post-quantum-path-in-the-ai-era)
gave about 18,400 with Falcon-512 signing transactions and block data. These are Anza’s
measurements, separate from the local tests here.

### Reproduce the throughput results

The first command reads the published records without starting a validator. The other
commands run benchmarks. The last sends transactions to devnet.

```sh
python3 scripts/tps_model.py
bash scripts/tps.sh
TPS_PARTS=speed,model bash scripts/tps.sh
TPS_DEVNET=1 TPS_PARTS=devnet bash scripts/tps.sh
```

Select parts with `TPS_PARTS`. Each writes records under `TPS_OUT`.

- `speed` measures native verification on one core and all cores. The Rust implementations
  cover B-SLH-DSA-128, ML-DSA-44 and SLH-DSA-SHA2-128s (`fips204` and `fips205` for the latter
  two). Optional PQClean sources from Cargo’s cached `pqcrypto-mldsa` 0.1.2 add C results for
  ML-DSA-44, SLH-DSA-SHA2-128s and Falcon-512. The `speed` profile uses fat link-time
  optimization and one code generation unit for `bench/src/bin/speed.rs`.
- `slots` measures local slot times. `load` fills blocks on a temporary validator with SOL
  and SPL Token transfers at 50 million cost units and SOL transfers at 100 million.
- `devnet` sends the transfers above only when `TPS_DEVNET=1`.
- `model` passes the run directory to `scripts/tps_model.py` to report fresh results separately.

## Use

The Rust verifier needs no standard library or heap allocation. Generate three independent
16-byte seeds from a secure random source. Use the same context and message on both sides.

```rust
use b_slh_dsa_128::{sets::B_SLH_DSA_128, verify};
use b_slh_dsa_128_sign::Signer;

let signer = Signer::new(&B_SLH_DSA_128, sk_seed, sk_prf, pk_seed);
let pk: [u8; 32] = signer.public_key();
let sig = signer.sign(ctx, msg, None)?; // Fresh randomness and signer checks
assert!(verify(&B_SLH_DSA_128, &pk, ctx, msg, &sig));
```

Hedged signing usually produces different signatures for the same message, but repeats are
possible. For replay protection, include a nonce in the signed message. A nonce is a value
the application accepts only once.

The [Solana program](docs/SPEC.md#solana-program-informative) verifies one signature per
instruction. With no accounts, concatenate the following fields in order, with lengths in bytes.

```text
len(ctx) (1) ∥ ctx ∥ public key (32) ∥ message (32) ∥ signature (3,692)
```

With one account, the account data holds the signature and the instruction ends after the message.

## Build, test, measure

The workspace uses Rust and Python 3. The parameter calculations also use NumPy.
Solana builds use platform tools v1.57 with `cargo-build-sbf`. The local validator, example
and throughput scripts use the Agave command-line tools on macOS.

The verifier, signer, benchmarks and example client share a workspace lockfile.
The three Solana programs each have their own lockfile and release profile.
The scripts run Cargo offline, so fetch the pinned dependencies once before running them.

```sh
cargo fetch
cargo fetch --manifest-path program/Cargo.toml
cargo fetch --manifest-path examples/token-transfer/program/Cargo.toml
cargo fetch --manifest-path examples/token-transfer/hook/Cargo.toml
```

The default build and tests cover the verifier and signer. The fast tests use small test
parameter sets, vectors and signer checks. Include ignored tests for full-size signing.

```sh
cargo build -p b-slh-dsa-128 -p b-slh-dsa-128-sign
cargo test
cargo test -- --include-ignored
cargo test --workspace  # Includes b-slh-dsa-128-bench and the example client
python3 -I scripts/ref_verify.py vectors/vectors.jsonl
```

The independent Python verifier uses only the standard library. In the recorded run it
accepted five vectors with the expected hash counts and rejected 872 changed inputs.
The first command below regenerates the vector file.

```sh
cargo run --release -p b-slh-dsa-128-sign --example vectors > vectors/vectors.jsonl
bash scripts/bench.sh     # Builds b-slh-dsa-128-program and writes bench/litesvm.jsonl
bash scripts/localnet.sh  # Writes bench/localnet.jsonl
bash scripts/sample.sh    # Runs the transfer example and writes its records
python3 scripts/params.py --named
python3 scripts/security_checks.py
```

The verification measurements used LiteSVM 0.18 and an 18,832-byte program binary (ELF).
The [benchmark records](bench/litesvm.jsonl) identify that binary by its SHA-256 hash.
Checkout and Cargo home paths can affect function order, binary size and hash.

```text
elf_sha256 = 515ae890b8af991b937b53a3fec22832fc50c6ad7202f75d94500fd340f60303
```

## Lean proofs

Lean 4 checks an executable specification against the test vectors. For every input, the
Rust verifier translated by [Charon](docs/REFERENCES.md#charon) and
[Aeneas](docs/REFERENCES.md#aeneas) returns the specification’s result without panicking.

For a fixed seed and valid parameters, distinct allowed address and payload pairs produce
distinct hash inputs. The proofs cover binding for chains, trees, FORS openings and parameters
for any hash function. They also show that successful signer searches produce signatures the
specification accepts. The translated verifier accepts them when the message fits in a Rust slice.

The security proof models SHA-256 as a **random oracle**, a function that assigns an independent
random result to each new input and repeats it on later queries. For one key, up to 2^34 signing
queries and Q hash queries, the probability of producing a new accepted context, message and
signature triple is at most (13Q + 3,441) / 2^130, about 126.3 bits of security.

In the full specification game, limiting both searches to 2^32 attempts each adds at most
2^−8157 to the bound for a forgery or any search failure. The [proof guide](LEAN.md) explains
the trusted Lean kernel, translation and SHA-256 syscall model. The scope excludes multiple
keys, quantum adversaries, SHA-256’s internal structure, HMAC-SHA-256 and repeated hedged
signing of the same message.

```sh
python3 proofs/scripts/check.py
```

## Status

Specification v0.3, the implementation, test vectors and measurements are available for
evaluation and testing. Reviews of the scheme and code have been internal so far.
An independent external review comes before use with funds.

## Documents

| Document | What it covers |
| --- | --- |
| [Specification](docs/SPEC.md) | Normative rules for version 0.3 |
| [Security analysis](docs/SECURITY.md) | Security claim, assumptions, signer checks and limits |
| [References](docs/REFERENCES.md) | Sources and the figures drawn from them |
| [Lean proofs](LEAN.md) | Theorems, trusted components and scope |
| [Transfer example](examples/token-transfer/README.md) | How to authorize transfers and reproduce measurements |

## Repository layout

This repository provides a signature scheme and an example integration. Applications supply
wallet features such as key storage, rotation and replay protection.

| Directory | Contents |
| --- | --- |
| `verify/` | Allocation-free Rust verifier (`no_std`) |
| `sign/` | Signer, tests, vector generator and timing example |
| `program/` | Pinocchio Solana verification program |
| `bench/` | LiteSVM and local validator benchmarks, their records and native verification timings |
| `examples/token-transfer/` | SOL, SPL Token and Token-2022 transfers, test hook, client and measurement records |
| `scripts/` | Build and measurement scripts, Python verifier, parameter and security calculations, and `loopback.c` for IPv4 and IPv6 local validator isolation |
| `vectors/` | Test vectors |
| `proofs/BSlhDsa128/` | Lean specification and proofs |
| `docs/` | Specification, security analysis and references |

## License

Copyright 2026 QuantuLabs. Licensed under the [Apache License, Version 2.0](LICENSE).
