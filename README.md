# B-SLH-DSA-128

B-SLH-DSA-128 is a compact, optimized hash-based signature scheme derived from SLH-DSA-SHA2-128s
(FIPS 205), built for low-resource verification. On Solana, a program verifies a 3,692-byte
signature in one transaction with about 55,600 compute units (CU), Solana’s measure of execution
work. Signing is stateless: the signer keeps no record of used tree leaves.

## The numbers

| Measure | B-SLH-DSA-128 | SLH-DSA-SHA2-128s | Difference for B-SLH-DSA-128 |
| --- | ---: | ---: | --- |
| Signature (bytes) | 3,692 | 7,856 | 53% smaller |
| Public key (bytes) | 32 | 32 | Same size |
| SHA-256 calls per verification | 430 | About 2,100 | About 80% fewer |
| Compute units per verification | 55,640 | 334,000 to 544,000 | 83% to 90% fewer |
| Transactions | 1 | 3 to 12 | 67% to 92% fewer |
| Signing operations per key | 2^34 (about 17.2 billion) | 2^64 (about 18 billion billion) | Reduced by a factor of 2^30 |
| Estimated best attack (hash evaluations) | 2^127.8 | 2^127.97 | About 11% less work |
| Standardization | Independent scheme | FIPS 205 | Separate key and signature formats |

Both schemes target NIST security category 1. B-SLH-DSA-128 has no FIPS validation, and its keys
and signatures do not interoperate with FIPS 205 or SP 800-230 libraries or hardware. The
[specification](docs/SPEC.md) gives the sizes and hash counts, the [security analysis](docs/SECURITY.md)
the attack costs.

[LiteSVM](bench/litesvm.jsonl) measured 16 signatures on 20 December 2026: 55,523 to 55,677 CU,
median 55,640 (the higher middle value). In a separate [local validator sample](bench/localnet.jsonl)
on Agave 4.5.0-rc.1, each transaction used exactly the CU of its LiteSVM replay. Public key, 32-byte
message and signature fit in a 3,939-byte transaction, under the 4,096-byte limit. With the
signature read from an account and a 255-byte context, verification took 55,765 CU.

## Compared with other post-quantum signatures verified on Solana

| Scheme | Compute units | Units saved by B-SLH-DSA-128 | Signature (bytes) | Public key (bytes) | Transactions | Security basis |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| B-SLH-DSA-128 | 55,640 | — | 3,692 | 32 | 1 | SHA-256 |
| SLH-DSA-SHA2-128s | 334,000 to 544,000 | 83% to 90% | 7,856 | 32 | 3 to 12 | SHA-256 |
| ML-DSA-44 | 260,000 | 79% | 2,420 | 1,312 | 1 | Module lattices and SHAKE |
| Falcon-512 | 165,000 to 175,000 | 66% to 68% | 666 | 897 | 1 | NTRU lattices and SHAKE |

Signature and public key together take 3,724 bytes for B-SLH-DSA-128 and 3,732 for ML-DSA-44.
Each project measures its own instruction, which can include a transfer or a state update. The
SLH-DSA figures come from [four implementations](docs/REFERENCES.md#slh-dsa-sha2-128s), those for
ML-DSA-44 and Falcon-512 from [Vector by Blueshift](docs/REFERENCES.md#vector-blueshift-and-other-schemes),
measured in Mollusk; their single-transaction counts are estimated from byte sizes. With the vector registers proposed in SIMD-0714, Vector’s authors measured about 21,000 CU for
Falcon-512. The proposal leaves SHA-256 pricing unchanged.

## Differences from FIPS 205

B-SLH-DSA-128 keeps the SPHINCS+ design, SHA-256 and 16-byte hash values. It trades a smaller
signature budget and more signer work for a shorter signature, which the verifier accepts after
exactly 430 SHA-256 calls. Invalid signatures can fail earlier.

- **Hypertree.** Each layer of trees authenticates the one below. Two layers, of heights 13 and
  22, replace seven. The lowest two levels of the top tree hash four children per call
  ([tree shape](docs/SPEC.md#tree-shape)).
- **FORS+C.** FORS signs the message digest with a key meant for a few uses. The signer searches
  for a counter that makes 19 digest bits zero, which leaves eight trees of height 15.
- **WOTS+C.** WOTS signs once per key with hash chains. The signer searches for a counter that
  leaves exactly 136 chain steps across 32 base-16 chains, which removes the checksum chains.
- **Folded tree tops.** The next key signs the two root children of a FORS tree or lower
  layer directly, saving the hash that would produce the root.
- **Parameter binding.** The public seed is bound to every scheme parameter. Each addressed
  [hash input](docs/SPEC.md#hashing) is then the 16-byte bound seed, a 12-byte address and the
  payload, without FIPS 205’s 64-byte padding block.
- **Signer checks.** Before releasing a signature, the signer repeats key computations, checks
  the counters and [verifies the result](docs/SPEC.md#signer-integrity).

The [security analysis](docs/SECURITY.md#5-differences-from-fips-205) covers each change. At each
scheme’s budget, the few-time layer keeps an estimated 2.8 bits above 128 here and 5.75 bits for
SLH-DSA-SHA2-128s.

## Signature budget

The budget of 2^34 signing operations per key lasts about four years at 136 operations per second.
Every computation of the randomizer, the value that varies the message digest, counts across all
copies of the key: retries, failed attempts and unpublished signatures included. The
signer keeps no count, and the verifier cannot tell a forgery after overuse from a genuine
signature.

A deployment moves to a fresh key before reaching the [budget](docs/SPEC.md#signature-budget).
To count usage, it records each reservation durably before computing the randomizer (a reservation
lost in a crash still counts), or adds up each holder’s maximum rate of randomizer computations
multiplied by its holding time. Beyond the budget, estimated security declines gradually: about 126.4 bits at twice
the budget, 122.5 at four times and 111.5 at sixteen times.

## Signing and key generation

Best of three runs of 100 hedged signatures, with all signer checks, on an idle Apple M3 Pro
(six performance and six efficiency cores). Signing medians use the lower middle value.

| Threads | Key generation (s) | Median signing (ms) | 95th percentile signing (ms) |
| ---: | ---: | ---: | ---: |
| 12 | 4.1 | 29.9 | 39.4 |
| 8 | 5.4 | 37.7 | 45.9 |
| 4 | 9.9 | 65.2 | 82.0 |

The checks add about 90% to the CPU time of a signature. The signer caches 24 MiB of public
top-tree nodes. Estimated from per-core SHA-256 rates, a recent flagship Android phone takes 6 to
11 s to generate a key and 40 to 80 ms to sign, an iPhone with an A17 Pro 12 to 17 s and 75 to
130 ms. Without hardware SHA-256 instructions, key generation can take minutes.

## Throughput on Solana

The [transfer example](examples/token-transfer/README.md) moves SOL or tokens in one version-1
transaction, authorized by one B-SLH-DSA-128 signature, with a classical fee payer. Throughput is
limited by **cost units**, the share of a block’s capacity a transaction uses.

| Transfer | Bytes | CU | Cost units | Per block | Per second |
| --- | ---: | ---: | ---: | ---: | ---: |
| SOL | 3,949 | 55,989 | 58,550 | 853 | 3,931 |
| SPL Token `Transfer` | 4,015 | 57,470 | 60,355 | 828 | 3,816 |
| SPL Token `TransferChecked` | 4,049 | 57,635 | 60,520 | 826 | 3,806 |

Estimated for independent writable accounts, fee payers included, from the medians of
[local runs](examples/token-transfer/localnet.jsonl) on Agave 4.5.0-rc.1. Per block divides the
mainnet limit of 50 million cost units by the median cost, rounded down. Per second uses the
mainnet slot average of 217 ms (`getRecentPerformanceSamples`, 18 December 2026). A 100-million
limit roughly doubles both, to 1,707 SOL transfers per block. Local load tests filled blocks with
854 SOL or 828 SPL Token transfers at 50 million, and 1,708 SOL transfers at 100 million. One
writable account is capped at 20 million cost units per block.

### If validators verified signatures directly

[Typed transaction signers](docs/REFERENCES.md#simd-0759-typed-transaction-signers) would move
verification into validators. On its
[prototype cluster](docs/REFERENCES.md#anzas-post-quantum-prototype-cluster), Anza reported
21,000 transfers per second with ML-DSA-44 and 11,000 with SLH-DSA-SHA2-128s (16 December 2026,
not reproduced here). If transaction bytes limited throughput, scaling by size (3,890 bytes
against 3,898 for ML-DSA-44) gives an estimate of about 21,000 for B-SLH-DSA-128.

```sh
python3 scripts/tps_model.py   # Recomputes the tables from the records
bash scripts/tps.sh            # Native speed, slot times, load tests and model (options in its header)
```

## Try it on devnet

The transfer example runs on devnet at `5Lps1YY5ibGB7gqcuSQxoJkCDwZnYoheqW4daueHce3M`, an
upgradeable test deployment. The client creates a wallet with a fresh key and its own token
mints. It then sends about 100 transactions: SOL, SPL Token and Token-2022 transfers, transfers to
new accounts, and requests the program must refuse, such as a changed amount or a replay. Every
result is checked, and every landed transaction must use exactly the CU of its LiteSVM replay.

```sh
solana-keygen new --no-bip39-passphrase -o devnet-payer.json   # Fund it from https://faucet.solana.com
solana program dump --url devnet 5Lps1YY5ibGB7gqcuSQxoJkCDwZnYoheqW4daueHce3M wallet.so
cargo run --release -p token-transfer-client -- devnet devnet-run.jsonl https://api.devnet.solana.com \
  devnet-payer.json 5Lps1YY5ibGB7gqcuSQxoJkCDwZnYoheqW4daueHce3M wallet.so
```

A run takes about six minutes and spends about 0.065 SOL of devnet funds, mostly to fund the
accounts it creates. The client checks the devnet genesis hash and that the deployed program matches
`wallet.so`. Its signing keys are sample keys anyone can recompute, for test funds only.

Measured on devnet on 20 December 2026, ten transfers of each kind
([records](examples/token-transfer/devnet.jsonl)):

| Transfer | Bytes | Median CU |
| --- | ---: | ---: |
| SOL | 3,949 | 55,956 |
| SPL Token `Transfer` | 4,015 | 57,458 |
| SPL Token `TransferChecked` | 4,049 | 57,629 |
| Token-2022 `TransferChecked` | 4,049 | 59,686 |
| Token-2022 `TransferCheckedWithFee` | 4,057 | 61,186 |

To deploy your own copy, put a funded `devnet-payer.json` and new `devnet-program.json` and
`devnet-buffer.json` keypairs in one directory, fund the payer for the deployment too, and run
`TPS_KEYS=<directory> TPS_DEVNET=1 TPS_PARTS=devnet bash scripts/tps.sh`
([details](examples/token-transfer/README.md#on-devnet)). The run rewrites
`examples/token-transfer/devnet.jsonl`.

## Use

The Rust verifier needs no standard library or heap. Generate three independent 16-byte seeds
from a secure random source. Sign and verify with the same context, an application label of up to
255 bytes, and the same message.

```rust
use b_slh_dsa_128::{sets::B_SLH_DSA_128, verify};
use b_slh_dsa_128_sign::Signer;

let signer = Signer::new(&B_SLH_DSA_128, sk_seed, sk_prf, pk_seed);
let pk: [u8; 32] = signer.public_key();
let sig = signer.sign(ctx, msg, None)?; // Fresh randomness and signer checks
assert!(verify(&B_SLH_DSA_128, &pk, ctx, msg, &sig));
```

Hedged signatures of one message usually differ but can repeat. For replay protection, sign a
nonce the application accepts only once.

The [Solana program](docs/SPEC.md#solana-program-informative) verifies one signature per
instruction. Its data is the following, with lengths in bytes. With one account, the account holds
the signature and the data ends after the message.

```text
len(ctx) (1) ∥ ctx ∥ public key (32) ∥ message (32) ∥ signature (3,692)
```

## Build and test

The workspace needs Rust and Python 3, with NumPy for the parameter calculations. Solana builds
use platform tools v1.57 (`cargo-build-sbf`), and the local validator scripts use the Agave
command-line tools on macOS. The scripts run Cargo offline, so fetch the pinned dependencies first.

```sh
cargo fetch
cargo fetch --manifest-path program/Cargo.toml
cargo fetch --manifest-path examples/token-transfer/program/Cargo.toml
cargo fetch --manifest-path examples/token-transfer/hook/Cargo.toml

cargo test                         # Verifier and signer: small test sets, vectors, signer checks
cargo test -- --include-ignored    # Adds full-size signing
cargo test --workspace             # Adds the benchmarks and the example client
python3 -I scripts/ref_verify.py vectors/vectors.jsonl   # Independent Python verifier

bash scripts/bench.sh       # Builds the program, writes bench/litesvm.jsonl
bash scripts/localnet.sh    # Writes bench/localnet.jsonl
bash scripts/sample.sh      # Runs the transfer example locally
cargo run --release -p b-slh-dsa-128-sign --example keytime -- B_SLH_DSA_128 12,8,4 100
cargo run --release -p b-slh-dsa-128-sign --example vectors > vectors/vectors.jsonl
python3 scripts/params.py --named
python3 scripts/security_checks.py
```

The measurements used LiteSVM 0.18 and an 18,832-byte program binary with SHA-256
`515ae890b8af991b937b53a3fec22832fc50c6ad7202f75d94500fd340f60303`. Checkout and Cargo home
paths can change its layout and hash.

## Lean proofs

Lean 4 checks the following ([LEAN.md](LEAN.md) gives the theorems, the models and what is trusted).

- The Rust verifier, translated by [Charon](docs/REFERENCES.md#charon) and
  [Aeneas](docs/REFERENCES.md#aeneas), returns the executable specification’s result for every
  B-SLH-DSA-128 input, without panicking. The specification passes the test vectors.
- The Solana program, translated the same way, accepts exactly the well-formed instructions whose
  signature the specification accepts, in a hand-written model of the Pinocchio runtime.
- The Rust signer, through its final self-check, returns a signature only if the specification
  accepts it, and the specified signer’s successful searches always produce accepted signatures.
- For a fixed public seed and valid parameters, distinct allowed (address, payload) pairs produce
  distinct hash inputs, for any hash function.
- With SHA-256 modeled as a random oracle (an ideal random function), a classical adversary with Q
  hash queries and up to 2^34 signing queries against one key produces a new accepted (context,
  message, signature) triple with probability at most:

| Randomizer | Bound | Factor of Q |
| --- | --- | --- |
| Ideal, one per message | (13Q + 3,441) / 2^130 | about 126.3 bits |
| HMAC-SHA-256, deterministic | (17Q + 3,441) / 2^130 + q(q − 1) / 2^257 | about 125.9 bits |
| HMAC-SHA-256, hedged, each message signed once | (17Q + 3,441) / 2^130 + q(q − 1) / 2^257 | about 125.9 bits |
| HMAC-SHA-256, hedged, a message signed several times | (13Q + 3,441) / 2^130 + qQ / 2^128 + q(q − 1) / 2^128 + q(q − 1) / 2^257 | about 94 bits at q = 2^34 |

q counts signing queries. “Each message signed once” means the adversary never asks the signer twice
for the same (context, message). When it does, the qQ term bounds a fresh randomizer meeting one of
its earlier queries; it does not correspond to a known attack. At q = 2^34 that bound is about
Q / 2^94 + 2^−60. The proofs stop at the first
message-counter search, where the signer would retry; that search fails with probability below
2^−8,192. For U keys, a model that draws each key’s hash outputs independently gives
U(13Q + 3,441) / 2^130 + U(U − 1) / 2^128 with the ideal randomizer.

Out of scope: SHA-256’s internal structure, quantum adversaries, the untranslated parts of the
signer, ordinary key generation for U keys on one shared oracle, and the compiled program.

```sh
python3 proofs/scripts/check.py
```

## Status

The specification (version 0.3), implementation, test vectors and measurements are for evaluation
and testing. Reviews have been internal so far; an independent external review comes before use
with funds. Applications supply wallet features such as key storage, rotation and replay
protection.

## Repository

| Path | Contents |
| --- | --- |
| [docs/SPEC.md](docs/SPEC.md) | Specification |
| [docs/SECURITY.md](docs/SECURITY.md) | Security claim, assumptions, signer checks and limits |
| [docs/REFERENCES.md](docs/REFERENCES.md) | Sources and the figures drawn from them |
| [LEAN.md](LEAN.md) | Lean theorems, trusted components and scope |
| `verify/` | Allocation-free Rust verifier (`no_std`) |
| `sign/` | Signer, tests, vector generator and timing example |
| `program/` | Solana verification program (Pinocchio) |
| [examples/token-transfer/](examples/token-transfer/README.md) | Transfer program, test hook, client and records |
| `bench/` | Benchmarks and their records |
| `scripts/` | Build and measurement scripts, Python verifier, parameter and security calculations |
| `vectors/` | Test vectors |
| `proofs/` | Lean specification and proofs |

## License

Copyright 2026 QuantuLabs. Licensed under the [Apache License, Version 2.0](LICENSE).
