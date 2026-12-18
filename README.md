# B-SLH-DSA-128

A hash-based signature scheme for onchain verification on Solana, derived from
SLH-DSA-SHA2-128s. Same design, same hash function and the same 128-bit level,
with a cap on the number of signatures per key, so that a signature fits in one
transaction and verifies for a fraction of the compute units. The B stands for
[Basalt](https://github.com/QuantuLabs/basalt), the wallet it is built for.

**Status: work in progress.** The verifier, the signer, the Pinocchio program
and the LiteSVM benchmark exist and every compute-unit figure below is
measured. The parameter sets are candidates, the specification will change once
more before it is frozen, and nothing here has been reviewed by a third party.
It is not a NIST parameter set. Do not protect funds with it yet.

## Why

Verifying SLH-DSA-SHA2-128s on Solana takes about 2,100 SHA-256 calls. A call
costs 85 compute units plus half a unit per byte, so the published verifiers
land between 345K and 540K units, and the 7,856-byte signature needs 3
transactions of 4,096 bytes. Tuning code cannot change this: the count of hash
calls is the cost.

## How

1. **Cap the signatures.** SLH-DSA is sized for 2^64 signatures per key. A
   wallet never gets near that. With 128 bits held up to a cap between 2^24 and
   2^32 signatures, the hypertree shrinks from 7 layers to 1 or 2. NIST takes
   the same direction in the draft SP 800-230.
2. **Move work to the signer.** WOTS+C and FORS+C (SPHINCS+C) replace checksum
   chains and one FORS tree by grinding done offchain. The target digit sum is
   chosen so the verifier walks few chain steps, and its cost is constant.
3. **Fit the hash to the runtime.** Solana charges a hash call by the byte, not
   by the block: hash inputs carry a 12-byte address and no padding block, the
   lower levels of a tree may group four children per call, and the roots that
   a WOTS key signs are replaced by their two children, which saves the calls
   that computed them.

Sources are in [docs/REFERENCES.md](docs/REFERENCES.md).

## Measured

LiteSVM 0.18, one version-1 transaction of at most 4,096 bytes carrying the
public key, a 32-byte message and the signature. Compute units are the median
over 16 signatures. Signing and key generation times are from one 12-core
laptop, all cores used, for scale only.

| Set (candidate) | 128 bits up to | Signature | Transaction | Hash calls | Compute units | Signing | Key generation |
| --- | --- | --- | --- | --- | --- | --- | --- |
| SLH-DSA-SHA2-128s (Basalt, measured there) | 2^64 | 7,856 B | 3 transactions | ~2,100 | 345K–374K | | |
| `B24_A` | 2^24 | 3,688 B | 3,936 B | 189 | 35,508 | 0.32 s | 2.4 s |
| `B28_A` | 2^28 | 3,692 B | 3,940 B | 284 | 51,954 | 1.05 s | 0.2 s |
| `B32_D1` | 2^32 | 3,688 B | 3,936 B | 258 | 43,885 | 0.83 s | 53 s |
| `B32_A` | 2^32 | 3,692 B | 3,940 B | 308 | 54,095 | 0.29 s | 3.2 s |
| `B32_F` | 2^32 | 3,692 B | 3,940 B | 413 | 64,286 | 0.03 s | 38 s |
| `B32_G` | 2^32 | 3,836 B | 4,084 B | 331 | 57,351 | 0.03 s | 55 s |
| `B40_A` | 2^40 | 3,692 B | 3,940 B | 372 | 59,014 | 0.95 s | 43 s |

These figures come from the first implementation of specification draft v0.2,
written for correctness and for translation to Lean, not yet for speed: 45 to
80 units of program instructions surround each hash call. The SHA-256 calls
alone cost between 20K and 46K units depending on the set.

Reproduce with `bash scripts/bench.sh` (Solana platform tools v1.57 and the
pinned crates); results land in `bench/measurements.jsonl`.
`bash scripts/localnet.sh` sends the same transactions to a local Agave
validator: the compute units it reports are identical for every set.

## Security in short

Unchanged from SLH-DSA-SHA2-128s: SHA-256 only, 16-byte hashes, category 1,
stateless, 32-byte public key. Given up: the margin beyond the cap (a key that
signs more than its cap loses security gradually, for instance 121 bits at
2^36 signatures and 108 bits at 2^40 for the 2^32 set `B32_A`), the standard
and its test vectors, and more
signing work. One rule is new: the WOTS+C counter must be a deterministic
function of the key. Details, formulas and checks are in
[docs/SECURITY.md](docs/SECURITY.md).

## Lean proofs

`proofs/` holds an executable Lean 4 specification of verification and 56
machine-checked theorems: address separation, chains, trees and FORS bound to
hash collisions, the WOTS+C forgery cases, parsing, hash-call counts,
completeness. The Rust verifier is translated to Lean by Charon and Aeneas; its
parameter checks, address writers and digest readers are proved to compute the
specification without panicking. The proof that its hashing loops equal the
specification is in progress. What is proved and what is assumed is listed in
[LEAN.md](LEAN.md); `python3 proofs/scripts/check.py` checks everything in about
3 minutes.

## Use

```rust
use slh_dsa_fv::{sets::B32_A, verify};

let ok = verify(&B32_A, &public_key, context, message, signature);
```

The verifier crate is `no_std`, has no framework dependency and makes a fixed
number of SHA-256 calls for a given set. Crate and set names still carry the
earlier working name and will be renamed with the frozen specification.

## Layout

| Path | Content |
| --- | --- |
| `docs/SPEC.md` | Scheme and byte layouts |
| `docs/SECURITY.md` | What is kept, what is given up, what was checked |
| `docs/REFERENCES.md` | Annotated bibliography |
| `verify/` | `no_std` verifier |
| `sign/` | Signer, round-trip tests, vector generator |
| `program/` | Pinocchio program used by the benchmark |
| `bench/` | LiteSVM benchmark and measurements |
| `vectors/` | Test vectors |
| `proofs/`, `LEAN.md` | Lean specification, theorems and their check |
| `localnet/` | The same verification on a local validator |
| `tools/` | Parameter search, cost model, security checks |
