# SLH-DSA-128B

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
   by the block: hash inputs carry a 12-byte address and no padding block.

Sources are in [docs/REFERENCES.md](docs/REFERENCES.md).

## Measured

LiteSVM 0.18, one version-1 transaction of at most 4,096 bytes carrying the
public key, a 32-byte message and the signature. Compute units are the median
over 16 signatures. Signing and key generation times are from one 12-core
laptop, for scale only.

| Set (working name) | 128 bits up to | Signature | Transaction | Hash calls | Compute units | Signing | Key generation |
| --- | --- | --- | --- | --- | --- | --- | --- |
| SLH-DSA-SHA2-128s (Basalt, measured there) | 2^64 | 7,856 B | 3 transactions | ~2,100 | 345K–374K | | |
| `Q24_C` | 2^24 | 3,492 B | 3,739 B | 208 | 36,023 | 1.4 s | 2.6 s |
| `Q24_B` | 2^24 | 3,620 B | 3,867 B | 216 | 37,337 | 0.5 s | 2.7 s |
| `Q28_B` | 2^28 | 3,608 B | 3,855 B | 296 | 49,422 | 1.3 s | 0.2 s |
| `Q24_A` | 2^24 | 3,608 B | 3,855 B | 296 | 49,479 | 0.8 s | 0.1 s |
| `Q28_C` | 2^28 | 3,656 B | 3,903 B | 315 | 51,843 | 0.3 s | 0.1 s |
| `FV_128_4K` | 2^28 | 3,448 B | 3,695 B | 412 | 61,330 | 0.2 s | 0.1 s |

The SHA-256 calls alone cost 24K to 46K of these units; the rest is program
instructions around them, which the next revision reduces. A seventh set,
`FV_128_8K` (5,528 B, 194 calls), verifies in 38,221 units but its signature
does not fit one transaction; the upload cost is not measured.

Reproduce with `bash scripts/bench.sh` (Solana platform tools v1.57 and the
pinned crates); results land in `bench/measurements.jsonl`.

## Security in short

Unchanged from SLH-DSA-SHA2-128s: SHA-256 only, 16-byte hashes, category 1,
stateless, 32-byte public key. Given up: the margin beyond the cap (a key that
signs more than its cap loses security gradually, for instance 108 bits at
2^28 signatures for a 2^24 set), the standard and its test vectors, and more
signing work. One rule is new: the WOTS+C counter must be a deterministic
function of the key. Details, formulas and checks are in
[docs/SECURITY.md](docs/SECURITY.md).

## Use

```rust
use slh_dsa_fv::{verify, FV_128_4K};

let ok = verify(&FV_128_4K, &public_key, context, message, signature);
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
| `tools/` | Parameter search, cost model, security checks |
