# SLH-DSA-FV

A fast-verify variant of SLH-DSA-SHA2-128s for on-chain verification on Solana.
Same hash-based design and the same 128-bit level, with a cap on the number of
signatures per key, so that a signature fits in one transaction and costs a
fraction of the compute units.

**Status: design stage.** The parameter search and the security checks run
today. The verifier, the signer, the Pinocchio program and the LiteSVM
benchmark are not written yet, so every compute-unit figure for SLH-DSA-FV
below is a model estimate.

## Why

Verifying SLH-DSA-SHA2-128s on Solana takes about 2,100 SHA-256 calls. A call
costs 85 compute units plus half a unit per byte, so the published verifiers
land between 345K and 540K units, and the 7,856-byte signature needs 3
transactions of 4,096 bytes. Tuning code cannot change this: the count of hash
calls is the cost.

## How we get there

1. **Cap the signatures.** SLH-DSA is sized for 2^64 signatures per key. A
   wallet never gets near that. With 128 bits held up to 2^28 signatures, the
   hypertree shrinks from 7 layers to 2. NIST takes the same direction in the
   draft SP 800-230 (cap 2^24).
2. **Move work to the signer.** WOTS+C and FORS+C (SPHINCS+C) replace checksum
   chains and one FORS tree by grinding done off-chain. The target digit sum
   is chosen so the verifier walks few chain steps, and its cost is constant.
3. **Fit the hash to the runtime.** No padding block in hash inputs, a
   16-byte address, and Merkle nodes of arity 4 when bytes are available: one
   wide call is cheaper than two narrow ones.
4. **Keep signing practical.** The draft SP 800-230 set `128-24` verifies in
   few calls but signs in about a billion hashes. The sets here stay near
   2^24.5 hashes per signature (model), which a laptop or phone can do.

Closest prior work: SPHINCS- for the EVM, which applies WOTS+C and FORS+C with
a capped hypertree. Sources are in [docs/REFERENCES.md](docs/REFERENCES.md).

## Numbers

| | Signature | Transactions (4,096 B) | Verifier hash calls | Compute units | 128 bits up to |
| --- | --- | --- | --- | --- | --- |
| SLH-DSA-SHA2-128s (Basalt, measured) | 7,856 B | 3 | ~2,100 | 345K–374K | 2^64 |
| SP 800-230 draft `128-24` | 3,856 B | 1 if the rest of the transaction fits in 240 B | ~280 (hand count) | not measured | 2^24 |
| **FV-128-4K** | 3,448 B | 1 | ~412 | ~55K (estimate) | 2^28 |
| **FV-128-8K** | 5,528 B | 2 (1 with 8,192-byte transactions) | ~194 | ~28K (estimate) | 2^28 |

Estimates use 85 + bytes/2 + 20 units per hash call (`tools/params.py`).
8,192-byte transactions are a draft proposal (SIMD-0742) with no date.

## Security in short

Unchanged: SHA-256 only, 16-byte hashes, category 1, stateless, 32-byte public
key. Given up: the margin of the few-time layer beyond the cap (115 bits at
2^32 signatures for FV-128-4K), the standard and its test vectors, and about
ten times more signing work. One rule is new: the WOTS+C counter must be
deterministic. Details, formulas and checks: [docs/SECURITY.md](docs/SECURITY.md).

## Use in a program

Planned: a `no_std` verifier crate with no framework dependency, called from a
Pinocchio program as `verify(&FV_128_4K, &public_key, context, message, signature)`.

## Layout

| Path | Content |
| --- | --- |
| `docs/SPEC.md` | Scheme and byte layouts (draft) |
| `docs/SECURITY.md` | What is kept, what is given up, what was checked |
| `docs/REFERENCES.md` | Annotated bibliography |
| `tools/params.py` | Parameter search and cost model |
| `tools/security_checks.py` | Formula against simulation, WOTS+C checks |
