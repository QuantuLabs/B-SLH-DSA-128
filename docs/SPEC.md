# SLH-DSA-FV — specification draft v0

Status: design draft. Nothing here is implemented or audited yet. Every byte
layout below is a proposal that the reference implementation must confirm.

SLH-DSA-FV ("fast verify") keeps the structure of SLH-DSA-SHA2-128s (FIPS 205):
a hypertree of one-time WOTS keys certifying a few-time FORS key that signs the
message digest. Four things change, all to reduce the number of SHA-256 calls
the verifier makes:

1. **Capped signature count.** The hypertree has 2 layers instead of 7. The
   128-bit level holds up to a stated number of signatures per key (2^28 for
   the sets below) instead of 2^64.
2. **WOTS+C** (SPHINCS+C, ePrint 2022/778). No checksum chains. The signer
   grinds a counter until the digit sum hits a fixed target, chosen so the
   verifier walks few chain steps. Verification cost is constant.
3. **FORS+C** (same paper). Part of the few-time security is replaced by a
   proof of work: the signer grinds the randomizer until `z` digest bits are
   zero. One FORS tree disappears from the signature.
4. **Compact hash inputs and optional wide Merkle nodes.** Hash inputs carry no
   padding block, and Merkle trees may have arity 4 or 8 when the size budget
   allows: on Solana a hash call costs 85 units plus half a unit per byte, so
   one wide call is cheaper than several narrow ones.

## Parameters

| Symbol | Meaning |
| --- | --- |
| n = 16 | bytes per hash value (category 1, as SLH-DSA-128) |
| h, d, h' = h/d | hypertree height, layers, height of one tree |
| k, a | FORS trees present in the signature, height of each |
| z | digest bits that must be zero (proof of work) |
| w, l, T | Winternitz base, chains (l·log2 w ≥ 128), fixed verifier step count |
| bf, bx | log2 of the arity of FORS trees and of hypertree trees (bf divides a, bx divides h') |

Constraint: `k·a + h + z ≤ 256` (one SHA-256 output supplies the digest).

### Draft parameter sets

| | FV-128-4K | FV-128-8K | SLH-DSA-SHA2-128s |
| --- | --- | --- | --- |
| h, d, h' | 30, 2, 15 | 32, 2, 16 | 63, 7, 9 |
| FORS k, a, z | 6, 19, 16 | 6, 18, 18 | 14, 12, 0 |
| FORS arity | 2 | 4 | 2 |
| WOTS w, l, T | 16, 32, 128 | 4, 64, 56 | 16, 35, ~262 on average |
| Hypertree arity | 2 | 4 | 2 |
| Signature | 3,448 B | 5,528 B | 7,856 B |
| Verifier hash calls | ~412 | ~194 | ~2,100 |
| 128 bits held up to | 2^28 signatures | 2^28 signatures | 2^64 signatures |

Sizes and call counts come from `tools/params.py`; compute-unit figures are in
the README and are model estimates until `bench/` exists.

## Hash functions

All hashes are SHA-256 over `PK.seed (16) ∥ ADRS (16) ∥ payload`, truncated to
16 bytes unless stated. There is no 64-byte padding block: FIPS 205 pads so that
implementations can precompute a SHA-256 midstate, which a syscall cannot use.

ADRS, 16 bytes:

| Bytes | Field |
| --- | --- |
| 0 | layer (0 for FORS and for the bottom hypertree layer) |
| 1 | type (below) |
| 2–7 | tree index, 48 bits, big-endian |
| 8–10 | key pair (leaf) index, 24 bits, big-endian |
| 11 | chain index (WOTS) or node height (trees) |
| 12–15 | chain position (WOTS) or node index (trees), big-endian |

Types: 0 WOTS chain, 1 WOTS public key, 2 hypertree node, 3 FORS node,
4 FORS roots, 5 WOTS+C digest, 6 message digest, 7 WOTS secret, 8 FORS secret.
Types 7 and 8 are used only by the signer.

| Function | Payload | Output |
| --- | --- | --- |
| F (chain step, FORS leaf) | 16-byte value | 16 bytes |
| H (tree node) | 2^b child values | 16 bytes |
| T (WOTS public key, FORS roots) | l or k values | 16 bytes |
| WOTS+C digest | counter (4, big-endian) ∥ 16-byte value | first l·log2 w bits |
| H_msg | R (16) ∥ PK.root (16) ∥ 0x00 ∥ len(ctx) ∥ ctx ∥ M | 256 bits |

## Keys

Public key: `PK.seed (16) ∥ PK.root (16)`, 32 bytes, as SLH-DSA-128.
Secret key: `SK.seed (16) ∥ SK.prf (16) ∥ PK.seed (16)`.

## Signature

```
R (16)
FORS:        k × [ secret leaf value (16) ∥ (a/bf) × (2^bf − 1) sibling values ]
per layer:   counter (4) ∥ l chain values ∥ (h'/bx) × (2^bx − 1) sibling values
```

## Verification

1. `digest = H_msg(R, PK, ctx, M)`. Read, most significant bits first: k
   indices of a bits, the tree index (h − h' bits), the leaf index (h' bits),
   then z bits that must all be zero. Reject otherwise.
2. FORS: for each tree i, hash the revealed value into a leaf and climb to the
   root with the siblings; node indices carry the tree offset as in FIPS 205.
   `node = T(roots)` under the FORS-roots address.
3. For each layer from 0 to d − 1:
   - compute the WOTS+C digest of `node` with the layer's counter, split it
     into l digits base w, reject unless `Σ (w − 1 − digit) = T`;
   - walk each chain from its digit to position w − 1; compress the l results
     into the leaf;
   - climb the tree with the siblings to its root, which becomes `node`;
   - the leaf index for the next layer is the low h' bits of the tree index,
     which is then shifted right by h'.
4. Accept if `node = PK.root`.

## Signing rules that matter for security

- The WOTS+C counter is the **smallest** counter that satisfies the sum. It is
  a deterministic function of the key and the address. A signer that ever
  emits two different counters for the same WOTS key breaks that key (see
  `docs/SECURITY.md`).
- `R` is derived from `SK.prf`, the message and a grinding counter; the signer
  takes the first counter whose digest has z zero bits.
- The signer counts nothing and stores nothing, as in SLH-DSA. Staying under
  the signature cap is the deployment's responsibility.
