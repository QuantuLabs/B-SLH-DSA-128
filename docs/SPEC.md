# SLH-DSA-FV — specification draft v0.1

Status: design draft, unaudited. The byte layouts below are the ones the
reference crates implement; they can still change before a first release.

SLH-DSA-FV ("fast verify") keeps the structure of SLH-DSA-SHA2-128s (FIPS 205):
a hypertree of one-time WOTS keys certifying a few-time FORS key that signs the
message digest. Four things change, all to reduce the number of SHA-256 calls
the verifier makes:

1. **Capped signature count.** The hypertree has 1 or 2 layers instead of 7.
   The 128-bit level holds up to a stated number of signatures per key instead
   of 2^64.
2. **WOTS+C** (SPHINCS+C, ePrint 2022/778). No checksum chains. The signer
   grinds a counter until the digit sum hits a fixed target, chosen so the
   verifier walks few chain steps. Verification cost is constant.
3. **FORS+C** (same paper, generalised). The signer grinds the randomizer until
   `z` digest bits are zero, which replaces part of the few-time security by a
   proof of work and removes FORS trees from the signature.
4. **Compact hash inputs and wide Merkle nodes.** Hash inputs carry no padding
   block and a 12-byte address, and Merkle trees may have arity 4, 8 or 16: on
   Solana a hash call costs 85 units plus half a unit per byte, so one wide
   call is cheaper than several narrow ones.

## Notation

`n = 16` bytes per hash value. Integers are big-endian. `Trunc16` keeps the
first 16 bytes. Bit strings are read most significant bit first: bit 0 of a
byte string is the top bit of its first byte.

## Parameters

| Symbol | Meaning | Limits |
| --- | --- | --- |
| d | hypertree layers | 1 to 3 |
| h_0 … h_{d−1} | height of the trees of each layer, layer 0 at the bottom | 1 ≤ h_j ≤ 32, h = Σ h_j ≤ 40 |
| bx | log2 of the arity of hypertree nodes | 1 to 4, divides every h_j |
| k, a | FORS trees in the signature, height of each | 1 ≤ k ≤ 16, a ≥ 1, k·2^a ≤ 2^32 |
| bf | log2 of the arity of FORS nodes | 1 to 4, divides a |
| z | digest bits that must be zero | k·a + h + z ≤ 256 |
| lgw, l | log2 of the Winternitz base w, number of chains | lgw 1 to 8, 128 ≤ l·lgw ≤ 256, l ≤ 128 |
| T | chain steps the verifier walks per WOTS signature | 0 < T < l·(w − 1) |

Derived: `Ax = 2^bx`, `Af = 2^bf`, `w = 2^lgw`.

### Draft parameter sets

| | FV-128-4K | FV-128-8K | SLH-DSA-SHA2-128s |
| --- | --- | --- | --- |
| h_0, h_1 | 15, 15 | 16, 16 | 7 layers of 9 |
| FORS k, a, z | 6, 19, 16 | 6, 18, 18 | 14, 12, 0 |
| FORS arity | 2 | 4 | 2 |
| WOTS w, l, T | 16, 32, 128 | 4, 64, 56 | 16, 35, ~267 on average |
| Hypertree arity | 2 | 4 | 2 |
| Signature | 3,448 B | 5,528 B | 7,856 B |
| Verifier hash calls | 412 | 194 | ~2,100 |
| 128 bits held up to | 2^28 signatures | 2^28 signatures | 2^64 signatures |

The verifier is generic over the parameters; other sets are being evaluated
(`tools/params.py`).

## Hashing

Every hash is one SHA-256 call over

    PK.seed (16) ∥ ADRS (12) ∥ payload

There is no 64-byte padding block: FIPS 205 pads so that implementations can
precompute a SHA-256 midstate, which a syscall cannot use.

ADRS, 12 bytes:

| Bytes | Field |
| --- | --- |
| 0 | type |
| 1 | layer |
| 2–6 | index, 40 bits |
| 7 | chain index, or node level |
| 8–11 | chain position, or node index |

Fields not listed for a type are zero.

With `idx` the h-bit hypertree leaf index taken from the message digest and
`s_j = h_0 + … + h_{j−1}` (`s_0 = 0`):

    g_j    = idx >> s_j                  the WOTS key used at layer j (g_0 is also the FORS instance)
    leaf_j = g_j mod 2^h_j               its position in its tree
    tree_j = g_j >> h_j  (= g_{j+1})     the tree it belongs to

| Type | Use | layer | index | byte 7 | bytes 8–11 | Payload | Output |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | WOTS chain step | j | g_j | chain i | position p of the input value | value (16) | Trunc16 |
| 1 | WOTS public key | j | g_j | | | l chain ends (16·l) | Trunc16 |
| 2 | hypertree node | j | tree_j | level t ≥ 1 | leaf_j >> (bx·t) | Ax children (16·Ax) | Trunc16 |
| 3 | FORS leaf (t = 0) or node (t ≥ 1) | 0 | g_0 | level t | i·2^(a − bf·t) + (x_i >> (bf·t)) | secret value (16), or Af children (16·Af) | Trunc16 |
| 4 | FORS public key | 0 | g_0 | | | k roots (16·k) | Trunc16 |
| 5 | WOTS+C digest | j | g_j | | | counter (4) ∥ value (16) | first l·lgw bits |
| 6 | message digest | | | | | R (16) ∥ PK.root (16) ∥ 0x00 ∥ len(ctx) (1) ∥ ctx ∥ M | 256 bits |
| 7 | WOTS secret (signer) | j | g_j | chain i | | SK.seed (16) | Trunc16 |
| 8 | FORS secret (signer) | 0 | g_0 | | i·2^a + leaf position | SK.seed (16) | Trunc16 |

`x_i` is the a-bit index of FORS tree i. The context `ctx` is at most 255
bytes.

## Keys

Public key: `PK.seed (16) ∥ PK.root (16)`, 32 bytes, as SLH-DSA-128.
Secret key: `SK.seed (16) ∥ SK.prf (16) ∥ PK.seed (16)`. `PK.root` is the root
of the single tree of layer d − 1.

## Signature

```
R (16)
FORS, for i = 0 … k−1:      secret value (16) ∥ for t = 1 … a/bf: (Af − 1) siblings (16 each)
for layer j = 0 … d−1:      counter (4) ∥ l chain values (16 each)
                            ∥ for t = 1 … h_j/bx: (Ax − 1) siblings (16 each)
```

At each level the siblings are the other children of the parent node, in
increasing position, the child on the path left out.

    size = 16 + 16·k·(1 + (a/bf)·(Af − 1)) + Σ_j (4 + 16·l + 16·(h_j/bx)·(Ax − 1))

## Verification

Input: parameters, public key, `ctx`, `M`, signature. Reject if the signature
length is not `size` or `ctx` is longer than 255 bytes.

1. `digest = SHA-256(PK.seed ∥ ADRS(6) ∥ R ∥ PK.root ∥ 0x00 ∥ len(ctx) ∥ ctx ∥ M)`.
   Read from bit 0: `x_0 … x_{k−1}` (a bits each), `idx` (h bits), then z bits.
   Reject unless the z bits are all zero.
2. FORS. For each tree i: `node = hash(type 3, t = 0, secret value)`. For
   `t = 1 … a/bf`: place `node` at slot `(x_i >> (bf·(t−1))) mod Af` among the
   Af − 1 siblings of that level and hash the Af children (type 3, level t)
   into the new `node`. The result is root i.
   `node = hash(type 4, root_0 ∥ … ∥ root_{k−1})`.
3. For each layer j from 0 to d − 1:
   - `c = hash(type 5, counter ∥ node)`; split the first l·lgw bits into l
     digits `c_i` of lgw bits. Reject unless `Σ_i (w − 1 − c_i) = T`.
   - For each chain i: start from the chain value of the signature and apply
     the chain step for positions `p = c_i … w − 2`.
   - `node = hash(type 1, the l chain ends)`.
   - For `t = 1 … h_j/bx`: place `node` at slot `(leaf_j >> (bx·(t−1))) mod Ax`
     among the siblings of that level and hash the Ax children (type 2,
     level t) into the new `node`.
4. Accept if `node = PK.root`.

The verifier makes exactly

    k·(1 + a/bf) + 1 + Σ_j (T + 2 + h_j/bx) + 1

hash calls for every valid signature.

## Signing

1. For `r = 0, 1, …`:
   `R = Trunc16(HMAC-SHA-256(SK.prf, rand (16) ∥ r (8) ∥ 0x00 ∥ len(ctx) ∥ ctx ∥ M))`
   until the message digest has its z bits at zero. `rand` is `PK.seed`
   (deterministic signing) or 16 fresh random bytes.
2. FORS: the secret value of leaf `p` of tree i is `hash(type 8, SK.seed)` at
   node index `i·2^a + p`; build each tree and output the secret value at `x_i`
   with its siblings.
3. For each layer j: chain i of key `g_j` starts at `hash(type 7, SK.seed)` and
   ends after w − 1 steps; the leaf is `hash(type 1, chain ends)`. Build the
   tree `tree_j`. Find the **smallest** counter, from 0, whose WOTS+C digest of
   `node` meets the sum, output it with the chain values at positions `c_i`
   and the siblings of `leaf_j`. `node` becomes the root of that tree.

The counter is 4 bytes. A signer that finds no counter in 0 … 2^32 − 1 fails; it
never wraps. A parameter set must leave that failure negligible: the expected
number of valid counters per key, 2^32 divided by the grinding cost, should be
at least 2^8, which bounds the grinding of a set at about 2^24.

Rules that matter for security:

- The counter of a WOTS key is a deterministic function of the secret key and
  the address: each WOTS key signs one value only (a FORS public key or a tree
  root, both derived from the seed), always under the smallest valid counter.
  A signer that emits two different counters for the same WOTS key breaks that
  key (see [SECURITY.md](SECURITY.md)).
- The signer counts nothing and stores nothing secret beyond the key. Staying
  under the signature cap is the deployment's responsibility.
- The trees of the top layer depend on the key only and may be cached.
