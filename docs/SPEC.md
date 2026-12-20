# B-SLH-DSA-128 — specification v0.3

B-SLH-DSA-128 is a stateless, hash-based signature scheme designed for onchain
verification on Solana. A 32-byte public key verifies a 3,692-byte signature
in 430 SHA-256 calls. SHA-256 is the only primitive.

The design derives from SLH-DSA-SHA2-128s (FIPS 205). B-SLH-DSA-128 has its
own keys and signatures and is outside the NIST standard.

## Overview

Verification starts with a digest of the message and ends at the root stored
in the public key. A hypertree links layers of hash trees by having keys in
one layer certify the trees below. Here the verifier climbs just two layers.

Five design choices determine the cost of verification.

1. The **signature budget** limits the number of signing operations per key.
   A budget of 2^34 (about 17.2 billion) allows a shallower hypertree than
   the seven layers used for 2^64 signatures (about 18 billion billion)
   in SLH-DSA-SHA2-128s.
2. **FORS+C** is a few-time signature that selects one leaf per tree from
   the message digest. The signer searches for a counter that makes 19
   digest bits zero. This work lets the signature carry fewer trees.
3. **WOTS+C** is a one-time signature made of hash chains. In place of
   checksum chains, the signer finds a counter for which the digest digits
   sum to `l·(w − 1) − T = 344`. The verifier always walks the remaining
   136 steps per layer.
4. **Compact inputs** use a 12-byte address and omit the extra padding
   block. The two lowest levels of the top tree each hash four children
   per call. This replaces two binary levels with one call on the path
   and adds 16 signature bytes per replacement.
5. **Folded tree tops** save a hash at each FORS root and at the lower
   hypertree root. The WOTS key above signs the two children directly.

WOTS+C and the generalized FORS+C construction follow SPHINCS+C
([ePrint 2022/778](REFERENCES.md)). Parameter binding incorporates every
parameter into a seed that prefixes each verification hash after derivation.

Solana measures execution work in compute units. Under the
[Agave cost model](REFERENCES.md), a SHA-256 call costs 85 compute units
plus `max(10, ⌊bytes/2⌋)` per input slice. One call over four children
therefore costs less than two calls over two children each.

Within the [signature budget](#signature-budget), B-SLH-DSA-128 targets
NIST security category 1, like SLH-DSA-SHA2-128s. The [security estimate](#security)
gives the best known attack about 2^127.8 hash queries, compared with
2^127.97 for SLH-DSA-SHA2-128s at its budget. These estimates are heuristic.

## Conventions

Only capitalized requirement keywords carry the meanings defined in
RFC 2119 and RFC 8174.

- `n = 16` bytes per hash value.
- Integers are unsigned and big-endian. `∥` is concatenation.
- `Trunc16(x)` is the first 16 bytes of x.
- Bit strings are read most significant bit first: bit 0 of a byte string is
  the top bit of its first byte. `bits(x, o, m)` is the integer whose binary
  digits, most significant first, are bits o to o + m − 1 of x.
- SHA-256 is the hash function of FIPS 180-4. Each complete SHA-256 input
  MUST be shorter than 2^64 bits, including all prefixes and suffixes. This
  also applies to the inner and outer hashes of HMAC-SHA-256 (FIPS 198-1).
- `PK.seed′` is the bound seed of a key and `ENC` the encoding of its parameter
  set (see "Parameter binding").

## Parameters

The [fixed values](#parameter-sets) define B-SLH-DSA-128. The formulas use
symbols so the same verifier can also process the test vectors. A binary
level hashes two children per parent, and a quaternary level hashes four.

| Symbol | Meaning | Limits |
| --- | --- | --- |
| d | hypertree layers | 1 or 2 |
| h_0 … h_{d−1} | height of the trees of each layer, layer 0 at the bottom | 1 ≤ h_j ≤ 32, h = Σ h_j ≤ 40 |
| q_0 … q_{d−1} | quaternary levels at the bottom of the trees of each layer | 2·q_j ≤ h_j − 1 for j < d − 1, 2·q_{d−1} ≤ h_{d−1} |
| k, a | FORS trees in the signature, height of each | 1 ≤ k ≤ 16, 1 ≤ a, k·2^a ≤ 2^32 |
| fq | quaternary levels at the bottom of each FORS tree | 2·fq ≤ a − 1 |
| z | digest bits that must be zero | z ≤ 24, k·a + h + z ≤ 256 |
| lgw, l | log2 of the Winternitz base w, number of chains | 1 ≤ lgw ≤ 8, 128 ≤ l·lgw ≤ 256, l ≤ 128 |
| T | chain steps the verifier walks per WOTS signature | 0 < T < l·(w − 1) |

`w = 2^lgw` and `h = h_0 + … + h_{d−1}`. A parameter set is valid when every
parameter is within its limits. A verifier rejects every signature under an
invalid parameter set.

### Parameter sets

B-SLH-DSA-128 uses the fixed values below. The Solana program accepts only
B-SLH-DSA-128.

| Parameter | B-SLH-DSA-128 | SLH-DSA-SHA2-128s | Difference |
| --- | ---: | ---: | --- |
| Hash value n (bytes) | 16 | 16 | Same |
| Hypertree layers d | 2 | 7 | 5 fewer |
| Bottom tree height | 13 | 9 | 4 higher |
| Top tree height | 22 | 9 | 13 higher |
| Total height h | 35 | 63 | 28 lower |
| Bottom tree quaternary levels | 0 | 0 | Same |
| Top tree quaternary levels | 2 | 0 | 2 more |
| FORS trees k | 8 | 14 | 6 fewer |
| FORS height a | 15 | 12 | 3 higher |
| FORS quaternary levels fq | 0 | 0 | Same |
| Required zero bits z | 19 | 0 | 19 more |
| Winternitz base w | 16 | 16 | Same |
| WOTS chains l | 32 | 35 | 3 fewer |
| Verification steps per WOTS signature | 136 (fixed T) | ≈267 on average | ≈49% fewer |

| Measure | B-SLH-DSA-128 | SLH-DSA-SHA2-128s | Difference |
| --- | ---: | ---: | --- |
| Signing operations per key Q | 2^34 | 2^64 | Factor of 2^30 lower |
| Public key (bytes) | 32 | 32 | Same |
| Signature (bytes) | 3,692 | 7,856 | 53% smaller |
| SHA-256 calls per verification | 430 | ≈2,100 on average | ≈80% fewer |

The [signature](#signature) and [verification](#verification) formulas give
the B-SLH-DSA-128 counts. See [References](REFERENCES.md) for FIPS 205
(all seven tree heights are 9), the average hash count and Blockstream’s
estimate of average chain steps.

The structural limits above keep the algorithms defined. They give no
security guarantee on their own. For example, with `k = a = h = 1` and
`z = 0`, only two digest bits matter, so one signature verifies for about
a quarter of all messages.

The [test vectors](#test-vectors) use four small test parameter sets solely
to exercise cases such as one layer, four-child FORS nodes and different
Winternitz bases, with no security claim.

### Tree shape

A tree of height H with Q quaternary levels has `L = H − Q` levels above its
2^H leaves. Level t, from 1 to L, groups 4 children when `t ≤ Q` and 2
children otherwise. With

    s(t) = 2·t            for t ≤ Q
    s(t) = Q + t          for t > Q

the ancestor at level t of the leaf at position p is the node `p >> s(t)` of
that level (`s(0) = 0`). The child on the path is in slot
`(p >> s(t − 1)) mod 4` of its parent at a quaternary level, and
`(p >> s(t − 1)) mod 2` at a binary level. The limits on q_j and fq make the
top level of every FORS tree and of every tree of a layer below the top one
binary.

## Hashing

The address `ADRS` identifies the purpose and position of a hash.
The context `ctx` is an application label of up to 255 bytes signed with
the message `M`. After parameter binding, each addressed hash is one SHA-256
call over

    PK.seed′ (16) ∥ ADRS (12) ∥ payload

The prefix is a logical concatenation and may span several input slices.
`PK.seed′` is the bound seed of the key (see "Parameter binding"). `PK.seed`
itself enters only that derivation, the public key and, with deterministic
signing, the randomizer (see [Randomizer](#randomiser)). There is no 64-byte padding block:
FIPS 205 pads so that implementations can precompute a SHA-256 midstate, which
a syscall cannot use.

ADRS, 12 bytes:

| Bytes | Field |
| --- | --- |
| 0 | type |
| 1 | layer |
| 2–6 | index, 40 bits |
| 7 | chain index, or node level |
| 8–11 | chain position, or node index |

With `idx` the h-bit hypertree leaf index taken from the message digest and
`s_j = h_0 + … + h_{j−1}` (`s_0 = 0`):

    g_j    = idx >> s_j                  the WOTS key used at layer j (g_0 is also the FORS instance)
    leaf_j = g_j mod 2^h_j               its position in its tree
    tree_j = g_j >> h_j  (= g_{j+1})     the tree it belongs to

| Type | Use | layer | index | byte 7 | bytes 8–11 | Payload | Output |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | WOTS chain step | j | g_j | chain i | position p of the input value | value (16) | Trunc16 |
| 1 | WOTS public key | j | g_j | | | l chain ends (16·l) | Trunc16 |
| 2 | hypertree node | j | tree_j | level t ≥ 1 | leaf_j >> s(t) | 4 or 2 children (16 each) | Trunc16 |
| 3 | FORS leaf (t = 0) or node (t ≥ 1) | 0 | g_0 | level t | i·2^(a − s(t)) + (x_i >> s(t)) | secret value (16), or 4 or 2 children (16 each) | Trunc16 |
| 5 | WOTS+C digest | j | g_j | | | P_j ∥ counter (4) | first l·lgw bits |
| 6 | message digest | | | | | R (16) ∥ PK.root (16) ∥ 0x00 ∥ len(ctx) (1) ∥ ctx ∥ M ∥ ctr (4) | 256 bits |
| 7 | WOTS secret (signer) | j | g_j | chain i | | SK.seed (16) | Trunc16 |
| 8 | FORS secret (signer) | 0 | g_0 | | i·2^a + leaf position | SK.seed (16) | Trunc16 |
| 9 | parameter binding | | 1 (format number) | | | ENC (13) | Trunc16 = PK.seed′ |

Fields left empty in the table are zero, and type 4 is not used. Type 9 hashes
`PK.seed`, not `PK.seed′`. `x_i` is the a-bit index of FORS tree i.
`s(t)` is taken with the shape of the tree the node
belongs to. Children are concatenated in increasing position.

`P_j` is what the WOTS key of layer j signs:

- `P_0` is 32·k bytes: for each FORS tree i in order, the two children of its
  root, left then right.
- `P_1`, when d = 2, is 32 bytes: the two children of the root of the layer-0
  tree, left then right.

The algorithm skips the type-3 hash at each FORS root. When d = 2, it
also skips the type-2 hash at the root of each layer-0 tree.

### Parameter binding

A key belongs to the parameter set it was generated under. The set enters every
hash through

    PK.seed′ = Trunc16(SHA-256(PK.seed ∥ ADRS(9) ∥ ENC))

ADRS(9) is the type-9 address with index 1, the format number of this
specification, and every other field zero. In hexadecimal:
`09 00 00 00 00 00 01 00 00 00 00 00`.

ENC is 13 bytes. In the order below, each field takes one byte except T,
which takes two.

| Byte | Field |
| --- | --- |
| 0 | d |
| 1 | h_0 |
| 2 | h_1, zero when d = 1 |
| 3 | q_0 |
| 4 | q_1, zero when d = 1 |
| 5 | k |
| 6 | a |
| 7 | fq |
| 8 | z |
| 9 | lgw |
| 10 | l |
| 11–12 | T, big-endian |

The [parameter limits](#parameters) ensure every field fits and every
change in a valid parameter value changes the encoding. For a fixed
`PK.seed`, different encodings give different bound seeds unless the
truncated hashes collide. Distinct bound seeds separate all verification
hash inputs after binding.

Changing the parameters invalidates a signature except in the case of
a preimage of `PK.root` or a collision of the binding inputs
`PK.seed ∥ ADRS(9) ∥ ENC` under the truncated hash. An implementation MAY
compute `PK.seed′` once per key and keep it.

For B-SLH-DSA-128, `ENC` is `02 0d 16 00 02 08 0f 00 13 04 20 00 88`.

## Keys

The public key has the same 32-byte layout as SLH-DSA-SHA2-128s.
The secret key includes its parameters alongside the three seeds.

    Public key    PK.seed (16) ∥ PK.root (16)
    Secret seeds  SK.seed (16) ∥ SK.prf (16) ∥ PK.seed (16)

For each key, `SK.seed`, `SK.prf` and `PK.seed` MUST be independent and
uniformly random. They come from an approved random bit generator or a
key-derivation function with independent outputs per key and per parameter
encoding.

`PK.root` is the root of the single tree at layer d − 1. Compute it with
`PK.seed′` as follows.

1. For each WOTS key `g = 0 … 2^h_{d−1} − 1` at that layer, start chain i
   at `hash(type 7, SK.seed)`.
2. Apply w − 1 steps at positions `0 … w − 2` to each chain.
3. Combine the ends into the WOTS public key, the leaf
   `hash(type 1, the l chain ends)`.
4. Hash the nodes with type 2 up to the root.

## Signature

The 3,692 bytes appear in verification order. The randomizer `R` is a
keyed value that varies the message digest. The message counter `ctr`
and each layer’s WOTS+C counter occupy four bytes apiece.

```
R (16) ∥ ctr (4)
FORS, for i = 0 … k−1:      secret value (16) ∥ for each level t = 1 … a − fq: siblings (16 each)
for layer j = 0 … d−1:      counter (4) ∥ l chain values (16 each)
                            ∥ for each level t = 1 … h_j − q_j: siblings (16 each)
```

A quaternary level carries 3 siblings and a binary level 1: the other children
of the parent node, in increasing position, the child on the path left out.

    size = 20 + 16·k·(1 + a + fq) + Σ_j (4 + 16·l + 16·(h_j + q_j))

## Verification

The verifier reconstructs the root from the signature. Each path supplies
the siblings needed to move from a leaf toward its root.

Input: the parameter set and the public key, taken from the record of the key
(see "Rules that matter for security"), the context `ctx`, the message `M` and
the signature. Reject if the parameter set is invalid, if `ctx` is longer than
255 bytes, or if the signature length is not `size`.

0. `PK.seed′ = Trunc16(SHA-256(PK.seed ∥ ADRS(9) ∥ ENC))`.
1. `digest = SHA-256(PK.seed′ ∥ ADRS(6) ∥ R ∥ PK.root ∥ 0x00 ∥ len(ctx) ∥ ctx ∥ M ∥ ctr)`.
   Read from bit 0: `x_0 … x_{k−1}` (a bits each), `idx` (h bits), then z
   bits. Reject unless the z bits are all zero.
2. FORS. For each tree i: `node = hash(type 3, t = 0, secret value)`. For each
   level `t = 1 … a − fq − 1`: place `node` in its slot among the siblings of
   that level and hash the children (type 3, level t) into the new `node`. At
   the top level `t = a − fq`, do not hash: with `s` the sibling of that level,
   append `node ∥ s` to `P_0` if the slot of `node` is 0, else `s ∥ node`.
3. For each layer j from 0 to d − 1:
   - `c = hash(type 5, P_j ∥ counter)`. Split the first l·lgw bits of `c` into
     l digits `c_i` of lgw bits. Reject unless `Σ_i (w − 1 − c_i) = T`.
   - For each chain i: start from the chain value of the signature and apply
     the chain step for positions `p = c_i … w − 2`.
   - `node = hash(type 1, the l chain ends)`.
   - If j < d − 1: for each level `t = 1 … h_j − q_j − 1`, place `node` in its
     slot among the siblings of that level and hash the children (type 2,
     level t) into the new `node`. At the top level do not hash: with `s` the
     sibling of that level, `P_{j+1} = node ∥ s` if the slot of `node` is 0,
     else `s ∥ node`.
   - If j = d − 1: for each level `t = 1 … h_j − q_j`, place `node` in its slot
     and hash the children (type 2, level t) into the new `node`.
4. Accept if `node = PK.root`.

For a valid B-SLH-DSA-128 signature the count is exactly 430 hash calls.
The general formula is

    2 + k·(a − fq) + Σ_j (T + 2 + h_j − q_j) − (d − 1)

## Signing

The signer finds the first acceptable message digest, then builds the FORS
and hypertree paths in the order they appear in the signature.

Input: the secret key and its parameter set, `ctx` of at most 255 bytes, `M`,
and the 16-byte value `rand` of [Randomizer](#randomiser). `PK.seed′` and `PK.root` are those
of the key.

1. For `outer = 0 … 2^32 − 1`: compute `R` as in [Randomizer](#randomiser). Then for
   `ctr = 0 … 2^32 − 1`, compute the message digest of Verification step 1 and
   stop at the first whose z bits are zero. If no `ctr` works, take the next
   `outer`. If no `outer` works, fail. Read `x_i` and `idx` from that digest.
2. FORS. The secret value of leaf p of tree i is `hash(type 8, SK.seed)` at
   node index `i·2^a + p`. Build each tree up to the two children of its root,
   which form `P_0`. Output the secret value at `x_i` with its siblings.
3. For each layer j: chain i of key `g_j` starts at `hash(type 7, SK.seed)`,
   and the leaves of the tree `tree_j` are computed as for `PK.root`. Find the
   **smallest** counter from 0 whose WOTS+C digest of `P_j` satisfies
   `Σ_i (w − 1 − c_i) = T` as in Verification step 3. Output the counter, the
   chain values at positions `c_i` and the siblings of `leaf_j`. When j < d − 1,
   build `tree_j` up to the two children of its root, which form `P_{j+1}`.

Before it releases the signature, the signer performs the checks of "Signer
integrity".

### Search cost (informative)

`R` is hashed before the message and `ctr` after it. Once the
blocks before `ctr` are absorbed, each attempt of the search costs one SHA-256
compression when `(62 + len(ctx) + len(M)) mod 64 ≤ 51`, and two otherwise.
With a 32-byte `M`, the second case occurs only for `len(ctx) mod 64` from 22
to 33. `R` still randomizes the digest from its first block, as in FIPS 205.
The WOTS+C search costs two compressions per attempt at layer 1, and at
layer 0 when k is odd.

### Counter limits

Both counters and `outer` are four bytes each and stop without wrapping.
With z ≤ 24, the probability of exhausting `ctr` for one `R` is below
2^−369. The signer then changes `R` without revealing a secret.

The WOTS+C search fails the signing operation if no counter in
0 … 2^32 − 1 works.

Let p be the probability that a uniform WOTS+C digest meets the sum. A set
chosen for signing MUST have at least 2^8 valid counters per WOTS key in
expectation (`2^32 · p ≥ 2^8`). Equivalently, the mean number of attempts
without a search limit is `1/p ≤ 2^24`. The actual limit is 2^32 attempts.
For B-SLH-DSA-128 the mean is about 2^17.9. This condition is separate
from parameter validity and the verifier does not check it.

### Randomiser

Hedged signing combines fresh randomness with a secret key to derive `R`.
Deterministic signing uses the public seed in place of fresh randomness.

    R = Trunc16(HMAC-SHA-256(SK.prf, rand (16) ∥ outer (4) ∥ 0x00 ∥ len(ctx) (1) ∥ ctx ∥ M))

- **Hedged signing.** The signer requests 16 fresh bytes for `rand` from an
  approved random bit generator on each call. Repeated messages normally
  give different signatures, but not always. The signer neither stores nor
  releases `rand` and SHOULD use hedged signing by default.
- **Deterministic signing.** `rand = PK.seed`, as in FIPS 205. A signer MAY
  offer it for known-answer tests and for devices without a random source.
  The randomizer input excludes the parameters. Identical seeds, `outer`,
  `ctx` and `M` therefore give the same `R` regardless of parameter encoding.
  Different bound seeds distinguish the message digest inputs and all
  subsequent addressed hash inputs.
- `SK.prf` MUST be protected like `SK.seed`. With deterministic signing,
  `SK.prf` alone predicts the FORS instance and the FORS indices of any
  message, so its holder can choose messages that reuse one FORS instance, and
  the security estimate no longer holds. With hedged signing, a leaked `SK.prf`
  predicts nothing while `rand` stays secret.
- (informative) A random source that fails, even to a constant value, leaves
  hedged signing as strong as deterministic signing.

### Signer integrity

The signer checks both the inputs to each WOTS key and the finished
signature. A fault shared by the signature and `P_j` can leave a signature
that verifies even though a WOTS key signed a second value.

A fault of this kind in the FORS trees or the layer-0 tree enables a forgery
when the same WOTS key signs again. Skipping the smallest valid counter has
the same effect.

For every signature, a signer MUST:

1. compute `P_0` a second time from `SK.seed`, sharing no intermediate value
   with the first computation, and compare the two.
2. when d = 2, compute `P_1` a second time in the same way and compare the two.
3. for each layer j, after the counter search, compute the WOTS+C digest of
   `P_j` again for every counter from 0 to the one found, apart from the
   search, and check that the one found is the first that meets the sum.
   Sign the WOTS key above the compared `P_j` held in the signer’s own buffer;
   read its authentication path from the tree. A fault in the tree after the
   comparison changes only the path, and step 4 withholds the signature.
4. verify the finished signature.
5. if a check fails, return no signature and erase the partial signature and the buffers listed in
   [Clearing secret data](#clearing-secret-data).

The second computations SHOULD split the work differently (other threads,
lanes or order), so that a fault that repeats at the same point does not hit
both. A signer SHOULD report a failed check, since repeated failures point to
faulty hardware.

These rules address one transient fault per signing operation. They do not
address two coordinated faults, persistent faults that corrupt both
computations alike, or side channels.

### Clearing secret data

When releasing a key, the signer MUST overwrite its copies of `SK.seed` and
`SK.prf`. Before each signing operation returns, it MUST overwrite every
buffer it owns that holds any item below. Both rules require writes that
the compiler cannot remove.

- `SK.seed` or `SK.prf`.
- `rand`.
- a WOTS or FORS secret value.
- a WOTS chain value below position w − 1 that the signature does not release.
- an HMAC key block or HMAC internal state.

The signature, public key and top-tree cache are public. A signer owns the
buffers it declares or allocates. It keeps secrets received by value, such
as `rand`, in those buffers.

The SHA-256 compression working variables, including its message schedule and
state copies in the signer’s four-lane code and in the SHA-256 library, are not
erased. Like registers and spilled temporaries, they are outside this rule.
A platform that needs them erased runs signing in threads or a process whose
stacks it clears or discards.

### Rules that matter for security

- The counter of a WOTS key is a deterministic function of the secret key and
  the address. Each WOTS key signs one value only (the children of the FORS
  roots, or of a tree root, all derived from the seed), always under the
  smallest valid counter. A signer that emits two different counters for the
  same WOTS key breaks that key (see [SECURITY.md](SECURITY.md)).
- The signer stores nothing secret beyond the key. Staying under the budget is
  the deployment's responsibility (see [Signature budget](#signature-budget)).
- The trees of the top layer depend on the key only and may be cached. The
  cache holds public values.
- A public key belongs to the parameter set it was generated under, and
  `PK.seed′` binds that set into every hash.
  - Verification rejects signatures under changed parameters. A forgery
    requires a preimage of `PK.root` unless the truncated hashes of the
    binding inputs `PK.seed ∥ ADRS(9) ∥ ENC` collide.
  - A deployment SHOULD record the parameters with the key in an account
    or certificate and reject requests inconsistent with that record.
  - A verifier MAY keep `PK.seed′` in place of `PK.seed` after deriving it
    from the recorded public seed and parameters. It MUST use only that
    derivation as the source of `PK.seed′`, excluding values supplied by
    the signature presenter.

### Signature budget

The budget Q is 2^34 signing operations per key, about 17.2 billion. That
corresponds to roughly 136 operations per second for four years. At 10 per
second the budget lasts about 54 years, and at 100 per second about 5.4 years.

The security estimate applies through Q. A deployment MUST retire the key
before its count or upper bound reaches Q.

Count each randomizer `R` computed with the key’s `SK.prf` in
[Signing](#signing), step 1. Each new `outer` counts separately, even in a
single call. The count spans every device, process and key copy and continues
across copies and restores.

- Count returned signatures, unpublished signatures, tests and repeated
  requests, whether hedged or deterministic.
- Count each computed `R` even if an integrity check, cancellation or crash
  stops the operation.
- Exclude verification, key generation and requests rejected before step 1,
  such as a context longer than 255 bytes.

If an exact count is unavailable, the deployment MUST count an upper bound.
It can reserve a unit durably before computing each `R` and charge unused
reservations even after a crash. Alternatively, it can sum each holder’s
maximum rate of computing `R` times the duration of that holder’s access.

## Security

The estimates use the SPHINCS+ convention of one query per evaluation
of a scheme hash function. A random oracle is an ideal function that
assigns an independent uniform output to each new input and repeats that
output for the same input.

One query here costs one SHA-256 call. For SLH-DSA-SHA2-128s, a query to
the message hash `H_msg` costs two SHA-256 calls and a query to a tweakable
hash (a hash distinguished by its address) costs one. See
[Security analysis](SECURITY.md) for the assumptions behind these estimates.

### Probability of reusing revealed leaves

For one key, draw a FORS instance and its k leaf indices independently
and uniformly q times. The FORS+C event occurs when a digest meets the
zero-bit condition and every selected leaf was revealed for its instance.
For an independent uniform digest, the probability of this event,
averaged over the q draws, is

    ε(q) = 2^−z · Σ_{g ≥ 1} Bin(g; q, 2^−h) · (1 − (1 − 2^−a)^g)^k

Here `Bin(g; q, 2^−h)` is the probability that g of the q draws select one
given FORS instance. The estimate uses the full budget Q for q, even though
a counted operation need not reveal new indices.

### Estimated work at the budget

A generic preimage search seeks an input that hashes to a given output.
Adding its per-query probability of 2^−128 to ε(Q) gives the work estimate
`−log2(2^−128 + ε(Q))` in bits.

| Estimate at each scheme’s budget | B-SLH-DSA-128 | SLH-DSA-SHA2-128s |
| --- | ---: | ---: |
| Signing operations per key | 2^34 (about 17.2 billion) | 2^64 (about 18 billion billion) |
| Average ε(Q) | ≈2^−130.79 | ≈2^−133.75 |
| Work (bits) | ≈127.81 | ≈127.97 |

The estimates from `scripts/params.py` decline gradually beyond the budget.
For B-SLH-DSA-128 the estimate is 126.41 bits at twice Q and 122.51 bits
at four times Q. For SLH-DSA-SHA2-128s it is 125.56 bits at 2^65 signatures
(about 37 billion billion).

## Test vectors

`vectors/vectors.jsonl` contains five deterministic signatures, one JSON
object per line. The four small test parameter sets come first, followed by
B-SLH-DSA-128.

Each object records the following fields.

- Tree parameters — `tree_heights` and `tree_quat`, each with d entries.
- FORS parameters — `fors_trees`, `fors_height`, `fors_quat` and `zero_bits`.
- WOTS parameters — `wots_bits`, `wots_chains` and `wots_steps`.
- Hexadecimal strings — `pk`, `ctx`, `msg` and `sig`.
- Verification hash count — `hash_calls`.

Every vector uses the same inputs.

    SK.seed = 01…01   (16 bytes)
    SK.prf  = 02…02   (16 bytes)
    PK.seed = 03…03   (16 bytes)
    ctx     = fv-test (ASCII)
    M       = 00 01 … 1f
    rand    = PK.seed

Generate the file with the signer.

    cargo run --release -p b-slh-dsa-128-sign --example vectors > vectors/vectors.jsonl

Check it with the independent verifier written from this specification.

    python3 -I scripts/ref_verify.py vectors/vectors.jsonl

The verifier accepts each vector with the stated hash count. It rejects
the following changes.

- One bit flipped per 16-byte block and per signature field.
- Changes to the public key, context, message or signature length.
- Each scalar parameter and each entry of h and q moved by one, keeping
  the layer count fixed.

## Solana program (informative)

The program in `program/` verifies one B-SLH-DSA-128 signature per
instruction. The message is exactly 32 bytes. With no accounts, the
instruction carries the signature inline.

    len(ctx) (1) ∥ ctx ∥ public key (32) ∥ message (32) ∥ signature

With one account, the account data is the signature. The instruction ends
after the message.

    len(ctx) (1) ∥ ctx ∥ public key (32) ∥ message (32)

Instruction data shorter than `65 + len(ctx)` bytes is invalid. A signature
that fails verification causes the instruction to fail with custom error 1.
