# B-SLH-DSA-128 — specification v0.3

B-SLH-DSA-128 is a hash-based signature scheme derived from SLH-DSA-SHA2-128s
(FIPS 205). SHA-256 is its only primitive. Hash values are 16 bytes, the public
key 32 bytes and the signature 3,692 bytes. The scheme is built for
verification onchain, where a SHA-256 call is cheap and the number and size of
the calls decide the cost. It is not a NIST parameter set: its keys and
signatures are not those of FIPS 205.

## Overview

The scheme keeps the structure of SLH-DSA. A hypertree of one-time WOTS keys
certifies a few-time FORS key, and the FORS key signs a digest of the message.
Five changes reduce the number and the size of the SHA-256 calls of a
verification:

1. **Signature budget.** Security is stated up to a budget of signing
   operations per key (see "Signature budget") instead of 2^64 signatures
   (about 18 billion billion). The budget is 2^34 (about 17.2 billion) or
   2^32 (about 4.3 billion). The hypertree has 1 or 2 layers instead of 7.
2. **WOTS+C** (SPHINCS+C, ePrint 2022/778). There are no checksum chains. The
   signer searches for a counter that leaves T chain steps for the verifier.
   The digest digits sum to l·(w − 1) − T, or 344 for both named sets. Every
   accepting verification for a given set makes the same number of hash calls.
3. **FORS+C** (same paper, generalised). The signer searches a counter until z
   bits of the message digest are zero. This proof of work replaces part of the
   few-time security and removes FORS trees from the signature.
4. **Compact hash inputs and mixed-arity trees.** A hash input carries a
   12-byte address and no padding block. The lower levels of a Merkle tree may
   group four children instead of two. On Solana a hash call costs 85 compute
   units plus `max(10, ⌊bytes/2⌋)` per input slice. One call over four children
   costs less than two calls over two, for 16 more signature bytes per level.
5. **Folded tree tops.** The roots of the FORS trees and of the lower
   hypertree layer are never computed. The WOTS key above signs the two
   children of each of those roots.

Every hash input also starts with a seed derived from the public seed and from
every parameter of the set, so that a key and its signatures belong to one
parameter set.

Up to its budget of signing operations per key (2^34, about 17.2 billion, for
B34_37C; 2^32, about 4.3 billion, for B32_37), counted as in "Signature
budget", B-SLH-DSA-128 targets NIST security category 1, like
SLH-DSA-SHA2-128s. The best known attack needs about 2^127.8 hash-oracle
queries, against about 2^127.97 for SLH-DSA-SHA2-128s at 2^64 signatures
(about 18 billion billion). Both figures count one query per evaluation of a
hash function of the scheme, as the SPHINCS+ analysis does: here a query is
one SHA-256 call; for SLH-DSA it is one evaluation of the message hash H_msg
(two SHA-256 calls) or of a tweakable hash (one). This is a heuristic
estimate, not a proved bound. [SECURITY.md](SECURITY.md) gives the analysis.

## Conventions

The key words MUST, MUST NOT, SHOULD, SHOULD NOT and MAY are to be interpreted
as described in RFC 2119 and RFC 8174 when, and only when, they appear in
capitals.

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

| | B34_37C | B32_37 | SLH-DSA-SHA2-128s, for comparison |
| --- | --- | --- | --- |
| d | 2 | 2 | 7 |
| h_j | 13, 22 | 12, 21 | 9 each |
| q_j | 0, 2 | 0, 4 | 0 |
| k, a, fq | 8, 15, 0 | 8, 15, 0 | 14, 12, 0 |
| z | 19 | 19 | 0 |
| w, l, T | 16, 32, 136 | 16, 32, 136 | 16, 35, about 267 on average |
| Budget Q, signing operations per key | 2^34, about 17.2 billion | 2^32, about 4.3 billion | 2^64, about 18 billion billion |
| Public key | 32 B | 32 B | 32 B |
| Signature | 3,692 B | 3,692 B | 7,856 B |
| Verifier hash calls | 430 | 426 | about 2,100 |
| FORS+C or FORS average ε(Q), approximate | 2^−130.79 | 2^−130.79 | 2^−133.75 |

B34_37C is the base set. B32_37 has a budget four times smaller and a top tree
half the size, so its key generation does about half the work.

Any valid parameter set is an instance of the scheme, and a verifier is generic
over them. Validity is structural: the limits keep every computation defined
and say nothing about security. A valid set can be weak: with k = a = h = 1
and z = 0 the digest contributes two bits, and one signature verifies for
about a quarter of all messages. Security is claimed only for the two sets
above, which are the only sets the Solana program accepts. The test vectors
also cover four small sets with no security, which exercise the shapes the two
sets do not have: one layer, quaternary FORS levels and other Winternitz bases.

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

After parameter binding, each hash is one SHA-256 call over

    PK.seed′ (16) ∥ ADRS (12) ∥ payload

The prefix is a logical concatenation and may span several input slices.
`PK.seed′` is the bound seed of the key (see "Parameter binding"). `PK.seed`
itself enters only that derivation, the public key and, with deterministic
signing, the randomiser (see "Randomiser"). There is no 64-byte padding block:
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
`PK.seed`, not `PK.seed′`. `x_i` is the a-bit index of FORS tree i. The context
`ctx` is at most 255 bytes. `s(t)` is taken with the shape of the tree the node
belongs to. Children are concatenated in increasing position.

`P_j` is what the WOTS key of layer j signs:

- `P_0` is 32·k bytes: for each FORS tree i in order, the two children of its
  root, left then right.
- `P_1`, when d = 2, is 32 bytes: the two children of the root of the layer-0
  tree, left then right.

Hash type 3 is never called at the top level of a FORS tree, nor type 2 at the
top level of a layer-0 tree when d = 2.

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

- Under the limits of "Parameters", every field fits its bytes, and two valid
  parameter sets that differ in any field have different encodings.
- For the same `PK.seed` under two distinct valid sets, the bound seeds differ
  unless the binding inputs collide under the truncated hash. When the bound
  seeds differ, the two sets share no verification hash input.
- A signature valid under one set is not valid under another, except with the
  probability of a preimage of `PK.root` or of a collision of the two sets'
  inputs `PK.seed ∥ ADRS(9) ∥ ENC` under the truncated hash.
- An implementation MAY compute `PK.seed′` once per key and keep it.

For B34_37C, ENC is `02 0d 16 00 02 08 0f 00 13 04 20 00 88`. For B32_37 it is
`02 0c 15 00 04 08 0f 00 13 04 20 00 88`.

## Keys

Public key: `PK.seed (16) ∥ PK.root (16)`, 32 bytes, as SLH-DSA-128. Secret
key: `SK.seed (16) ∥ SK.prf (16) ∥ PK.seed (16)`, plus the parameter set.

- `SK.seed`, `SK.prf` and `PK.seed` MUST be independent and uniformly random
  for every key. They come either from an approved random bit generator or
  from a key-derivation function whose outputs are independent per key and per
  set.
- `PK.root` is the root of the single tree of layer d − 1, computed with the
  `PK.seed′` of the set. Its leaves are the WOTS public keys of keys
  `g = 0 … 2^h_{d−1} − 1` of layer d − 1: chain i of key g starts at
  `hash(type 7, SK.seed)` and ends after w − 1 chain steps, at positions
  `0 … w − 2`, and the leaf is `hash(type 1, the l chain ends)`. Its nodes are
  type-2 hashes.
- Even with the same three seeds, each set derives its own `PK.seed′` as in
  "Parameter binding". Deterministic signing gives the same `R` for the same
  `outer`, `ctx` and `M` under both sets (see "Randomiser").

## Signature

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

The verifier makes exactly

    2 + k·(a − fq) + Σ_j (T + 2 + h_j − q_j) − (d − 1)

hash calls for every valid signature.

## Signing

Input: the secret key and its parameter set, `ctx` of at most 255 bytes, `M`,
and the 16-byte value `rand` of "Randomiser". `PK.seed′` and `PK.root` are those
of the key.

1. For `outer = 0 … 2^32 − 1`: compute `R` as in "Randomiser". Then for
   `ctr = 0 … 2^32 − 1`, compute the message digest of Verification step 1 and
   stop at the first whose z bits are zero. If no `ctr` works, take the next
   `outer`; if no `outer` works, fail. Read `x_i` and `idx` from that digest.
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

(informative) `R` is hashed before the message and `ctr` after it. Once the
blocks before `ctr` are absorbed, each attempt of the search costs one SHA-256
compression when `(62 + len(ctx) + len(M)) mod 64 ≤ 51`, and two otherwise.
With a 32-byte `M`, the second case occurs only for `len(ctx) mod 64` from 22
to 33. `R` still randomises the digest from its first block, as in FIPS 205.
The WOTS+C search costs two compressions per attempt at layer 1, and at
layer 0 when k is odd.

Both counters and `outer` are 4 bytes and never wrap. With z ≤ 24 the search
over `ctr` fails for one `R` with probability below 2^−369; the signer then
changes `R`, which opens no secret. The WOTS+C counter has no such escape: a
signer that finds no counter in 0 … 2^32 − 1 fails.

Let p be the probability that a uniform WOTS+C digest meets the sum. A set
chosen for signing MUST have at least 2^8 valid counters per WOTS key in
expectation (`2^32 · p ≥ 2^8`). Equivalently, the mean number of attempts
without a search limit is `1/p ≤ 2^24`. The actual limit is 2^32 attempts.
For both named sets the mean is about 2^17.9. This condition is separate
from parameter validity and the verifier does not check it.

### Randomiser

    R = Trunc16(HMAC-SHA-256(SK.prf, rand (16) ∥ outer (4) ∥ 0x00 ∥ len(ctx) (1) ∥ ctx ∥ M))

- **Hedged signing.** The signer requests 16 fresh bytes for `rand` from an
  approved random bit generator on each call. Repeated messages normally
  give different signatures, but not always. The signer never
  stores or releases `rand` and SHOULD sign hedged by default.
- **Deterministic signing.** `rand = PK.seed`, as in FIPS 205. A signer MAY
  offer it for known-answer tests and for devices without a random source.
  The randomiser input contains no parameter of the set. With the same three
  seeds, `outer`, `ctx` and `M`, two sets therefore give the same `R`. When
  their bound seeds differ, the `PK.seed′` prefix distinguishes the message
  digest inputs and all subsequent hash inputs.
- `SK.prf` MUST be protected like `SK.seed`. With deterministic signing,
  `SK.prf` alone predicts the FORS instance and the FORS indices of any
  message, so its holder can choose messages that reuse one FORS instance, and
  the security estimate no longer holds. With hedged signing, a leaked `SK.prf`
  predicts nothing while `rand` stays secret.
- (informative) A random source that fails, even to a constant value, leaves
  hedged signing as strong as deterministic signing.

### Signer integrity

The final verification of a signature does not detect a fault in a value that
both the signature and a signed value `P_j` derive from: the signature stays
consistent and verifies, while a WOTS key has signed a second value. Such a
fault in the FORS trees or the layer-0 tree, or a counter search that skips the
smallest valid counter, enables a forgery as soon as the same WOTS key signs
again.

For every signature, a signer MUST:

1. compute `P_0` a second time from `SK.seed`, sharing no intermediate value
   with the first computation, and compare the two;
2. when d = 2, compute `P_1` a second time in the same way and compare the two;
3. for each layer j, after the counter search, compute the WOTS+C digest of
   `P_j` again for every counter from 0 to the one found, apart from the
   search, and check that the one found is the first that meets the sum;
4. verify the finished signature;
5. if a check fails, return no signature and erase the partial signature and
   every intermediate value.

The second computations SHOULD split the work differently (other threads,
lanes or order), so that a fault that repeats at the same point does not hit
both. A signer SHOULD report a failed check, since repeated failures point to
faulty hardware.

These rules address one transient fault per signing operation. They do not
address two coordinated faults, persistent faults that corrupt both
computations alike, or side channels.

A signer MUST overwrite, with writes that the compiler cannot remove, every
buffer it owns that holds any of the following, before the signing operation
returns, and its copies of `SK.seed` and `SK.prf` when it releases the key:

- `SK.seed` or `SK.prf`;
- `rand`;
- a WOTS or FORS secret value;
- a WOTS chain value below position w − 1 that the signature does not release;
- an HMAC key block or HMAC internal state.

The signature, the public key and the top-tree cache are public. The buffers
a signer owns are those it declares or allocates; a secret it receives by
value, such as `rand`, it keeps in one of them. Copies that the compiler makes
in registers or in stack frames, such as the by-value arguments themselves,
returned values and spilled temporaries, are outside this rule, since a
language such as Rust cannot erase them; a platform that needs them erased
clears them after signing.

### Rules that matter for security

- The counter of a WOTS key is a deterministic function of the secret key and
  the address. Each WOTS key signs one value only (the children of the FORS
  roots, or of a tree root, all derived from the seed), always under the
  smallest valid counter. A signer that emits two different counters for the
  same WOTS key breaks that key (see [SECURITY.md](SECURITY.md)).
- The signer stores nothing secret beyond the key. Staying under the budget is
  the deployment's responsibility; see "Signature budget".
- The trees of the top layer depend on the key only and may be cached. The
  cache holds public values.
- A public key belongs to the parameter set it was generated under, and
  `PK.seed′` binds that set into every hash.
  - Under any other set, the key's signatures are rejected, and a forgery
    needs a preimage of `PK.root`, unless the two sets' inputs
    `PK.seed ∥ ADRS(9) ∥ ENC` collide under the truncated hash.
  - A deployment SHOULD record the set with the key (an account, a
    certificate) and reject a request whose set differs from the record.
  - A verifier MAY keep `PK.seed′` in place of `PK.seed`, once it has derived
    it from a recorded (`PK.seed`, set) pair. It MUST NOT take `PK.seed′` from
    the party that presents a signature.

### Signature budget

Each parameter set has a budget Q: 2^34 (about 17.2 billion) for B34_37C and
2^32 (about 4.3 billion) for B32_37. The security statement holds while the
number of signing operations of a key stays at or below Q.

- The count is the number of randomisers `R` computed with the key's `SK.prf`
  (Signing, step 1). It covers every device, process and copy holding the key.
  Each new `outer` in the same call counts separately. Restoring or copying
  a key does not reset the count.
- Every computed `R` counts, whatever follows:
  - a returned signature;
  - a repeat of an earlier request (same message, hedged or deterministic);
  - a signature never published;
  - an operation stopped by "Signer integrity", cancelled or crashed;
  - a test signature made with the key.
- Not counted: verifications, key generation, and requests rejected before
  step 1 (a context longer than 255 bytes).
- A deployment that cannot count exactly MUST count an upper bound. It can
  reserve a unit durably before each computation of `R` and charge unused
  reservations even after a crash. It can also sum, over all holders, each
  holder's maximum rate of computing `R` times the time it holds the key.
- A key MUST be retired before its count, or its bound, reaches Q.

(informative) At 10 signing operations per second a key reaches 2^32 (about
4.3 billion) in 13.6 years and 2^34 (about 17.2 billion) in 54 years. At 100
per second it takes 1.4 and 5.4 years.

## Security

The statement of the Overview rests on the following estimate. It is
heuristic, as for SLH-DSA, and [SECURITY.md](SECURITY.md) gives the analysis.

- For one key, draw a FORS instance and its k leaf indices independently
  and uniformly q times. The FORS+C event occurs when a digest meets the
  zero-bit condition and every selected leaf was revealed for its instance.
  For an independent uniform digest, the probability of this event,
  averaged over the q draws, is

      ε(q) = 2^−z · Σ_{g ≥ 1} Bin(g; q, 2^−h) · (1 − (1 − 2^−a)^g)^k

  where `Bin(g; q, 2^−h)` is the probability that g of the q draws select one
  given FORS instance. The estimate uses the full budget Q for q, even though
  a counted operation need not reveal new indices. ε(Q) is about 2^−130.79
  for both sets and about 2^−133.75 for SLH-DSA-SHA2-128s at 2^64 signatures
  (about 18 billion billion).
- Both figures of the Overview add the 2^−128 chance per query of a generic
  preimage to ε. `−log2(2^−128 + ε(Q))` is about 127.81 for both sets and
  about 127.97 for SLH-DSA-SHA2-128s.
- Beyond the budget the estimate falls gradually: 126.41 at twice the budget
  and 122.51 at four times the budget, for both sets. SLH-DSA-SHA2-128s falls
  to 125.56 at 2^65 signatures (about 37 billion billion).
- `scripts/params.py` computes these figures.

## Test vectors

`vectors/vectors.jsonl` holds one deterministic signature per line, as JSON:
the parameters (`tree_heights` and `tree_quat` with d entries, `fors_trees`,
`fors_height`, `fors_quat`, `zero_bits`, `wots_bits`, `wots_chains`,
`wots_steps`), the hex strings `pk`, `ctx`, `msg` and `sig`, and `hash_calls`,
the count of "Verification". Every line uses `SK.seed = 01…01`,
`SK.prf = 02…02`, `PK.seed = 03…03` (16 bytes each), `ctx` = the ASCII bytes
`fv-test`, `M = 00 01 … 1f` and deterministic signing (`rand = PK.seed`). The
lines cover four small sets for tests, then B34_37C and B32_37.

The file is produced by

    cargo run --release -p slh-dsa-fv-sign --example vectors > vectors/vectors.jsonl

and checked by an independent verifier written from this specification:

    python3 -I scripts/ref_verify.py vectors/vectors.jsonl

which accepts every vector with the stated number of hash calls and rejects
changed inputs (one bit flipped per 16-byte block and per signature field,
changes to the public key, context, message and signature length, and each
scalar parameter and each entry of h and q moved by one, at a fixed layer count).

## Solana program (informative)

`program/` verifies one signature per instruction. Instruction data:

    set (1) ∥ len(ctx) (1) ∥ ctx ∥ public key (32) ∥ message (32) ∥ signature

Set byte 0 selects B34_37C and 1 selects B32_37. Another set byte, or
instruction data shorter than its 66 bytes plus the context, is invalid
instruction data. A signature that does not verify fails the instruction with
custom error 1. With one account, the signature is that account's data and the
instruction data ends after the message. The program takes the set from the
instruction, so a deployment that records keys checks the set byte against its
record.
