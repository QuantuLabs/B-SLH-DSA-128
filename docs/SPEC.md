# B-SLH-DSA-128 — specification draft v0.2

Status: design draft, unaudited. The byte layouts below are the ones the
reference crates implement; they can still change before a first release. Not
a NIST parameter set.

B-SLH-DSA-128 keeps the structure of SLH-DSA-SHA2-128s (FIPS 205): a hypertree
of one-time WOTS keys certifying a few-time FORS key that signs the message
digest, with SHA-256 as the only primitive and 16-byte hash values. Five things
change, all to reduce the number and the size of the SHA-256 calls the verifier
makes:

1. **Capped signature count.** The hypertree has 1 or 2 layers instead of 7.
   The 128-bit level holds up to a stated number of signatures per key instead
   of 2^64.
2. **WOTS+C** (SPHINCS+C, ePrint 2022/778). No checksum chains. The signer
   grinds a counter until the digit sum hits a fixed target, chosen so the
   verifier walks few chain steps. Verification cost is constant.
3. **FORS+C** (same paper, generalised). The signer grinds a counter until `z`
   digest bits are zero, which replaces part of the few-time security by a
   proof of work and removes FORS trees from the signature.
4. **Compact hash inputs and mixed-arity trees.** Hash inputs carry no padding
   block and a 12-byte address. The lower levels of a Merkle tree may group
   four children instead of two: on Solana a hash call costs 85 units plus half
   a unit per byte, so one wide call is cheaper than two narrow ones, at the
   price of 16 more signature bytes.
5. **Folded tree tops.** The roots of the FORS trees, the FORS public key and
   the roots of the lower hypertree layer are never computed. The WOTS key
   above signs the children of those roots directly.

## Notation

`n = 16` bytes per hash value. Integers are big-endian. `Trunc16` keeps the
first 16 bytes. Bit strings are read most significant bit first: bit 0 of a
byte string is the top bit of its first byte.

## Parameters

| Symbol | Meaning | Limits |
| --- | --- | --- |
| d | hypertree layers | 1 or 2 |
| h_0 … h_{d−1} | height of the trees of each layer, layer 0 at the bottom | 1 ≤ h_j ≤ 32, h = Σ h_j ≤ 40 |
| q_0 … q_{d−1} | quaternary levels at the bottom of the trees of each layer | 2·q_j ≤ h_j − 1 for j < d − 1, 2·q_{d−1} ≤ h_{d−1} |
| k, a | FORS trees in the signature, height of each | 1 ≤ k ≤ 16, a ≥ 1, k·2^a ≤ 2^32 |
| fq | quaternary levels at the bottom of each FORS tree | 2·fq ≤ a − 1 |
| z | digest bits that must be zero | z ≤ 24, k·a + h + z ≤ 256 |
| lgw, l | log2 of the Winternitz base w, number of chains | lgw 1 to 8, 128 ≤ l·lgw ≤ 256, l ≤ 128 |
| T | chain steps the verifier walks per WOTS signature | 0 < T < l·(w − 1) |

`w = 2^lgw`.

### Candidate parameter sets

| | h_j | q_j | FORS k, a, fq, z | WOTS w, l, T | Signature | Verifier hash calls | 128 bits held up to |
| --- | --- | --- | --- | --- | --- | --- | --- |
| B24_A | 21 | 0 | 6, 21, 2, 24 | 4, 64, 51 | 3,688 B | 189 | 2^24 signatures |
| B32_D1 | 25 | 0 | 7, 22, 0, 24 | 8, 43, 76 | 3,688 B | 258 | 2^32 |
| B32_A | 16, 21 | 0, 1 | 5, 20, 0, 24 | 8, 43, 84 | 3,692 B | 308 | 2^32 |
| B32_F | 11, 24 | 0, 10 | 8, 14, 0, 20 | 16, 32, 136 | 3,692 B | 413 | 2^32 |
| B32_37 | 12, 21 | 0, 4 | 8, 15, 0, 18 | 16, 32, 128 | 3,692 B | 409 | 2^32 |
| B32_35 | 12, 22 | 0, 0 | 7, 16, 0, 20 | 16, 32, 128 | 3,500 B | 406 | 2^32 |
| B32_33 | 12, 22 | 0, 4 | 6, 18, 0, 22 | 32, 26, 201 | 3,292 B | 544 | 2^32 |
| B32_31 | 13, 21 | 0, 0 | 6, 18, 0, 22 | 64, 22, 346 | 3,100 B | 838 | 2^32 |
| B34_37A | 12, 23 | 0, 2 | 8, 15, 0, 18 | 16, 32, 128 | 3,692 B | 413 | 2^34 |
| B34_37B | 12, 23 | 0, 2 | 8, 15, 0, 18 | 16, 32, 136 | 3,692 B | 429 | 2^34 |
| B34_37C | 13, 22 | 0, 2 | 8, 15, 0, 18 | 16, 32, 136 | 3,692 B | 429 | 2^34 |
| B34_37D | 13, 23 | 0, 9 | 8, 14, 0, 21 | 16, 32, 125 | 3,692 B | 393 | 2^34 |
| B34_37E | 13, 23 | 4, 11 | 6, 18, 0, 22 | 16, 32, 121 | 3,692 B | 375 | 2^34 |
| B34_35 | 14, 22 | 0, 3 | 6, 18, 0, 22 | 16, 32, 132 | 3,500 B | 409 | 2^34 |
| B34_35B | 13, 24 | 0, 2 | 6, 18, 0, 20 | 16, 32, 132 | 3,500 B | 411 | 2^34 |
| B34_33 | 13, 23 | 0, 2 | 6, 18, 0, 22 | 32, 26, 208 | 3,292 B | 562 | 2^34 |
| B34_32 | 12, 23 | 0, 0 | 7, 16, 0, 23 | 64, 22, 333 | 3,196 B | 817 | 2^34 |
| SLH-DSA-SHA2-128s | 7 layers of 9 | 0 | 14, 12, 0, 0 | 16, 35, ~267 on average | 7,856 B | ~2,100 | 2^64 |

The verifier is generic over the parameters. The sets differ in what the
signer pays: `B32_D1` has the cheapest verification and the slowest signing and
key generation, `B32_F` signs fastest. `tools/params.py` searches the space.

### Tree shape

A tree of height H with Q quaternary levels has `L = H − Q` levels above its
2^H leaves. Level t, from 1 to L, groups 4 children when `t ≤ Q` and 2 children
otherwise. With

    s(t) = 2·t            for t ≤ Q
    s(t) = Q + t          for t > Q

the ancestor at level t of the leaf at position p is the node `p >> s(t)` of
that level (`s(0) = 0`), and the child on the path is in slot
`(p >> s(t − 1)) mod 4` (quaternary level) or `(p >> s(t − 1)) mod 2` (binary
level) of its parent. The top level of every FORS tree and of every tree of a
layer below the top one is binary.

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
| 2 | hypertree node | j | tree_j | level t ≥ 1 | leaf_j >> s(t) | 4 or 2 children (16 each) | Trunc16 |
| 3 | FORS leaf (t = 0) or node (t ≥ 1) | 0 | g_0 | level t | i·2^(a − s(t)) + (x_i >> s(t)) | secret value (16), or 4 or 2 children (16 each) | Trunc16 |
| 5 | WOTS+C digest | j | g_j | | | P_j ∥ counter (4) | first l·lgw bits |
| 6 | message digest | | | | | R (16) ∥ PK.root (16) ∥ 0x00 ∥ len(ctx) (1) ∥ ctx ∥ M ∥ ctr (4) | 256 bits |
| 7 | WOTS secret (signer) | j | g_j | chain i | | SK.seed (16) | Trunc16 |
| 8 | FORS secret (signer) | 0 | g_0 | | i·2^a + leaf position | SK.seed (16) | Trunc16 |

Type 4 is not used. `x_i` is the a-bit index of FORS tree i. The context `ctx`
is at most 255 bytes. `s(t)` is taken with the shape of the tree the node
belongs to.

`P_j` is what the WOTS key of layer j signs:

- `P_0` is 32·k bytes: for each FORS tree i in order, the two children of its
  root, left then right.
- `P_1`, when d = 2, is 32 bytes: the two children of the root of the layer-0
  tree, left then right.

Hash type 3 is never called at the top level of a FORS tree, nor type 2 at the
top level of a layer-0 tree when d = 2.

## Keys

Public key: `PK.seed (16) ∥ PK.root (16)`, 32 bytes, as SLH-DSA-128.
Secret key: `SK.seed (16) ∥ SK.prf (16) ∥ PK.seed (16)`. `PK.root` is the root
of the single tree of layer d − 1.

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

Input: parameters, public key, `ctx`, `M`, signature. Reject if the signature
length is not `size` or `ctx` is longer than 255 bytes.

1. `digest = SHA-256(PK.seed ∥ ADRS(6) ∥ R ∥ PK.root ∥ 0x00 ∥ len(ctx) ∥ ctx ∥ M ∥ ctr)`.
   Read from bit 0: `x_0 … x_{k−1}` (a bits each), `idx` (h bits), then z bits.
   Reject unless the z bits are all zero.
2. FORS. For each tree i: `node = hash(type 3, t = 0, secret value)`. For each
   level `t = 1 … a − fq − 1`: place `node` in its slot among the siblings of
   that level and hash the children (type 3, level t) into the new `node`. At
   the top level `t = a − fq`, do not hash: with `s` the sibling of that level,
   append `node ∥ s` to `P_0` if the slot of `node` is 0, else `s ∥ node`.
3. For each layer j from 0 to d − 1:
   - `c = hash(type 5, P_j ∥ counter)`; split the first l·lgw bits into l
     digits `c_i` of lgw bits. Reject unless `Σ_i (w − 1 − c_i) = T`.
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

    1 + k·(a − fq) + Σ_j (T + 2 + h_j − q_j) − (d − 1)

hash calls for every valid signature.

## Signing

1. For `outer = 0, 1, …`:
   `R = Trunc16(HMAC-SHA-256(SK.prf, rand (16) ∥ outer (4) ∥ 0x00 ∥ len(ctx) ∥ ctx ∥ M))`,
   then for `ctr = 0 … 2^32 − 1`, stop at the first message digest whose z bits
   are zero. If no `ctr` works, take the next `outer`. `rand` is `PK.seed`
   (deterministic signing) or 16 fresh random bytes.
2. FORS: the secret value of leaf `p` of tree i is `hash(type 8, SK.seed)` at
   node index `i·2^a + p`; build each tree up to the two children of its root
   and output the secret value at `x_i` with its siblings.
3. For each layer j: chain i of key `g_j` starts at `hash(type 7, SK.seed)` and
   ends after w − 1 steps; the leaf is `hash(type 1, chain ends)`. Build the
   tree `tree_j`. Find the **smallest** counter, from 0, whose WOTS+C digest of
   `P_j` meets the sum, output it with the chain values at positions `c_i` and
   the siblings of `leaf_j`.

`R` is hashed before the message and `ctr` after it. The search over `ctr`
costs one SHA-256 compression per attempt once the blocks before `ctr` are
absorbed, whatever the length of the message, and `R` still randomises the
digest from its first block, as in FIPS 205.

Both counters are 4 bytes and never wrap. With z ≤ 24 the search over `ctr`
fails for one `R` with probability below 2^−369, and the signer then changes
`R`, which opens no secret. The WOTS+C counter has no such escape: a signer
that finds no counter in 0 … 2^32 − 1 fails. A parameter set must leave that
failure negligible: the expected number of valid counters per key, 2^32 divided
by the grinding cost, must be at least 2^8, which bounds the grinding of a set
at 2^24.

Rules that matter for security:

- The counter of a WOTS key is a deterministic function of the secret key and
  the address: each WOTS key signs one value only (the children of the FORS
  roots, or of a tree root, all derived from the seed), always under the
  smallest valid counter. A signer that emits two different counters for the
  same WOTS key breaks that key (see [SECURITY.md](SECURITY.md)).
- The signer counts nothing and stores nothing secret beyond the key. Staying
  under the signature cap is the deployment's responsibility.
- The trees of the top layer depend on the key only and may be cached. The
  cache holds public values.
- A public key belongs to one parameter set. The verifier takes the set from
  the place it takes the key from (an account, a certificate), never from the
  signature or from the party presenting it: two sets that differ only in
  their FORS parameters accept the same key, and the weaker one would decide
  the security.
