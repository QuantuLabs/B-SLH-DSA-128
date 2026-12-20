# Security of B-SLH-DSA-128

This document states what B-SLH-DSA-128 claims, the analysis behind the claim, the protections of the
signer, the assurance of the implementation, and what is not claimed. [SPEC.md](SPEC.md) is normative.
Figures labelled "computed" come from `scripts/params.py` unless another method is named; "measured" figures
name the command that reproduces them.

## 1. Security goal and claim

The goal is existential unforgeability under chosen-message attack (EUF-CMA) for each key, while the
key's signing operations stay within the budget of its parameter set. The claim is that of
[SPEC](SPEC.md#overview):

> Up to its budget of signing operations per key (2^34, about 17.2 billion, for B34_37C; 2^32, about 4.3
> billion, for B32_37), counted as in "Signature budget", B-SLH-DSA-128 targets NIST security category 1,
> like SLH-DSA-SHA2-128s. The best known attack needs about 2^127.8 hash-oracle queries, against about
> 2^127.97 for SLH-DSA-SHA2-128s at 2^64 signatures (about 18 billion billion). Both figures count one
> query per evaluation of a hash function of the scheme, as the SPHINCS+ analysis does: here a query is
> one SHA-256 call; for SLH-DSA it is one evaluation of the message hash H_msg (two SHA-256 calls) or of a
> tweakable hash (one). This is a heuristic estimate, not a proved bound.

**Accounting.** The unit is one query of the adversary: one evaluation of a hash function of the scheme,
which for B-SLH-DSA-128 is one SHA-256 call. Two routes to a forgery are counted, each as a probability of
success per query:

- a generic preimage or second preimage of one 16-byte hash output: 2^−128;
- the FORS+C route of section 3: ε(Q) for Q independent uniform draws.

The figure is −log2(2^−128 + ε(Q)), computed with `python3 scripts/params.py --named`:

| | B34_37C | B32_37 | SLH-DSA-SHA2-128s |
| --- | --- | --- | --- |
| Signatures per key | 2^34 (about 17.2 billion) | 2^32 (about 4.3 billion) | 2^64 (about 18 billion billion) |
| FORS+C route (FORS for SLH-DSA), bits | 130.79 | 130.79 | 133.75 |
| Generic route, bits | 128 | 128 | 128 |
| Combined, bits | 127.81 | 127.81 | 127.97 |

**2^127.8 next to 2^127.97.** Both figures are below 128 because the generic route alone gives 128 and
any other route adds to it. The difference, 0.17 bit, means that the best known attack on B-SLH-DSA-128
at its budget needs about 11% fewer queries than the best known attack on SLH-DSA-SHA2-128s at 2^64
signatures (about 18 billion billion). Counted in SHA-256 compressions instead, SLH-DSA-SHA2-128s
reaches 127.99, since an attempt at its message digest takes three compressions or more (estimate), while
B-SLH-DSA-128 stays at 127.8: its message digest hashes the counter last, so an attempt can take one
compression ([Signing](SPEC.md#signing)).

**Category 1.** NIST category 1 asks that a break cost at least as much as a key search on a 128-bit block
cipher such as AES-128. FIPS 205 places SLH-DSA-SHA2-128s in category 1. B-SLH-DSA-128 keeps its hash
function, its 16-byte values and its accounting, and sits 0.17 bit lower. The claim says "targets"
because NIST has not assessed this scheme.

**Quantum reading.** Both routes are generic searches. Grover's algorithm finds a preimage of a 16-byte
output in about 2^64 evaluations and reaches the FORS+C event in about 2^65.4 (the square root of
2^130.79), so the generic route sets the quantum figure, as for SLH-DSA-SHA2-128s (2^66.9 for its FORS
route). Key search on AES-128, the reference of category 1, gets the same quadratic speed-up. No proof
covers quantum adversaries (section 10).

## 2. Assumptions on SHA-256

Every hash is one SHA-256 call over `PK.seed′ (16) ∥ ADRS (12) ∥ payload` ([Hashing](SPEC.md#hashing)).
The analysis treats SHA-256 as a random oracle, as the parameter analysis of SPHINCS+ does, and relies on
the following properties.

| Use | ADRS type | Property relied on |
| --- | --- | --- |
| Chain steps, WOTS public keys, tree nodes, FORS leaves and nodes, truncated to 16 bytes | 0, 1, 2, 3 | A preimage or second preimage of a given output at a given position costs about 2^128 evaluations, however many outputs are exposed, because each input starts with the key's seed and a distinct address |
| WOTS and FORS secret values, from SK.seed | 7, 8 | A pseudorandom function keyed by SK.seed, as the PRF of FIPS 205 |
| WOTS+C digest, first 128 bits | 5 | A second preimage of a given digest at a given key costs about 2^128 evaluations |
| Message digest, 256 bits | 6 | The k·a index bits, the h tree bits and the z zero bits sit at disjoint positions and behave as independent uniform bits |
| Randomiser R, HMAC-SHA-256 keyed by SK.prf | none | A pseudorandom function, as PRF_msg of SLH-DSA-SHA2 |
| Parameter binding, giving PK.seed′ | 9 | Distinct parameter sets give unrelated seeds |

- Collision resistance of the 16-byte outputs (about 2^64) is not needed for unforgeability: the honest
  signer chooses, from secret values, the inputs that a forger would have to match. It bounds message
  binding (section 10).
- Perlner, Kelsey and Cooper turned a multi-target weakness of SHA-256 into a forgery of SPHINCS+ at
  category 5. FIPS 205 therefore uses SHA-512 at categories 3 and 5 and keeps SHA-256 at category 1
  ([REFERENCES](REFERENCES.md#sha-256-at-category-5)). B-SLH-DSA-128 is a category 1 design: as in
  SLH-DSA-SHA2-128s, the 256-bit chaining value of SHA-256 is twice the 128-bit output.
- Section 5.5 covers the one change in how inputs fill SHA-256 blocks.

## 3. The bound, term by term

For one key, draw a FORS instance and its k leaf indices independently and uniformly q times. For an
independent uniform digest, the probability of the [FORS+C event](SPEC.md#security), averaged over the
q draws, is

    ε(q) = 2^−z · Σ_{g ≥ 1} Bin(g; q, 2^−h) · (1 − (1 − 2^−a)^g)^k

- `Bin(g; q, 2^−h)` is the chance that exactly g of the q draws used the FORS instance that the forged
  digest selects, one of 2^h;
- `(1 − (1 − 2^−a)^g)^k` is the chance that each of the k indices of the forged digest, one per FORS tree of
  2^a leaves, was revealed by one of those g draws;
- `2^−z` is the chance that the z designated bits of the forged digest are zero, as the verifier requires.

The sum is the formula of the SPHINCS+ specification (§9.3.3), multiplied by the factor 2^−z of FORS+C
([REFERENCES](REFERENCES.md#the-sphincs-signature-framework)). The Lean development proves that it is the
exact average probability of the event over uniform transcripts (section 9.6). The estimate uses the
full budget Q for q. A deployment counts every computation of R, even when it reveals no new indices.

| | B34_37C | B32_37 |
| --- | --- | --- |
| Budget Q | 2^34 (about 17.2 billion) | 2^32 (about 4.3 billion) |
| h = h_0 + h_1 | 35 = 13 + 22 | 33 = 12 + 21 |
| Q / 2^h, signatures per FORS instance on average | 0.5 | 0.5 |
| k, a | 8, 15 | 8, 15 |
| z | 19 | 19 |

The two sets have the same Q / 2^h, k, a and z, so their Poisson terms coincide. Their binomial terms
agree to the precision shown below (computed, log2 of each factor).

| g | Bin(g; Q, 2^−h) | (1 − (1 − 2^−a)^g)^k | Term, with 2^−19 |
| --- | ---: | ---: | ---: |
| 1 | −1.72 | −120.00 | −140.72 |
| 2 | −3.72 | −112.00 | −134.72 |
| 3 | −6.31 | −107.32 | −132.63 |
| 4 | −9.31 | −104.00 | −132.31 |
| 5 | −12.63 | −101.43 | −133.05 |
| 6 | −16.21 | −99.32 | −134.53 |
| 7 | −20.02 | −97.54 | −136.56 |
| 8 | −24.02 | −96.00 | −139.02 |
| Sum over all g | | | −130.79 |

- The terms g = 3 to 5 dominate: a forger profits most from the few instances that happen to sign three to
  five times.
- z = 19 puts the FORS+C route 2.79 bits above 128. Each further zero bit would add one bit and double the
  signer's digest search, with no change to the signature size or to the verifier's hash calls.
- `scripts/params.py` evaluates the binomial sum and its Poisson form; at both budgets they agree to 10^−6
  bit (130.788624). The Poisson form is not an upper bound in general, so the figures use the binomial
  sum.

The other routes each succeed with probability at most 2^−128 per evaluation:

- a preimage or second preimage of any 16-byte output: chain value, WOTS public key, tree node, FORS leaf
  or node;
- a WOTS+C forgery. All accepted digit vectors have the same sum, so none is at least another on every
  digit. Any other accepted vector is lower than the signed one on some chain, which needs a chain
  preimage, unless it equals the signed one, which needs a second preimage of the 128-bit WOTS+C digest;
- a forgery on a folded top (section 5.6), which needs a second preimage of the WOTS+C digest or inside a
  tree.

At T = 136 remaining chain steps, the 32 base-16 digits sum to 344. About 2^110.09 of the 2^128 digit
vectors are accepted (computed). Without a limit the search would take about 2^17.91 attempts on
average. Among the 2^32 counters per WOTS key the expected number of valid counters is about 17,400,
above the required minimum of 2^8 ([Signing](SPEC.md#signing)).

## 4. Past the budget

The figure falls gradually past the budget (computed, combined bits):

| Signing operations per key | B34_37C | B32_37 | SLH-DSA-SHA2-128s |
| --- | ---: | ---: | ---: |
| Q, the budget | 127.81 | 127.81 | 127.97 |
| 2 Q | 126.41 | 126.41 | 125.56 |
| 4 Q | 122.51 | 122.51 | 116.71 |
| 8 Q | 117.40 | 117.40 | 106.31 |
| 16 Q | 111.52 | 111.52 | 94.78 |

Q is 2^34 (about 17.2 billion) for B34_37C, 2^32 (about 4.3 billion) for B32_37 and 2^64 (about 18
billion billion) for SLH-DSA-SHA2-128s. `python3 scripts/params.py --named` prints the first rows; every row
comes from

    python3 -c "import sys; sys.path.insert(0, 'scripts'); from params import log2_eps_binomial as e, combined as c; print([round(c(e(34 + m, 35, 15, 8, 19)), 2) for m in range(5)])"

with `e(32 + m, 33, 15, 8, 19)` for B32_37 and `e(64 + m, 63, 12, 14, 0)` for SLH-DSA-SHA2-128s.

Each doubling of the count costs at most k bits of the FORS+C route (k = 8 here, 14 for SLH-DSA-SHA2-128s):
split 2q signatures into two halves of q; an index covered by the whole is covered by one half, which
gives ε(2q) ≤ 2^k · ε(q). Near the budget the loss is smaller: 3.8 bits for the first doubling.

**What a deployment must do** ([Signature budget](SPEC.md#signature-budget)):

1. Count every signing operation of the key, that is every randomiser R computed with its SK.prf, on every
   device, process and copy. Repeated requests, signatures never published, operations stopped by a failed
   check, cancelled or crashed, and test signatures all count. Restoring or copying a key does not reset
   the count.
2. Where an exact count is impossible, use an upper bound. For each holder, multiply its maximum rate of
   computing R by the time it holds the key and sum over all holders.
3. Retire the key before the count or the bound reaches Q: generate a new key and move the authority of the
   old one to it.

Another upper bound is to reserve one unit durably before each computation of R, including each new
`outer` within a call. A crash can leave a reservation unused. It still counts.

A verifier cannot see the count. A forgery made after overuse looks like a genuine signature, and no
signature reveals how many came before it ([REFERENCES](REFERENCES.md#overuse-of-the-cap)). An onchain
program can count the signatures it accepts for a key, for instance through a sequence number in the
signed message, and refuse past a limit. It does not see signatures made elsewhere, so its count is a
lower bound and does not replace the count at the signer.

At 10 signing operations per second, a key reaches 2^32 (about 4.3 billion) in 13.6 years and 2^34 (about
17.2 billion) in 54 years; at 100 per second, in 1.4 and 5.4 years. At 136 per second, the budget of
B34_37C lasts 4 years.

## 5. Differences from FIPS 205

Each difference comes with its argument and the work that analyses it. Section 5.9 lists the choices not
taken.

### 5.1 A budget and two layers

The budget replaces the 2^64 signatures (about 18 billion billion) of FIPS 205 with 2^34 or 2^32 (about
17.2 or 4.3 billion), so the hypertree has height 35 or 33 instead of 63, in 2 layers instead of 7:
heights 13 and 22 for B34_37C, 12 and 21 for B32_37. The FORS+C route is computed with the same formula
at the budget (section 3).

- NIST's draft SP 800-230 takes the same direction, a cap that shrinks the hypertree, with 2^24 signatures
  (about 16.8 million) and one layer; Kölbl and Philipoom, and Fluhrer and Dang, studied smaller SPHINCS+
  sets for fewer signatures
  ([REFERENCES](REFERENCES.md#nist-sp-800-230-initial-public-draft-additional-slh-dsa-parameter-sets-for-limited-signature-use-cases)).
- Qin, Sun and Zheng extend the SPHINCS+ security proof to layers of different heights
  ([REFERENCES](REFERENCES.md#extending-the-sphincs-framework-varying-the-tree-heights-and-chain-lengths)).
- The top tree depends on the key only, so the signer builds it once; the lower tree is rebuilt for each
  signature.

### 5.2 WOTS+C

The checksum chains of WOTS+ are removed. The signer searches a counter until the 32 base-16 digits of
the WOTS+C digest sum to a fixed value, so the verifier walks exactly T = 136 chain steps per WOTS
signature. All accepted digit vectors have the same sum, so none is at least another on every digit
(machine-checked, section 9.6): the property the checksum provided. Construction and analysis are those of
SPHINCS+C by Hülsing, Kudinov, Ronen and Yogev
([REFERENCES](REFERENCES.md#sphincsc-compressing-sphincs-with-almost-no-cost)).

- The paper's parameters place the target at the most likely sum, 240 steps for these chains. The target
  136 cuts the verifier's chain steps from 240 (267 on average for SLH-DSA-SHA2-128s with its checksum)
  and costs the signer 2^17.91 attempts per WOTS key on average for both named sets.
- The target changes the work of the signer and of the verifier, not the routes of a forger (section 3).
- The counter must be the smallest valid one (section 8.2).

### 5.3 FORS+C with z zero bits

SPHINCS+C forces the index of the last FORS tree to zero and drops that tree (z = a). Here z digest bits,
separate from the k·a index bits and the h tree bits, must be zero: z = 19 with a = 15, and all k = 8
trees stay. In the random-oracle model these bits are independent of the others, so the requirement
multiplies the FORS+C route by 2^−z (section 3); the signer pays 2^19 digest attempts on average. No
published paper analyses this generalisation. The Lean development counts the event exactly, with z as a
parameter (section 9.6).

### 5.4 12-byte addresses

FIPS 205 compresses the address to 22 bytes in its SHA-2 sets. Here an address is 12 bytes: type, layer,
a 40-bit index, a chain index or node level, and a 32-bit chain position or node index. The analysis needs
that within one key no two hash calls share an input, so that each input names one position. This is the
mitigation of multi-target attacks by Hülsing, Rijneveld and Song, which SPHINCS+ applies with its own
address ([REFERENCES](REFERENCES.md#multi-target-attacks)).

- Under the limits of [Parameters](SPEC.md#parameters) (h ≤ 40, k·2^a ≤ 2^32) every field fits its
  bytes.
- The Lean development proves that the encoding is injective on valid parameters, that different types
  never share an address, and that distinct (address, payload) pairs give distinct hash inputs
  (section 9.6).
- The proof covers type 9, the parameter binding: its input differs from every other hash input, and it
  determines PK.seed and the parameter set.

### 5.5 No padding block

FIPS 205 pads PK.seed with zeros to a full 64-byte block, so that an implementation can keep the SHA-256
state after the first block (SPHINCS+ specification §7.2.2,
[REFERENCES](REFERENCES.md#the-sphincs-signature-framework)). A Solana syscall hashes each input from its
start, so the block would add 48 bytes to every call and save nothing.

- In the random-oracle analysis the padding plays no part: inputs stay distinct and outputs uniform.
- What changes is how inputs fill SHA-256 blocks. The first block holds the seed, the address and the
  start of the payload, so no two calls of a key share the state after their first block; in FIPS 205 all
  calls of a key share it.
- No published analysis treats this layout at the level of the compression function.

### 5.6 Folded tree tops

The roots of the FORS trees and of the lower tree are never computed. The WOTS key above signs the two
children of each root: P_0 holds the 2k = 16 children of the FORS roots (256 bytes), P_1 the two children
of the lower tree's root (32 bytes) ([Hashing](SPEC.md#hashing)). The WOTS+C digest of P_j replaces the
root and, for FORS, the hash that FIPS 205 uses to compress the k roots into a FORS public key.

- A forger who wants a WOTS key to accept another P_j needs a second preimage of the 128-bit WOTS+C
  digest, or other leaves and paths that reach the same children, which contain a second preimage inside
  the tree.
- The Lean development proves that two different well-formed openings at the same position in the
  same tree contain a hash collision if they reach the same folded top. So do two different well-formed
  FORS signatures of one digest and instance with the same P_0 (section 9.6).
- No published paper analyses folded tops.

### 5.7 Four children per call

On the lowest levels of the top tree, 2 levels for B34_37C and 4 for B32_37, one call hashes four children
instead of two. Along an authentication path this replaces two calls by one, for 16 more signature bytes
per level. On Solana a call costs `85 + Σ max(10, ⌊bytes/2⌋)` units, summed over its input slices
([REFERENCES](REFERENCES.md#cost-of-a-sha-256-call)).

- A Merkle tree of any arity binds its leaves under second-preimage resistance of its node hash. The Lean
  development proves the binding of a climb for any schedule of arities (section 9.6).
- One difference appears in compressions. A quaternary node input is 92 bytes and ends in a second block,
  so a second-preimage search on it can fix the first block and pay one compression per attempt, against
  two for a 60-byte binary node. Every hash of SLH-DSA-SHA2 has the same cost, since its padded seed fills
  the first block. In evaluations, the unit of the claim, nothing changes.
- No published paper analyses mixed arities in SPHINCS+.

### 5.8 Parameter binding

Every hash input starts with `PK.seed′ = Trunc16(SHA-256(PK.seed ∥ ADRS(9) ∥ ENC))`, where ENC encodes
every parameter of the set. FIPS 205 has no such binding: a key belongs to its set by convention, or by an
algorithm identifier outside the scheme. The argument needs only that distinct valid sets have distinct
encodings, which the tests check and the Lean theorem `Fv.Params.enc_injective` proves, and that SHA-256
maps them to unrelated seeds. Section 6 gives the attacks it stops.

### 5.9 Choices not taken

| Choice | Reason |
| --- | --- |
| SHA-512 | FIPS 205 uses it at categories 3 and 5 only, where SHA-256 falls short against multi-target attacks, and keeps SHA-256 at category 1. On Solana `sol_sha256` is always available, while the SHA-512 syscall depends on a feature gate, at the same price per call ([REFERENCES](REFERENCES.md#cost-of-a-sha-256-call)). |
| 20-byte values (n = 20), as in leanSPHINCS | They serve a level above category 1: leanSPHINCS claims 159 bits. At that level no set fits one 4,096-byte transaction; the smallest signature found is 4,488 bytes, at a budget of 2^17 signatures (about 131,000) (computed by a parameter search with the formula of section 3). |
| PORS+FP, forced pruning | The verifier would need new logic for the Octopus authentication set, and no proof covers PORS+FP combined with WOTS+C and the other changes of this scheme ([REFERENCES](REFERENCES.md#porsfp-forced-pruning)). |
| WOTS chains of two lengths in one key | No published analysis combines chains of several lengths with the WOTS+C target sum. |
| Packed addresses: shorter for some types, with a set identifier | Shortening a slice saves units only when its `max(10, ⌊bytes/2⌋)` charge falls. Each type would need its own layout and its own injectivity argument, and set identifiers a registry. PK.seed′ binds the set with one call per verification. |
| Stateful schemes (XMSS, LMS) | Two signatures from one one-time key enable forgeries of any message, and a key restored from a backup or copied to a second device can produce them (SP 800-208, [REFERENCES](REFERENCES.md#nist-sp-800-208-recommendation-for-stateful-hash-based-signature-schemes)). A stateless scheme past its budget loses security gradually instead. |
| Sets with w = 32 or 64 (lgw 5 or 6) | WOTS signatures 192 or 320 bytes shorter, but more verifier hash calls: 604 or 908 against 430 at the named sets’ mean of 2^17.91 attempts, 522 or 756 against 386 at the maximum mean of 2^24 attempts allowed by SPEC (computed with the hash-call formula of SPEC, with the trees and FORS of B34_37C). A larger loss in the WOTS reduction of Hülsing and Kudinov, which loses a factor w: 5 or 6 bits against 4 for w = 16 ([REFERENCES](REFERENCES.md#recovering-the-tight-security-proof-of-sphincs)). |

## 6. Parameter binding

**Mechanism** ([Parameter binding](SPEC.md#parameter-binding)). `PK.seed′ = Trunc16(SHA-256(PK.seed ∥
ADRS(9) ∥ ENC))`, with ENC the 13 bytes of d, h_0, h_1, q_0, q_1, k, a, fq, z, lgw, l and T. Every other
hash of the key starts with PK.seed′; PK.seed enters only this derivation and the public key. Under the
limits of SPEC, two valid sets that differ in any field have different encodings (`encode_is_injective`
and `every_field_changes_the_encoding` in `verify/tests/encode.rs`, and the Lean theorem
`Fv.Params.enc_injective`), so their PK.seed′ differ except with probability 2^−128.

**What it stops.**

- *One public key accepted under two sets.* PK.root depends only on the top tree: d, h_{d−1}, q_{d−1}, w,
  l and the seeds. Without binding, the same seeds would give the same public key under every set that
  shares those values, and a signature made under one set could be checked under another. Example:
  B34_37C, and a set equal to it except T = 128, which is valid under the limits of SPEC. A B34_37C
  signature reveals, on each chain of a top-layer WOTS key, the value at digit c_i, with Σ c_i = 344. The
  T = 128 verifier asks for digits summing to 352. A forger walks chains forward for free, so it needs an
  input P′ and a counter whose digits are at least c_i on every chain: about 2^104.4 evaluations at the
  median over keys, and more than 2^102 for every sampled key. A WOTS signature on a P′ of its choice
  lets the forger graft its own lower tree and FORS keys and sign any message: a universal forgery at
  about 2^104 instead of 2^127.8. Against a set with T = 114 it costs 2^86.2 at the median.
- *Two keys from the same seeds under two sets.* Without binding, their hash inputs coincide wherever
  their addresses do. A signature under a set with w = 16 reveals the first positions of the chains of a
  key made from the same seeds under a set with w = 64 (l = 22, T = 333), and a forgery on that key costs
  about 2^21.7 evaluations at the median.
- *Targets shared across sets.* Keys from the same seeds under different sets share no hash input, so they
  add no targets to each other.

The costs above are computed from 1,000 random digit vectors (300 for T = 114 and for w = 64), with the
counting functions of `scripts/security_checks.py`.

With binding, a key's signatures are rejected under any other set, and a forgery under another set needs
a preimage of PK.root, unless the two seed-derivation inputs PK.seed ∥ ADRS(9) ∥ ENC collide under the
truncated hash ([Rules that matter for security](SPEC.md#rules-that-matter-for-security); the Lean theorem
`Fv.cross_set_forgery` states both cases).
`neighbouring_sets_reject_each_other` in `sign/tests/roundtrip.rs` checks it on five neighbours of each of
two small sets: same PK.seed, different PK.root, and no signature verifies across.

**Cost.** One SHA-256 call over 41 bytes per verification: 129 compute units for B34_37C and 126 for
B32_37 (measured on the same signatures with and without the derivation), and no signature byte. A
verifier may keep PK.seed′ once it has derived it from a recorded (PK.seed, set) pair.

**What remains with the deployment.**

- Record the set with the key (an account, a certificate) and reject a request whose set differs from the
  record (SHOULD in SPEC). The Solana program takes the set from the first byte of its instruction data:
  binding makes a wrong set fail, and the record states which set is meant.
- Never take PK.seed′ from the party that presents a signature (MUST in SPEC): a presented PK.seed′ would
  bypass the binding.
- Draw SK.seed, SK.prf and PK.seed independently and uniformly for every key (MUST in SPEC). Binding
  separates sets, not keys: M keys of one set that share PK.seed share every address, and lose log2 M bits
  of multi-target margin.

## 7. Multi-user and multi-target attacks

Every hash input starts with PK.seed′, uniform and independent for each key and set, and an address that
is distinct within the key. In the random-oracle model an evaluation then concerns one position of one
key, and attacking many keys or many positions at once gains nothing. This is the mitigation of Hülsing,
Rijneveld and Song, applied as in SPHINCS+ ([REFERENCES](REFERENCES.md#multi-target-attacks)).

- A key at its budget exposes about 2^42.5 hash outputs that a forger could target (B34_37C; 2^40.5 for
  B32_37), each at its own position (computed).
- Two keys share PK.seed′ only if they share PK.seed and set, or by chance: about 2^−89 among 2^20 keys
  (about a million) (computed).
- The first 64-byte block of the message digest holds PK.seed′, its address, R and PK.root, so each digest
  attempt concerns one key, and a FORS+C search across many keys pays per key.
- Keys differ in how often their FORS instances happen to be reused. The most exposed of 2^20 keys (about
  a million) falls less than 0.002 bit below the figure of section 3 for B34_37C, and 0.004 bit for
  B32_37; the most exposed of 2^40 keys (about 1.1 trillion), less than 0.004 and 0.013 bit (estimate,
  from a truncated Chernoff bound).

No proof covers several users: the Lean bound is for one user (section 9.6).

## 8. Signer security

### 8.1 Randomiser

`R = Trunc16(HMAC-SHA-256(SK.prf, rand ∥ outer ∥ 0x00 ∥ len(ctx) ∥ ctx ∥ M))`
([Randomiser](SPEC.md#randomiser)).

- Hedged signing is the default. On each call to `sign(ctx, msg, None)` that passes the context check,
  the signer requests 16 fresh bytes for `rand` from the operating system. If the source fails, it returns
  an error and no signature. `rand` is never stored or released.
- Deterministic signing, `rand = PK.seed` passed explicitly, exists for known-answer tests and for devices
  without a random source.
- SK.prf must be protected like SK.seed. With deterministic signing, SK.prf alone predicts the FORS
  instance and indices of any message. Its holder, without SK.seed, can then choose messages that the
  signer will place on one FORS instance. Each costs about 2^54 evaluations to find for B34_37C (2^(h+z));
  with about 15,000 such messages signed, a forgery costs about 2^68 evaluations in all, against 2^66 for
  B32_37 and 2^75 for SLH-DSA-SHA2-128s (computed with the formula of section 3). With hedged signing, a
  leaked SK.prf predicts nothing while `rand` stays secret.
- A random source that fails, even to a constant value, leaves hedged signing as strong as deterministic
  signing.
- Signing the same message twice in hedged mode normally produces different signature bytes (section 10).

### 8.2 Fault checks

A fault during signing can leave a signature that verifies while a WOTS key has signed a second value.
The final verification cannot see it when the faulty value feeds both the signature and the signed value
P_j ([Signer integrity](SPEC.md#signer-integrity)). Three cases:

- a fault in a FORS tree, which changes P_0 and the FORS part of the signature together;
- a fault in the lower tree, which changes P_1 and its authentication path together;
- a counter search that returns a counter other than the smallest valid one.

In each case a WOTS key has revealed two digit vectors, and a forger learns the lower position on every
chain. A forgery on that key then costs about 2^53.4 evaluations at the median, 2^49.3 or less for 10% of
pairs, and 2^41.8 at the lowest of 1,000 pairs (computed with the counting functions of
`scripts/security_checks.py`). A forged top-layer WOTS signature grafts a lower tree that signs any message.

The exposure is large. At the budget each top-layer WOTS key signs its value about 4,096 times for
B34_37C (2^34 operations, about 17.2 billion, over 2^22 keys; 2,048 times for B32_37), so one fault in
any of those operations is enough. A lower-layer key signs again with probability about 0.39 at the
budget (1 − e^−0.5, computed).
Published fault attacks on SPHINCS+ and SLH-DSA exploit this structure, among them software-only
Rowhammer against SLH-DSA in OpenSSL ([REFERENCES](REFERENCES.md#faults-during-signing)).

For every signature, the signer must:

1. compute P_0 a second time from SK.seed, sharing no intermediate value with the first computation, and
   compare;
2. when d = 2, repeat the same check for P_1;
3. after each counter search, recompute the WOTS+C digest for every counter from 0 to the one found, and
   check that it is the first that meets the sum;
4. verify the finished signature;
5. if a check fails, return no signature and erase the partial signature and every intermediate value.

- The signer crate runs the second computations and the re-scans with another assignment of hashes to
  SIMD lanes, so that a fault that repeats at the same lane and step does not hit both.
- A corrupted entry of the top-tree cache gives an authentication path that fails step 4.
- Cost: about 90% more CPU per signature on B34_37C, of which +54% for the second lower tree, +23% for the
  second FORS trees and +12% for the re-scans (measured with the `keytime` example on builds that add
  one check at a time). The signing times in the
  [README](../README.md#the-numbers) include the checks.
- Tests: `faulty_signature_is_withheld` (a corrupted cache makes signing fail),
  `second_computations_agree` and `counter_check_accepts_only_the_first_counter`, in `sign/src/lib.rs`.

These checks address one transient fault per signing operation. They do not address two coordinated
faults, persistent faults that corrupt both computations alike, or side channels. No hardware fault
campaign has been run against the signer.

### 8.3 Erasure

Before a signing operation returns, the signer overwrites, with writes the compiler cannot remove, every
buffer holding SK.seed or SK.prf, `rand`, a WOTS or FORS secret value, a chain value below position w − 1
that the signature does not release, or an HMAC key block or internal state; it erases its copies of
SK.seed and SK.prf when it releases the key ([Signer integrity](SPEC.md#signer-integrity)).

- The signer crate keeps these values in `Zeroizing` buffers (crate `zeroize`) and computes HMAC-SHA-256
  itself, so that its key blocks and states can be erased.
- The buffers of this rule are those the signer declares or allocates; a secret it receives by value,
  such as `rand`, it keeps in one of them. Copies that the compiler makes in registers or in stack frames,
  such as the by-value arguments themselves, returned values and spilled temporaries, are outside this
  rule, since a language such as Rust cannot erase them; a platform that needs them erased clears them
  after signing.
- The signature, the public key and the top-tree cache are public.

### 8.4 Side channels

What the design provides:

- Computations on secret values (secret values, chains, trees, HMAC) are fixed sequences of SHA-256
  compressions. SHA-256 has no data-dependent branches or memory indices, in software or with the ARMv8
  SHA-2 instructions that the signer uses when the CPU has them.
- The two counter searches take a time that depends on R, P_j and the counters found. All are public: R
  and the counters are in the signature, and every verifier recomputes P_j. An attempt costs one or two
  compressions according to the public lengths of the context and the message ([Signing](SPEC.md#signing)).
- The FORS instance, the trees and the cache entries that a signature uses follow from its message digest,
  which is public.

Not covered: power and electromagnetic leakage (for instance of the hashes that take SK.seed with a known
address), other microarchitectural leakage, memory-corruption attacks such as Rowhammer, and faults
beyond section 8.2. No side-channel evaluation of the signer on hardware has been made.

## 9. Implementation assurance

### 9.1 Reference verifier

`scripts/ref_verify.py` implements verification from the text of SPEC, not from the Rust code, with the
Python standard library only. It accepts the six vectors with exactly the number of hash calls each states,
and rejects 1,160 changed inputs (measured: `python3 -I scripts/ref_verify.py vectors/vectors.jsonl`).
Copies of it with one planted error each (no binding, index 0 in ADRS(9), T read little-endian) reject
every vector.

### 9.2 Test vectors

`vectors/vectors.jsonl` holds six vectors: the two sets, and four small sets without security that
exercise one layer, quaternary FORS levels and other Winternitz bases. They are signed deterministically
(`rand = PK.seed`) and checked by the Rust tests and by the reference verifier. To regenerate them:

    cargo run --release -p slh-dsa-fv-sign --example vectors > vectors/vectors.jsonl

### 9.3 Tests

`cargo test` runs:

- the encoding tests: layout, injectivity, every field changes the encoding;
- round trips on the small sets with negative cases: a flipped bit in every position of a signature, a
  shorter or longer signature, another message, context or key, a context of 256 bytes;
- cross-set rejection (section 6) and the rejection of invalid parameter sets;
- the vector count and set order, and a byte comparison of the four small vectors;
- that signing runs exactly one verification, its final check;
- the signer's checks (section 8.2).

`cargo test -- --include-ignored` adds round trips on the two sets and a byte comparison of
their vectors.

### 9.4 Differential testing

A differential harness, not part of this repository, compared the verifier with an untuned verifier and
with a model of the specification on 1,087,050 cases: the named sets, the small sets, random shapes and
digit sums, random byte strings and invalid parameter sets. It compared the decision, every hash input in
order and the number of hash calls: no disagreement. Fifteen planted errors, each applied alone to a run
of 164,987 cases, were all detected, with 12 to 150,843 disagreeing cases each. A second harness, written
separately with its own model of the specification, ran 1,411,119 cases with no disagreement and no
panic.

### 9.5 Memory safety and panics

- The verifier crate is `no_std` and does not allocate. Its only `unsafe` code is in the two functions
  that call the `sol_sha256` syscall, compiled for Solana only. Their output never overlaps their input: a
  fresh array, or a unique borrow.
- The signer's only `unsafe` code calls the ARMv8 SHA-2 instructions, after checking at run time that the
  CPU has them.
- `verify` returns false before any indexing unless the parameters are valid, the context is at most 255
  bytes and the signature has exactly the specified length. Every offset is then a sum of
  parameter-bounded terms within the signature, and buffers have fixed sizes, so no panic is reachable on
  any input. The differential run, built with overflow checks, saw none in its 1,087,050 cases, among them
  100,000 random byte strings and 99,961 random invalid parameter sets.
- The program is built with overflow checks and aborts on panic, so a panic fails the transaction and
  never accepts it. It checks the length of its instruction data before slicing it.
- Clippy with warnings denied passes on the workspace (the verifier, the signer, the benchmark, the
  local-validator and speed programs of `bench/`, and the example's client), on the program, and on the
  example's wallet and transfer hook.

### 9.6 Lean proofs

[LEAN.md](../LEAN.md) states every theorem cited here, what the proofs trust and what they leave out.
`python3 proofs/scripts/check.py` rebuilds the development and checks it.

Machine-checked, for every hash function unless stated:

- hash inputs: the 12-byte address encoding is injective on valid parameters, different types never share
  an address, distinct (address, payload) pairs give distinct inputs, and the parameter-binding input
  differs from every other input;
- parameter binding: distinct valid sets have distinct encodings; a key's signature accepted under another
  valid set yields a collision of the two binding inputs or a second preimage of PK.root (a deterministic
  statement, with no probability);
- WOTS+C: two accepted digit vectors, one at most the other on every digit, are equal;
- two different well-formed openings at the same position in the same tree, with correctly sized paths
  for the same arity schedule, contain a hash collision if they reach the same node or folded top.
  Two different well-formed FORS signatures for one digest and one instance that give the same P_0
  also contain a collision;
- the number of hash calls of an accepting verification, the signature size, and completeness of the
  specified signer given the outcome of its counter searches;
- forgery extraction: an accepted signature not produced by the signer yields a same-address collision
  with a key-determined hash input, a preimage of a WOTS or FORS value, or the FORS+C event; the average
  probability of that event over uniform transcripts is exactly ε(q) of section 3, with a closed-form
  upper bound;
- the Rust verifier, translated by [Charon](REFERENCES.md#charon) and [Aeneas](REFERENCES.md#aeneas): on
  every input it terminates without panic or integer overflow and returns the result of the
  specification's verification for the parameter set it is given (false for a parameter encoding that
  is not canonical); with B34_37C or B32_37 it returns exactly the specification's result;
- a random-oracle bound, for one key and a classical adversary: in a game where SHA-256 is a random
  oracle, the public key comes from the real WOTS+C counter searches and the signer draws a uniform R per
  new (context, message) and runs the real message-counter search, an adversary with Q hash queries and
  q signing queries outputs a new accepted (context, message, signature) triple with probability at most
  (3Q + 2·hashCalls)·2^−128 + (Q + 1)·ε(q). For B34_37C at q ≤ 2^34 (about 17.2 billion), this is at most
  (13Q + 3441)·2^−130. The coefficient of Q is about 2^−126.3 in this model, against about 2^−127.8
  estimated for the best known attack (section 1). B32_37 has 3409 in place of 3441 at q ≤ 2^32 (about
  4.3 billion);
- the same bound for the Rust verifier, one theorem per set: in the game where the translated Rust
  verifier decides whether the adversary wins, the probability is again at most (13Q + 3441)·2^−130 for
  B34_37C and (13Q + 3409)·2^−130 for B32_37;
- with probability 1, every signature returned in the full specification game matches the specified
  signer's output and is accepted by `Fv.verify`. For both named sets the translated Rust verifier also
  accepts it when the signed message fits in a Rust slice;
- with both search limits set to 2^32 (about 4.3 billion) attempts in the full specification game,
  the probability that any WOTS+C search fails is at most 2^−16348. The probability of a win or any
  search failure is at most (13Q + 3441)·2^−130 + 2^−8157 for B34_37C and (13Q + 3409)·2^−130 + 2^−8159
  for B32_37. The game's signer refuses a message when its counter runs out, where SPEC moves to the
  next `outer`.

Not machine-checked:

- that the Lean transcription of the specification says what SPEC says, which rests on reading and on the
  replay of the vectors; that Charon and Aeneas translate the verifier faithfully; that `sol_sha256`
  computes SHA-256 of its inputs, as the hand-written model of the two hash functions of the verifier says;
- the number of hash calls that the Rust verifier makes, which the tests count;
- in the bound: SHA-256 itself rather than a random oracle, several users, quantum adversaries,
  HMAC-SHA-256 in place of a uniform R, and a hedged signer that signs one (context, message) twice;
- faults and side channels, message binding, the signer, the SBF build and the program.

## 10. What is not claimed

- Not FIPS 205, and not a parameter set of FIPS 205 or of SP 800-230. Not FIPS-validated: no algorithm or
  module validation, no interoperability with SLH-DSA implementations.
- No proof of security in the standard model. The figures of sections 1 to 4 are heuristic estimates, as
  for the parameters of SLH-DSA. No reduction covers this scheme; the Lean bound (section 9.6) holds in the
  random-oracle model, for one key, with an ideal randomiser.
- No proof in the quantum random-oracle model, and none for several users.
- No unique signatures. Hedged signatures on the same message can differ or repeat. Replay protection
  must rest on a nonce or a sequence number in the signed message, never on the signature bytes.
  Against anyone without the key, unforgeability is strong: the bound of section 9.6
  counts a new signature of an already signed message as a forgery.
- No message binding beyond about 2^64 hash calls: the owner of a key can make one signature valid for two
  messages through a collision on a 16-byte node, as with SLH-DSA-SHA2-128s (FIPS 205 §11,
  [REFERENCES](REFERENCES.md#message-binding)).
- No 128-bit figure past the budget (section 4).
- No resistance to faults beyond one transient fault per operation, and none to side channels beyond
  section 8.4.
- All reviews have been internal. No third party has reviewed the scheme, its parameters or its code.

## 11. Reporting a vulnerability

Report vulnerabilities privately through the repository's security advisory feature ("Report a
vulnerability" in the Security tab), not in public issues.
