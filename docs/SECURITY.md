# Security of B-SLH-DSA-128

This document states what B-SLH-DSA-128 claims, the analysis behind the claim, the protections of the
signer, the assurance of the implementation, and what is not claimed. [SPEC.md](SPEC.md) is normative.
Figures labelled "computed" come from `scripts/params.py` unless another method is named; "measured" figures
name the command that reproduces them.

## 1. Security goal and claim

**Claim.** Existential unforgeability under chosen-message attack (EUF-CMA) means an attacker cannot make a new accepted signature after choosing messages for the signer. B-SLH-DSA-128 targets NIST security category 1 for one key within its signature budget. A signature budget is the maximum number of signing operations attributed to one key; here it is 2^34, about 17.2 billion. A deployment counts operations across every copy of the key and rotates it before that bound.

In the random-oracle model, a hash function is treated as an ideal source of independent, uniform outputs. The best known attack is estimated at 2^127.8 SHA-256 evaluations, compared with 2^127.97 hash-function evaluations for SLH-DSA-SHA2-128s at its 2^64-signature budget (about 18 billion billion). This 0.17-bit difference represents about 11% less work in the stated query model. The estimate is heuristic; the machine-checked bound in section 9.6 uses a different game and is looser.

**Accounting.** One query is one evaluation of a scheme hash function. Here it is one SHA-256 call; for SLH-DSA-SHA2-128s, a message-hash query uses two SHA-256 calls and a tweakable-hash query uses one. The two attack routes are a generic preimage or second preimage of a 16-byte output, at 2^−128 per query, and the FORS+C event of section 3, at ε(Q). Their probabilities add.

| Attack route | B-SLH-DSA-128 (bits) | SLH-DSA-SHA2-128s (bits) |
| --- | ---: | ---: |
| FORS+C or FORS | 130.79 | 133.75 |
| Generic hash attack | 128 | 128 |
| Combined estimate | 127.81 | 127.97 |

The combined estimate is −log2(2^−128 + ε(Q)), computed by `python3 scripts/params.py --named`; the SLH-DSA-SHA2-128s figure uses its FORS route. Counting SHA-256 compressions instead gives about 127.99 bits for SLH-DSA-SHA2-128s and 127.8 here, because this scheme hashes its message counter last ([Signing](SPEC.md#signing)).

NIST category 1 uses the work of searching a 128-bit block-cipher key, such as AES-128, as its reference. FIPS 205 places SLH-DSA-SHA2-128s in category 1. NIST has not assessed B-SLH-DSA-128.

For quantum searches, Grover’s algorithm gives about 2^64 evaluations for a 16-byte preimage and about 2^65.4 for the FORS+C event, so the generic route dominates. The comparable FORS route is about 2^66.9 for SLH-DSA-SHA2-128s. Section 10 describes the limit of this quantum interpretation.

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
| Parameter binding, giving PK.seed′ | 9 | Distinct parameter encodings give unrelated seeds |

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

| Parameter | Value |
| --- | ---: |
| Signing operations Q | 2^34, about 17.2 billion |
| Hypertree height h | 35 |
| Mean signatures per FORS instance, Q / 2^h | 0.5 |
| FORS+C trees k | 8 |
| FORS+C tree height a | 15 |
| Required zero bits z | 19 |

A hypertree is a stack of Merkle trees that authenticates one-time signature keys. FORS+C is the few-time signature component whose leaf indices come from the message digest; the extra zero-bit condition reduces its reuse event. The two hypertree layers have heights 13 and 22.

The table gives the logarithm (base 2) of each factor in the binomial sum.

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
- `scripts/params.py` evaluates the binomial sum and its Poisson form; at the budget they agree to 10^−6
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

| Signing operations per key | B-SLH-DSA-128 (bits) | SLH-DSA-SHA2-128s (bits) |
| --- | ---: | ---: |
| Budget Q | 127.81 | 127.97 |
| 2 Q | 126.41 | 125.56 |
| 4 Q | 122.51 | 116.71 |
| 8 Q | 117.40 | 106.31 |
| 16 Q | 111.52 | 94.78 |

Each column uses its own budget: 2^34 here and 2^64 for SLH-DSA-SHA2-128s. Values come from the binomial formula in section 3; `python3 scripts/params.py --named` prints the first rows. The remaining rows use `combined(log2_eps_binomial(34 + m, 35, 15, 8, 19))` for m = 0 to 4, and the same expression with (64 + m, 63, 12, 14, 0) for SLH-DSA-SHA2-128s.

Each doubling of the count costs at most k bits of the FORS+C route (k = 8 here, 14 for SLH-DSA-SHA2-128s):
split 2q signatures into two halves of q; an index covered by the whole is covered by one half, which
gives ε(2q) ≤ 2^k · ε(q). Near the budget the loss is smaller: 3.8 bits for the first doubling.

A signing operation starts when the signer computes R, including attempts that do not return a signature. The deployment tracks the count across all copies of the key.

**Deployment accounting** ([Signature budget](SPEC.md#signature-budget)):

1. Count every randomiser R computed with SK.prf on every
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

At 10 signing operations per second, the budget lasts about 54 years. At 100 per second, it lasts about 5.4 years; at 136 per second, about four years.

## 5. Differences from FIPS 205

Each difference comes with its argument and the work that analyses it. Section 5.9 lists the choices not
taken.

### 5.1 A budget and two layers

The 2^34-operation budget (about 17.2 billion) permits a height-35 hypertree in two layers of heights 13 and 22. SLH-DSA-SHA2-128s uses seven layers and a 2^64-signature budget (about 18 billion billion). Section 3 computes the FORS+C route at this budget.

- NIST's draft SP 800-230 takes the same direction, a cap that shrinks the hypertree, with 2^24 signatures
  (about 16.8 million) and one layer; Kölbl and Philipoom, and Fluhrer and Dang, studied smaller SPHINCS+
  sets for fewer signatures
  ([REFERENCES](REFERENCES.md#nist-sp-800-230-additional-slh-dsa-parameter-sets-for-limited-signature-use-cases)).
- Qin, Sun and Zheng extend the SPHINCS+ security proof to layers of different heights
  ([REFERENCES](REFERENCES.md#extending-the-sphincs-framework-varying-the-tree-heights-and-chain-lengths)).
- The top tree depends on the key only, so the signer builds it once; the lower tree is rebuilt for each
  signature.

### 5.2 WOTS+C

WOTS+C is a Winternitz one-time signature whose fixed digit sum replaces the checksum chains of WOTS+. The signer searches a counter until the 32 base-16 digits of
the WOTS+C digest sum to a fixed value, so the verifier walks exactly T = 136 chain steps per WOTS
signature. All accepted digit vectors have the same sum, so none is at least another on every digit
(machine-checked, section 9.6): the property the checksum provided. Construction and analysis are those of
SPHINCS+C by Hülsing, Kudinov, Ronen and Yogev
([REFERENCES](REFERENCES.md#sphincsc-compressing-sphincs-with-almost-no-cost)).

- The paper's parameters place the target at the most likely sum, 240 steps for these chains. The target
  136 cuts the verifier's chain steps from 240 (267 on average for SLH-DSA-SHA2-128s with its checksum)
  and costs the signer 2^17.91 attempts per WOTS key on average for B-SLH-DSA-128.
- The target changes the work of the signer and of the verifier, not the routes of a forger (section 3).
- The signer selects the smallest valid counter (section 8.2).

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
- The proof covers type 9, parameter binding: its input differs from every other hash input and identifies the encoded parameters.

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

The construction omits the roots of the FORS trees and the lower tree. The WOTS key above signs the two
children of each root: P_0 holds the 2k = 16 children of the FORS roots (256 bytes), P_1 the two children
of the lower tree's root (32 bytes) ([Hashing](SPEC.md#hashing)). The WOTS+C digest of P_j replaces the
root and, for FORS, the hash that FIPS 205 uses to compress the k roots into a FORS public key.

- A forger who wants a WOTS key to accept another P_j needs a second preimage of the 128-bit WOTS+C
  digest, or other leaves and paths that reach the same children, which contain a second preimage inside
  the tree.
- The Lean development proves that two different well-formed openings at the same position in the
  same tree contain a hash collision if they reach the same folded top. So do two different well-formed
  FORS signatures of one digest and instance with the same P_0 (section 9.6).
- Folded tops have no published analysis.

### 5.7 Four children per call

On the two lowest levels of the top tree, one call hashes four children
instead of two. Along an authentication path this replaces two calls by one, for 16 more signature bytes
per level. On Solana a call costs 85 units plus `max(10, ⌊bytes/2⌋)` per input slice
([REFERENCES](REFERENCES.md#cost-of-a-sha-256-call)).

- A Merkle tree of any arity binds its leaves under second-preimage resistance of its node hash. The Lean
  development proves the binding of a climb for any schedule of arities (section 9.6).
- One difference appears in compressions. A quaternary node input is 92 bytes and ends in a second block,
  so a second-preimage search on it can fix the first block and pay one compression per attempt, against
  two for a 60-byte binary node. Every hash of SLH-DSA-SHA2 has the same cost, since its padded seed fills
  the first block. In evaluations, the unit of the claim, nothing changes.
- Mixed arities in SPHINCS+ have no published analysis.

### 5.8 Parameter binding

Every hash input starts with `PK.seed′ = Trunc16(SHA-256(PK.seed ∥ ADRS(9) ∥ ENC))`, where ENC encodes
every parameter. FIPS 205 instead relies on an algorithm identifier outside the scheme. The encoding tests and Lean theorem `BSlhDsa128.Params.enc_injective` establish distinct encodings for distinct valid parameters. Section 6 explains the binding.

### 5.9 Choices not taken

| Choice | Reason |
| --- | --- |
| SHA-512 | FIPS 205 uses it at categories 3 and 5 only, where SHA-256 falls short against multi-target attacks, and keeps SHA-256 at category 1. On Solana `sol_sha256` is always available, while the SHA-512 syscall depends on a feature gate, at the same price per call ([REFERENCES](REFERENCES.md#cost-of-a-sha-256-call)). |
| 20-byte values (n = 20), as in leanSPHINCS | They serve a level above category 1: leanSPHINCS claims 159 bits. At that level no set fits one 4,096-byte transaction; the smallest signature found is 4,488 bytes, at a budget of 2^17 signatures (about 131,000) (computed by a parameter search with the formula of section 3). |
| PORS+FP, forced pruning | The verifier would need new logic for the Octopus authentication set, and no proof covers PORS+FP combined with WOTS+C and the other changes of this scheme ([REFERENCES](REFERENCES.md#porsfp-forced-pruning)). |
| WOTS chains of two lengths in one key | No published analysis combines chains of several lengths with the WOTS+C target sum. |
| Packed addresses, shorter for some types | Shortening a slice saves units only when its `max(10, ⌊bytes/2⌋)` charge falls. Each type would need its own layout and its own injectivity argument. PK.seed′ binds the parameters with one call per verification. |
| Stateful schemes (XMSS, LMS) | Two signatures from one one-time key enable forgeries of any message, and a key restored from a backup or copied to a second device can produce them (SP 800-208, [REFERENCES](REFERENCES.md#nist-sp-800-208-recommendation-for-stateful-hash-based-signature-schemes)). A stateless scheme past its budget loses security gradually instead. |
| WOTS with w = 32 or 64 (lgw 5 or 6) | WOTS signatures 192 or 320 bytes shorter, but more verifier hash calls: 604 or 908 against 430 at the mean of 2^17.91 attempts, 522 or 756 against 386 at the maximum mean of 2^24 attempts allowed by SPEC (computed with the hash-call formula of SPEC, with the trees and FORS of B-SLH-DSA-128). A larger loss in the WOTS reduction of Hülsing and Kudinov, which loses a factor w: 5 or 6 bits against 4 for w = 16 ([REFERENCES](REFERENCES.md#recovering-the-tight-security-proof-of-sphincs)). |

## 6. Parameter binding

Parameter binding derives the seed used by every verification hash from the public seed and all scheme parameters: `PK.seed′ = Trunc16(SHA-256(PK.seed ∥ ADRS(9) ∥ ENC))`. ENC is the 13-byte encoding of d, h_0, h_1, q_0, q_1, k, a, fq, z, lgw, l and T. This makes the parameter choices part of the public key's cryptographic identity ([Parameter binding](SPEC.md#parameter-binding)).

The 12-byte address ADRS(9) separates this derivation from other hash uses. The encoding tests and Lean theorem `BSlhDsa128.Params.enc_injective` establish injectivity for valid parameters. A verifier derives PK.seed′ from the public key; accepting a value supplied alongside a signature would bypass that binding. Independent, uniform SK.seed, SK.prf and PK.seed are required for each key. Keys sharing PK.seed would share addresses and lose log2 M bits of multi-target margin among M such keys.

The one-call cost separates this key from the same seeds used with other parameters, whether in another implementation or a neighboring variant. Without binding, a signature of this key could become a forgery under those parameters when the top tree remains the same.

| Other parameters from the same seeds | Without binding |
| --- | --- |
| T = 128, same top tree | The signed top WOTS+C digits sum to 344; the other verifier asks for 352. Walking chains forward gives a chosen-value WOTS signature in about 2^104.4 evaluations at the median over keys and more than 2^102 for every sampled key. Grafting a lower tree then gives a universal forgery at about 2^104, versus the 2^127.8 estimate for this scheme. |
| T = 114 | The corresponding median is 2^86.2 evaluations. |
| w = 64 key (l = 22, T = 333) | Shared seeds expose chain positions; the median forgery cost is about 2^21.7 evaluations. |

These costs use 1,000 random digit vectors, or 300 for T = 114 and w = 64, and the counting functions of `scripts/security_checks.py`. Binding also prevents keys made from the same seeds under different parameters from sharing hash targets. `BSlhDsa128.cross_set_forgery` states that a cross-parameter acceptance requires a collision of binding inputs or a second preimage of PK.root. The `neighbouring_sets_reject_each_other` test in `sign/tests/roundtrip.rs` checks five neighbors of each of two small test parameter sets: with the same PK.seed, their PK.root values differ and no signature verifies across them.

The derivation costs one SHA-256 call over 41 bytes and 131 compute units per verification, measured on the same signatures with and without it. It adds no signature bytes. Compute units are Solana's charge for execution work. A verifier can cache the derived seed for a recorded public key.

## 7. Multi-user and multi-target attacks

Every hash input starts with PK.seed′, uniform and independent for each key, and an address that
is distinct within the key. In the random-oracle model an evaluation then concerns one position of one
key, and attacking many keys or many positions at once gains nothing. This is the mitigation of Hülsing,
Rijneveld and Song, applied as in SPHINCS+ ([REFERENCES](REFERENCES.md#multi-target-attacks)).

- A key at its budget exposes about 2^42.5 hash outputs that a forger could target, each at its own position (computed).
- Two keys share PK.seed′ only if they share PK.seed, or by chance: about 2^−89 among 2^20 keys
  (about a million) (computed).
- The first 64-byte block of the message digest holds PK.seed′, its address, R and PK.root, so each digest
  attempt concerns one key, and a FORS+C search across many keys pays per key.
- Keys differ in how often their FORS instances happen to be reused. The most exposed of 2^20 keys (about
  a million) falls less than 0.002 bit below the figure of section 3; the most exposed of 2^40 keys (about 1.1 trillion), less than 0.004 bit (estimate,
  from a truncated Chernoff bound).

The Lean bounds cover one key, and U keys in a model that draws each key's hash outputs
independently, with an ideal randomiser (section 9.6).

## 8. Signer security

### 8.1 Randomiser

A context is an application-supplied byte string that separates signature uses. The randomiser is

`R = Trunc16(HMAC-SHA-256(SK.prf, rand ∥ outer ∥ 0x00 ∥ len(ctx) ∥ ctx ∥ M))`
([Randomiser](SPEC.md#randomiser)).

- Hedged signing mixes fresh randomness with a secret pseudorandom value so signatures remain unpredictable if either source remains sound. It is the default. On each call to `sign(ctx, msg, None)` that passes the context check,
  the signer requests 16 fresh bytes for `rand` from the operating system. If the source fails, it returns
  an error and no signature. `rand` is never stored or released.
- Deterministic signing, `rand = PK.seed` passed explicitly, exists for known-answer tests and for devices
  without a random source.
- SK.prf must be protected like SK.seed. With deterministic signing, SK.prf alone predicts the FORS
  instance and indices of any message. Its holder, without SK.seed, can then choose messages that the
  signer will place on one FORS instance. Each costs about 2^54 evaluations to find (2^(h+z));
  with about 15,000 such messages signed, a forgery costs about 2^68 evaluations in all, against 2^75 for SLH-DSA-SHA2-128s (computed with the formula of section 3). With hedged signing, a
  leaked SK.prf predicts nothing while `rand` stays secret.
- A random source that fails, even to a constant value, leaves hedged signing as strong as deterministic
  signing. Section 9.6 proves the deterministic bound for any fixed `rand`, and for hedged signing when
  no message is signed twice.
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

The exposure is large. At the budget each top-layer WOTS key signs its value about 4,096 times (2^34 operations, about 17.2 billion, over 2^22 keys), so one fault in
any of those operations is enough. A lower-layer key signs again with probability about 0.39 at the
budget (1 − e^−0.5, computed).
Published fault attacks on SPHINCS+ and SLH-DSA exploit this structure, among them software-only
Rowhammer against SLH-DSA in OpenSSL ([REFERENCES](REFERENCES.md#faults-during-signing)).

For every signature, the signer performs these checks:

1. compute P_0 a second time from SK.seed, sharing no intermediate value with the first computation, and
   compare;
2. when d = 2, repeat the same check for P_1;
3. after each counter search, recompute the WOTS+C digest for every counter from 0 to the one found, and
   check that it is the first that meets the sum;
   Sign the WOTS key above the compared P_j held in the signer’s own buffer; read its
   authentication path from the tree. A fault in the tree after comparison changes only
   the path, so step 4 withholds the signature;
4. verify the finished signature;
5. if a check fails, return no signature and erase the partial signature and the buffers listed in [Erasure](#83-erasure).

- The `b-slh-dsa-128-sign` signer crate runs the second computations and the re-scans with another assignment of hashes to
  SIMD lanes, so that a fault that repeats at the same lane and step does not hit both.
- A corrupted entry of the top-tree cache gives an authentication path that fails step 4.
- Cost: about 90% more CPU per signature, of which +54% for the second lower tree, +23% for the
  second FORS trees and +12% for the re-scans (measured with the `keytime` example on builds that add
  one check at a time). The signing times in the
  [README](../README.md#signing-and-key-generation) include the checks.
- Tests: `faulty_signature_is_withheld` (a corrupted cache makes signing fail),
  `second_computations_agree`, `counter_check_accepts_only_the_first_counter` and
  `changed_p1_path_is_rejected` in `sign/src/lib.rs`. The last test flips a tree node
  after comparison and expects no signature.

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
  rule, since a language such as Rust cannot erase them. A platform that needs them erased
  runs signing in threads or a process whose stacks it clears or discards.
- SHA-256 compression working variables, including its message schedule and state copies in
  the signer’s four-lane code and the SHA-256 library, are not erased. A platform that needs
  them erased uses that stack-clearing or disposal practice.
- The signature, the public key and the top-tree cache are public.

### 8.4 Side channels

What the design provides:

- Computations on secret values (secret values, chains, trees, HMAC) are fixed sequences of SHA-256
  compressions. SHA-256 has no data-dependent branches or memory indices, in software or with the ARMv8
  SHA-2 instructions that the signer uses when the CPU has them.
- The two counter searches take a time that depends on R, P_j and the counters found. For a signature the
  signer releases, all are public: R and the counters are in the signature, and every verifier recomputes
  P_j. An attempt costs one or two compressions according to the public lengths of the context and the
  message ([Signing](SPEC.md#signing)). A call that fails a check of section 8.2 returns no signature, so
  the values its searches took are not published; the timing of those calls has not been evaluated.
- The FORS instance, the trees and the cache entries that a signature uses follow from its message digest,
  which is public.

Not covered: power and electromagnetic leakage (for instance of the hashes that take SK.seed with a known
address), other microarchitectural leakage, memory-corruption attacks such as Rowhammer, and faults
beyond section 8.2. No side-channel evaluation of the signer on hardware has been made.

## 9. Implementation assurance

### 9.1 Reference verifier

`scripts/ref_verify.py` implements verification from the text of SPEC, not from the Rust code, with the
Python standard library only. It accepts the vectors with exactly the number of hash calls each states,
and rejects 872 changed inputs (measured: `python3 -I scripts/ref_verify.py vectors/vectors.jsonl`).
Copies of it with one planted error each (no binding, index 0 in ADRS(9), T read little-endian) reject
every vector.

### 9.2 Test vectors

`vectors/vectors.jsonl` holds five vectors: B-SLH-DSA-128 and four small test parameter sets that
exercise one layer, quaternary FORS levels and other Winternitz bases. They are signed deterministically
(`rand = PK.seed`) and checked by the Rust tests and by the reference verifier. To regenerate them:

    cargo run --release -p b-slh-dsa-128-sign --example vectors > vectors/vectors.jsonl

### 9.3 Tests

`cargo test` runs:

- the encoding tests: layout, injectivity, every field changes the encoding;
- round trips on the small sets with negative cases: a flipped bit in every position of a signature, a
  shorter or longer signature, another message, context or key, a context of 256 bytes;
- binding and rejection of invalid parameter encodings (section 6);
- the vector count and set order, and a byte comparison of the four small vectors;
- that signing runs exactly one verification, its final check;
- the signer's checks (section 8.2).

`cargo test -- --include-ignored` adds round trips on B-SLH-DSA-128 and a byte comparison of
its vector.

### 9.4 Differential testing

A differential harness, not part of this repository, compared the verifier with an untuned verifier and
with a model of the specification on 1,087,050 cases: B-SLH-DSA-128, small test parameter sets, random shapes and
digit sums, random byte strings and invalid parameter sets. It compared the decision, every hash input in
order and the number of hash calls: no disagreement. Fifteen planted errors, each applied alone to a run
of 164,987 cases, were all detected, with 12 to 150,843 disagreeing cases each. A second harness, written
separately with its own model of the specification, ran 1,411,119 cases with no disagreement and no
panic.

### 9.5 Memory safety and panics

- The `b-slh-dsa-128` verifier crate is `no_std` and does not allocate. Its only `unsafe` code is in the two functions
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
- parameter binding: distinct valid parameter sets have distinct encodings; a key's signature accepted under
  other valid parameters yields a collision of the two binding inputs or a second preimage of PK.root
  (a deterministic statement, with no probability);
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
  specification's verification for the parameters it is given (false for a parameter encoding that is not
  canonical); with the parameters of B-SLH-DSA-128 it returns exactly the specification's result;
- a random-oracle bound, for one key and a classical adversary: with SHA-256 modeled as a random
  oracle, a public key from the real WOTS+C counter searches, and a signer that draws a uniform R per
  new (context, message), returns its first answer for a repeated one and runs one message-counter
  search, an adversary with Q hash queries and
  q signing queries wins by outputting a new accepted (context, message, signature) triple with
  probability at most (3Q + 2·hashCalls)·2^−128 + (Q + 1)·ε(q). At q ≤ 2^34 (about 17.2 billion), the bound is (13Q + 3441)·2^−130. The coefficient of Q is about 2^−126.3 in this model, against the 2^−127.8 estimated best-known attack work factor of section 1;
- the corresponding bound for the translated Rust verifier is (13Q + 3441)·2^−130;
- with probability 1, every signature returned by the full specification game matches the signer output and is accepted by the specification verifier and, when the message fits a Rust slice, by the translated Rust verifier;
- with both search limits at 2^32 attempts, WOTS+C search failure has probability at most 2^−16348. The probability of a win or search failure is at most (13Q + 3441)·2^−130 + 2^−8157. The game signer refuses a message when its counter runs out; SPEC moves to the next `outer`;
- with a fresh uniform R on every signing query, repeats included, the bound at q ≤ 2^34 is
  (9Q + 3441)·2^−130 + qQ·2^−128 + q(q − 1)·2^−129. When the adversary never asks twice for the same
  (context, message), on any path of its queries, the winning probability is that of the base game, at
  most (13Q + 3441)·2^−130;
- with the randomiser of SPEC, HMAC-SHA-256 keyed by a uniform and independent SK.prf whose two hash
  calls go to the oracle, at `outer` = 0 and q ≤ 2^34: (17Q + 3441)·2^−130 + q(q − 1)·2^−257 for
  deterministic signing, for any fixed `rand`, and for hedged signing when no (context, message) is
  asked twice; (13Q + 3441)·2^−130 + qQ·2^−128 + q(q − 1)·2^−128 + q(q − 1)·2^−257 for hedged signing
  with repeats. The qQ term bounds a fresh randomiser meeting an earlier adversary query; at q = 2^34 it
  brings the coefficient of Q to about 2^−94;
- for U keys, in a model that draws each key's hash outputs independently and shares the oracle
  during the attack, with the cached uniform R above and at most 2^34 signing queries per key:
  U·(13Q + 3441)·2^−130 + U(U − 1)·2^−128;
- the Solana program, translated by Charon and Aeneas: in a hand-written model of the Pinocchio runtime it
  terminates without panic and succeeds exactly when the instruction parses as SPEC "Solana program"
  describes, inline or staged, and the specification accepts the signature;
- the Rust signer, translated in part: 24 of its functions compute the specification's tree shapes,
  addressed inputs, WOTS+C search input, FORS secrets and chains with the executable SHA-256, the
  randomiser input and truncation around a hand-written HMAC model, and the authentication-path
  assembly. For every hash function and any behaviour of its untranslated signing code and random
  source, a signature that `sign` returns is accepted by the specification's verification under the
  signer's public key.

In these games Q counts the adversary's hash queries only, not key generation, signing or the final
verification.

Not machine-checked:

- that the Lean transcription of the specification says what SPEC says, which rests on reading and on the
  replay of the vectors; that Charon and Aeneas translate the Rust code faithfully; that `sol_sha256`, the
  signer's SHA-256 and HMAC code and the Pinocchio runtime behave as their hand-written models say;
- the number of hash calls that the Rust verifier makes, which the tests count;
- in the bounds: SHA-256 itself rather than a random oracle, quantum adversaries, the retry over `outer`,
  ordinary key generation for U keys on one shared oracle, and U-key bounds with the SPEC randomiser or a
  fresh R per query;
- the rest of the signer (key generation, its signing routine, parallel code, erasure and random
  source) and that signing terminates and succeeds; faults and side channels, message binding and the
  SBF build.

## 10. What is not claimed

- Not FIPS 205, and not a parameter set of FIPS 205 or of SP 800-230. Not FIPS-validated: no algorithm or
  module validation, no interoperability with SLH-DSA implementations.
- No proof of security in the standard model or for SHA-256 itself. The figures of sections 1 to 4 are
  heuristic estimates, as for the parameters of SLH-DSA. The Lean bounds (section 9.6) hold in the
  classical random-oracle model, for the games defined there.
- No proof in the quantum random-oracle model, and none for several keys generated on one shared oracle.
- Signatures are not unique: hedged signatures on the same message can differ or repeat. Replay protection
  uses a nonce or sequence number in the signed message rather than signature bytes.
  Against anyone without the key, unforgeability is strong: the bound of section 9.6
  counts a new signature of an already signed message as a forgery.
- No message binding beyond about 2^64 hash calls: the owner of a key can make one signature valid for two
  messages through a collision on a 16-byte node, as with SLH-DSA-SHA2-128s (FIPS 205 §11,
  [REFERENCES](REFERENCES.md#message-binding)).
- No 128-bit figure past the budget (section 4).
- No resistance to faults beyond one transient fault per operation, and none to side channels beyond
  section 8.4.
- The scheme, parameters and code have not received third-party review.

## 11. Reporting a vulnerability

Report vulnerabilities privately through the repository's security advisory feature ("Report a
vulnerability" in the Security tab), not in public issues.
