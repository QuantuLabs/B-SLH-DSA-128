# References

Annotated sources for B-SLH-DSA-128, a capped variant of SLH-DSA-SHA2-128s verified in one
Solana transaction. Each entry says what the source is, which of its facts the project uses,
and how the project relates to it: adopted, adapted, not taken (with the reason), or an attack
to defend against. Repositories are cited at a commit, with the figures and statuses published
there on 18 December 2026. Links to the IACR ePrint archive (eprint.iacr.org) are those cited by
the authors or by other primary documents. That archive, like the ACM and IEEE pages behind three
DOIs, refuses automated clients, so the link check of this file does not reach them; the DOIs
themselves resolve. A DOI is given wherever the paper has one.

## Design decisions and their sources

| Decision | Sources |
| --- | --- |
| Base set `B34_37C`: category 1 target (best known attack about 2^127.8 SHA-256 evaluations) up to 2^34 signatures per key (about 17.2 billion), hypertree layers of height 13 and 22, 3,692-byte signature, 430 verifier hash calls | FIPS 205, SP 800-230, SPHINCS+C, Qin–Sun–Zheng |
| Second set `B32_37`: a cap of 2^32 signatures (about 4.3 billion) for half the key generation, the same signature size, 426 verifier hash calls ([SPEC](SPEC.md#parameter-sets)) | the same |
| SHA-256 with 16-byte values, category 1, as in SLH-DSA-SHA2-128s | FIPS 205, Agave cost model |
| WOTS+C and FORS+C, with FORS+C generalised to z zero bits | SPHINCS+C |
| Hash inputs without the padding block and with a 12-byte address; four children per call on lower tree levels | SPHINCS+ specification, Agave cost model |
| Hedged signing by default, deterministic signing with PK.seed | FIPS 205 |
| Checks of the signer's work before release: values computed twice, counter searches re-scanned, signature verified | Castelnovi–Martinelli–Prest, Genêt, Boy et al. (SLasH-DSA), SHRINCS |
| Not taken: PORS+FP. It needs new verifier logic, and no proof covers its combination with this scheme | Abri–Katz |
| Not taken: BGS-CC. A preprint without review | Ren–Yu |
| Not taken: constant-sum and top-of-hypercube encodings. WOTS+C reaches the same goal with the SPHINCS+C analysis | Zhang–Cui–Yu, Khovratovich–Kudinov–Wagner |
| Not taken: stateful schemes. The scheme stays stateless | SP 800-208, SHRINCS |

## 1. Standards and NIST drafts

### FIPS 205, Stateless Hash-Based Digital Signature Standard
NIST, 13 August 2024. <https://csrc.nist.gov/pubs/fips/205/final> ·
<https://doi.org/10.6028/NIST.FIPS.205>

- SLH-DSA-SHA2-128s (Table 2): n = 16, h = 63, d = 7, h′ = 9, a = 12, k = 14, lg w = 4, m = 30,
  category 1, 32-byte public key, 7,856-byte signature. The sets are designed for up to 2^64
  signatures per key (about 18 billion billion). Verifying 128s takes about 2,100 SHA-256 calls on
  average, counted from these parameters.
- §11.2.1: each SHA-256 tweakable hash pads PK.seed with zeros to a 64-byte block and adds a
  22-byte compressed address.
- Signing is hedged with a fresh random value; the deterministic variant uses PK.seed in its place.
- Relation: adopted as the base. Structure, hash function, n and category are unchanged, and
  hedged signing and its deterministic variant are kept. The cap, WOTS+C, FORS+C, the layout of
  hash inputs and the parameter binding differ ([SPEC](SPEC.md)).

### FIPS 180-4, Secure Hash Standard (SHS)
NIST, August 2015. <https://doi.org/10.6028/NIST.FIPS.180-4>

- SHA-256 (§6.2) compresses the message padded to whole 64-byte blocks: a 1 bit, zeros, then the
  message length in 64 bits (§5.1.1). The digest is 32 bytes.
- Relation: adopted. SHA-256 is the scheme's only primitive, and `Trunc16` keeps the first 16 bytes of
  its digest ([SPEC](SPEC.md#conventions)). On Solana a call is priced by its input slices and their
  length, not by blocks ([Cost of a SHA-256 call](#cost-of-a-sha-256-call)).

### FIPS 198-1, The Keyed-Hash Message Authentication Code (HMAC)
NIST, July 2008. <https://doi.org/10.6028/NIST.FIPS.198-1>

- HMAC(K, text) = H((K0 ⊕ opad) ∥ H((K0 ⊕ ipad) ∥ text)), where K0 is the key padded with zeros to the
  block size of H, 64 bytes for SHA-256, or hashed first if it is longer (§4).
- Relation: adopted as in FIPS 205, whose PRF_msg is HMAC-SHA-256 truncated to n bytes in the SHA2
  sets of category 1: the randomiser R is the first 16 bytes of HMAC-SHA-256 keyed with SK.prf
  ([SPEC](SPEC.md#randomiser)). The Lean bound replaces it with a uniform R
  ([LEAN.md](../LEAN.md#not-proved)).

### NIST SP 800-230 (initial public draft), Additional SLH-DSA Parameter Sets for Limited Signature Use Cases
Dustin Moody, Quynh Dang. NIST, 13 April 2026. Comments were due 12 June 2026, were accepted
until 17 June and are published; no final version as of 18 December 2026.
<https://csrc.nist.gov/pubs/sp/800/230/ipd> · <https://doi.org/10.6028/NIST.SP.800-230.ipd>

- Six sets, SHA2 and SHAKE at categories 1, 3 and 5, each limited to 2^24 signatures per key
  (about 16.8 million) and "not approved for general-purpose use". 128-24 (Table 1): n = 16,
  h = 22, d = 1, h′ = 22, a = 24, k = 6, lg w = 2, m = 21, 32-byte public key, 3,856-byte
  signature. The 192-24 and 256-24 signatures take 7,752 and 14,944 bytes.
- The sets are meant for signing software, firmware and certificates. Users must assess the
  devices sharing a key, the signing rate and the key lifetime, and must not use the sets if the
  limit cannot be guaranteed (§3). Caching some levels or the whole hypertree is permitted. The
  draft has no security-analysis section.
- Verifying SLH-DSA-SHA2-128-24 takes 278.5 hash calls on average, counted from Table 1: 2 for
  the message digest, 150 for FORS, 1 for the FORS key, 102.5 chain steps, 1 for the WOTS key
  and 22 for the path.
- In the layout of this project's benchmark, a 3,692-byte signature makes a 3,940-byte
  transaction ([README](../README.md#the-numbers)). A 3,856-byte signature would make 4,104 bytes,
  8 more than a v1 transaction allows.
- Relation: the same direction, a cap that shrinks the hypertree, with standard components only.
  Each at its own cap, SLH-DSA-SHA2-128-24 makes fewer hash calls than `B34_37C`: 278.5 on
  average against 430, although most of its calls hash 58 more bytes (the padded seed and a
  22-byte address). It gives up capacity, size and signing time: 2^24 signatures (about 16.8
  million) against 2^34 (about 17.2 billion, 1,024 times more), a signature too large for one v1
  transaction in this layout, and about 300 million hashes per signature even with stored nodes
  (Cisco's comment, below) against about 12.7 million SHA-256 compressions for `B34_37C`, checks
  included (computed with `scripts/params.py --named`). `B34_37C` gives up the standard: it is not a
  NIST parameter set, and WOTS+C, FORS+C and its other changes have no NIST review
  ([SECURITY](SECURITY.md#5-differences-from-fips-205)).
- Background cited by the draft: Kölbl and Philipoom, "A note on SPHINCS+ parameter sets", 2022,
  <https://eprint.iacr.org/2022/1725>; Fluhrer and Dang, "Smaller sphincs+", 2024,
  <https://eprint.iacr.org/2024/018>; Fenner's request for feedback on the NIST pqc-forum, 2025,
  <https://groups.google.com/a/list.nist.gov/g/pqc-forum/c/vtMTuE_3u-0>, and his search tool
  <https://github.com/chrisfenner/slh-dsa-rls> (commit 375c69e). Dang's NIST talk of 25 September
  2025 states the plan to standardize the 2^24 sets and asks whether limits of 2^30 (about 1.1
  billion) or 2^16 (about 65,500) are wanted:
  <https://csrc.nist.gov/csrc/media/presentations/2025/sphincs-smaller-parameter-sets/sphincs-dang_2.2.pdf>

### Public comments on SP 800-230
NIST, 2026, 18 comments.
<https://csrc.nist.gov/files/pubs/sp/800/230/ipd/docs/sp800-230_ipd_comments_received.pdf>

- NSA sees no use case, since ML-DSA and stateful hash-based signatures are already in CNSA 2.0.
  The sets "precisely hit the security target ... any overuse will immediately lead to a
  security degradation"; it asks for a margin and for removal of the caching paragraph.
- Google recommends the sets for firmware signing: their signing cost makes accidental overuse
  "highly unlikely", and security "degrades gracefully". AWS notes that FORS makes the loss past
  2^24 signatures (about 16.8 million) slow. MTG asks for sets limited to 2^16 signatures (about
  65,500); PQShield finds 2^24 (about 16.8 million) high for some uses.
- Cisco (Fluhrer): storing tree nodes with the key speeds up signing 1.8 to 4.7 times. One 128-24
  signature costs 1,460 million hashes without stored nodes and about 300 million with them. He
  proposes a level-1 set of 3,664 bytes that verifies in 299 hashes, against 3,856 bytes and 311
  hashes in his count.
- No comment proposes WOTS+C or FORS+C.
- Relation: the risk this project accepts, a cap past which security declines gradually
  ([SECURITY](SECURITY.md#4-past-the-budget)).

### draft-kousidis-lamps-x509-slhdsa-fewsigs-00
K. Bashiri, F. Knopp (BSI), S. Kousidis (TH Köln), D. Van Geest (CryptoNext Security), S. Gazdag
(genua). IETF individual draft, intended for the Standards Track, 16 December 2026.
<https://datatracker.ietf.org/doc/draft-kousidis-lamps-x509-slhdsa-fewsigs/> ·
<https://github.com/spec-workbench/x509-slhdsa-fewsigs> (commit 9203419)

- X.509 algorithm identifiers for the SP 800-230 sets, updating RFC 9909 for their limit of 2^24
  signatures (about 16.8 million).
- "A relying party cannot detect that the limit has been exceeded: neither a certificate nor a
  signature reveals how many signatures have been generated with a key, and a forgery made
  possible by exceeding the limit is indistinguishable from a genuine signature." Keys that sign
  on demand (TLS, OCSP) MUST NOT use the sets unless the count is reliably bounded below the
  limit, and cached values must be protected against modification. Its examples put an OCSP
  responder at the limit within 28 minutes to 19 days.
- Relation: the same risk holds here. A wallet also signs on demand, but its owner sets the pace
  ([SECURITY](SECURITY.md#4-past-the-budget)).

### NIST SP 800-208, Recommendation for Stateful Hash-Based Signature Schemes
NIST, October 2020. <https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-208.pdf>

- Approves LMS, HSS, XMSS and XMSS^MT. Two messages signed with one one-time key make forgeries
  of arbitrary messages feasible (§1.2). Keys and signatures must be generated in hardware
  modules that never export the private key, even encrypted.
- Relation: not taken. The scheme stays stateless, so a key restored from a backup cannot reuse
  a one-time key.

### RFC 2119 and RFC 8174, requirement key words (BCP 14)
S. Bradner, "Key words for use in RFCs to Indicate Requirement Levels", RFC 2119, March 1997,
<https://www.rfc-editor.org/rfc/rfc2119> · B. Leiba, "Ambiguity of Uppercase vs Lowercase in RFC 2119
Key Words", RFC 8174, May 2017, <https://www.rfc-editor.org/rfc/rfc8174>

- MUST and MUST NOT state absolute requirements and prohibitions, SHOULD and SHOULD NOT
  recommendations, MAY an option. RFC 8174 adds that the words carry these meanings only in capitals.
- Relation: adopted. SPEC uses the key words in capitals with these meanings
  ([SPEC](SPEC.md#conventions)).

## 2. The SPHINCS+ line

### The SPHINCS+ Signature Framework
Bernstein, Hülsing, Kölbl, Niederhagen, Rijneveld, Schwabe. ACM CCS 2019, pp. 2129–2146.
<https://doi.org/10.1145/3319535.3363229> · <https://sphincs.org/data/sphincs+-paper.pdf> ·
specification version 3.1 (Aumasson et al., 10 June 2022):
<https://sphincs.org/data/sphincs+-r3.1-specification.pdf>

- The construction kept here: a hypertree of WOTS+ keys that certify FORS keys, with every hash
  keyed by PK.seed and an address.
- Specification §9.3.3: the probability that a new digest selects FORS positions already revealed
  by q signatures. [SECURITY](SECURITY.md#3-the-bound-term-by-term) uses this sum, multiplied by
  the chance that z digest bits are zero.
- Specification §7.2.2: PK.seed is padded to a full SHA-256 block so that an implementation can
  reuse the hash state after the first block. Caching that state speeds up signing, key
  generation and verification about 2 times (conduition,
  <https://github.com/conduition/slh-experiments>, commit 94bc2f5).
- Relation: structure and security formula adopted. The padding is dropped: a Solana syscall
  hashes each input from the start, so the padding block adds bytes and saves nothing.

### Recovering the Tight Security Proof of SPHINCS+
Hülsing, Kudinov. ASIACRYPT 2022, pp. 3–33. <https://doi.org/10.1007/978-3-031-22972-5_1>

- The tight proof of SPHINCS+ had a flaw in its WOTS part, found in 2020 by Kudinov, Kiktenko and
  Fedorov. This paper defines WOTS-TW, proves it, and recovers almost the same bound, losing a
  factor w (usually 16). FIPS 205 refers to it for the security strength of SLH-DSA.
- An EasyCrypt proof of that bound: Barbosa, Dupressoir, Hülsing, Meijers, Strub, "A Tight
  Security Proof for SPHINCS+, Formally Verified", ASIACRYPT 2024, pp. 35–67,
  <https://doi.org/10.1007/978-981-96-0894-2_2>.
- Relation: the proof that a reduction for this scheme would extend. No reduction covers this
  scheme ([SECURITY](SECURITY.md#10-what-is-not-claimed)); the Lean bound of this repository holds
  in the random-oracle model, for one key ([LEAN.md](../LEAN.md#security-bound)).

### SPHINCS+C: Compressing SPHINCS+ With (Almost) No Cost
Hülsing, Kudinov, Ronen, Yogev. IEEE S&P 2023, pp. 1435–1453.
<https://doi.org/10.1109/SP46215.2023.10179381> · <https://eprint.iacr.org/2022/778>

- WOTS+C removes the checksum chains: the signer grinds a counter until the digit sum hits a fixed
  target. FORS+C removes the last FORS tree: the signer grinds until that tree's index is 0.
- Adopted: WOTS+C, with the target set for the verifier. In both sets the verifier walks 136
  chain steps per WOTS signature, against 240 at the most likely sum, the target SHRINCS uses,
  and 267 on average for 128s with its checksum (Blockstream's model, section 4).
- Adapted: FORS+C generalised to z zero bits of the digest (z = 19 in both sets). The signer's
  work replaces part of the few-time security.

### Extending the SPHINCS+ Framework: Varying the Tree Heights and Chain Lengths
Qin, Sun, Zheng. ASIACRYPT 2026, pp. 65–94, published 2 December 2026.
<https://doi.org/10.1007/978-3-032-45179-8_3>

- Allows trees of different heights on different layers and chains of different lengths, with a
  reduction showing that the SPHINCS+ security proof extends to them. Also applies the technique
  to schemes for fewer than 2^64 signatures (about 18 billion billion).
- Adopted for heights: `B34_37C` has a bottom layer of height 13 and a top layer of height 22. The
  top tree depends on the key only, so the signer may build it once and cache it ([SPEC](SPEC.md),
  "Signing"; SP 800-230 permits the same). The bottom tree is rebuilt for each signature. All
  chains keep one length.

### Constant-sum and top-of-hypercube encodings
- Zhang, Cui, Yu, "Revisiting the Constant-Sum Winternitz One-Time Signature with Applications to
  SPHINCS+ and XMSS", CRYPTO 2023, pp. 455–483, <https://doi.org/10.1007/978-3-031-38554-4_15>.
  WOTS+ with a constant-sum encoding is size-optimal among tree-based one-time signatures; in
  SPHINCS+ and XMSS it gains some signing time and size. Its SPHINCS+ variant, SPHINCS-α, was a
  round-1 submission to NIST's call for additional signatures:
  <https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents/round-1/spec-files/sphincs-alpha-spec-web.pdf>
- Khovratovich, Kudinov, Wagner, "At the Top of the Hypercube – Better Size-Time Tradeoffs for
  Hash-Based Signatures", CRYPTO 2025, pp. 93–123, <https://doi.org/10.1007/978-3-032-01887-8_4>.
  A lower bound on verification cost at a given signature size, and encodings into the top layers
  of a larger hypercube, with collisions that are hard to find: 20% to 40% lower verification
  cost at the same size and security, for SPHINCS+ and XMSS.
- Relation: not taken. WOTS+C with a low target already cuts the verifier's chain steps, by
  grinding, and shares the SPHINCS+C analysis with FORS+C; another encoding would need its own
  proof within this scheme.

## 3. Smaller few-time layers, not taken

### PORS+FP: forced pruning
Abri, Katz, "Shorter Hash-Based Signatures Using Forced Pruning", CRYPTO 2026, pp. 573–602.
<https://doi.org/10.1007/978-3-032-35398-6_19> · <https://eprint.iacr.org/2025/2069> (revised
17 June 2026) · tool: <https://github.com/MehdiAbri/PORS-FP> (commit bdf38ee)

- Builds on Aumasson and Endignoux, "Improving Stateless Hash-Based Signatures", CT-RSA 2018,
  pp. 219–242, <https://doi.org/10.1007/978-3-319-76953-0_12>: PORS, a more secure variant of
  HORS, and Octopus, which removes redundant nodes from the authentication paths of a tree.
- One large tree replaces the k FORS trees. The signer opens k leaves and grinds until their
  shared (Octopus) authentication set has at most m_max nodes, as Blockstream's model describes
  it. The abstract reports gains over SPHINCS+C in all respects and signatures up to 20% smaller
  than the Fluhrer–Dang sets.
- The tool's example (n 16, w 16, h 12, d 2, t 512, k 17, q 1024, m_max 118): 3,492 bytes, 13.7%
  smaller, 728 verifier hash calls (2.4% fewer), signing 1.6% slower. SHRINCS estimates that
  SPHINCS+C or PORS+FP would make its stateless signatures about 15% smaller at a budget of 2^40
  signatures (about 1.1 trillion).
- Relation: not taken. The verifier would need new logic for the Octopus path, and no proof
  covers PORS+FP combined with WOTS+C and the other changes of this scheme.

### BGS-CC: guarded sharing
Ren, Yu (Tsinghua University), "Shorter Hash-Based Signatures via Guarded Sharing in a DAG
Model". ePrint 2026/2502, preprint posted 17 October 2026. <https://eprint.iacr.org/2026/2502>

- The abstract reports complete signatures of 2,228 bytes at 128-bit security for 2^24
  signatures (about 16.8 million), an improvement on BPORS-C+BFP, and calls BGS-CC the first
  SPHINCS-based stateless signature shorter than ML-DSA-44 (2,420 bytes). Blockstream's parameter
  search already covers it (`docs/bgs_cc.md` in SPHINCS-Parameters).
- Relation: not taken. A preprint, without peer review or independent analysis yet.

## 4. Hash-based signatures for blockchains

### SHRINCS (BIP 363, draft)
conduition, Ethan Heilman, Mikhail Kudinov, Oleksandr Kurbatov, Jonas Nick, remix7531. BIP 363,
status Draft, assigned 15 December 2026, version 0.2.0.
<https://github.com/SHRINCS/shrincs-bip/blob/dc21029/SHRINCS.md> · pull request to bitcoin/bips,
open: <https://github.com/bitcoin/bips/pull/2407> · introduction by Jonas Nick, 11 December 2025:
<https://delvingbitcoin.org/t/shrincs-324-byte-stateful-post-quantum-signatures-with-static-backups/2158>

- A stateful path (548 to 4,615 bytes) with a stateless SLH-DSA fallback for a budget of 2^40
  signatures (about 1.1 trillion), 5,777 bytes, on SHA-256 at category 1. Verification costs 255
  to 509 SHA-256 compressions on the stateful path and 467 to 2,792 on the stateless one, where
  BIP-340 costs about 127. The signer controls the stateless spread.
- Claims EUF-CMA only, with the analysis in progress: no SUF-CMA, no BUFF properties, and message
  binding at about 2^70 compressions (about 1.2 × 10^21).
- Keeps FIPS 205 algorithms, although SPHINCS+C or PORS+FP would be about 15% smaller, to reuse
  SLH-DSA implementations and analysis. The construction was first sketched in an appendix of
  Kudinov and Nick, "Hash-based Signature Schemes for Bitcoin", 2025,
  <https://eprint.iacr.org/2025/2203>.
- Relation: the closest design goal (SHA-256, 16-byte values, a stateless signature under a
  budget). This project makes the other choice on SPHINCS+C, because a Solana verifier pays for
  every call. Like SHRINCS, it claims unforgeability only.

### SPHINCS-Parameters
Blockstream Research. <https://github.com/BlockstreamResearch/SPHINCS-Parameters> (commit b84af7a)

- The cost and security model behind SHRINCS: SLH-DSA, WOTS+C, FORS+C, PORS+FP, BGS-CC and
  stateful variants, with an explorer for budgets from 2^20 signatures (about 1 million) to 2^60
  (about 1.15 billion billion). Costs count SHA-256 compressions, with the PK.seed block compressed
  once.
- Verifying 128s costs 2,193 compressions; WOTS with a checksum at w = 16 walks 267.12 chain steps
  on average. Its WOTS+C target is the middle of the digit-sum distribution, where grinding is
  cheapest: at w = 16 its verifier walks 240 steps.
- For 2^40 signatures (about 1.1 trillion) the set it proposes, (h, d, k, a, w) = (45, 5, 10, 13,
  16), has 5,776-byte signatures and verifies in 1,578 compressions, 0.72 times the cost of 128s.
- Relation: the reference model for grinding and costs. This project counts calls and bytes
  instead of compressions, because Solana prices a call by its length.

### SPHINCS- (SPHINCS minus) for the EVM
lfglabs-dev. <https://github.com/lfglabs-dev/SPHINCS-> (commit 2a40d0a) · write-up of 12 June
2026: <https://ethresear.ch/t/sphincs-minus-efficient-stateless-post-quantum-signature-verification-on-the-evm/25165>

EVM-optimised variants of SLH-DSA with WOTS+C and FORS+C (keccak256 for C7 and C13), with the
SP 800-230 128-24 set for comparison. Research prototype, not audited. README figures:

| Variant | h | d | a | k | w | Signature | Signer hashes | Verify gas |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| C7 | 24 | 2 | 16 | 8 | 8 | 3,704 B | 4.3 million | 127K |
| C11 | 16 | 2 | 11 | 13 | 8 | 3,976 B | 292,000 | 116K |
| C13 | 22 | 2 | 19 | 7 | 8 | 3,688 B | about 10 million | 105K |
| SLH-DSA-SHA2-128-24 | 22 | 1 | 24 | 6 | 4 | 3,856 B | about 1.07 billion | about 142K |

- The 128-24 tree has 2^22 leaves (about 4.2 million), fewer than its cap of 2^24 signatures
  (about 16.8 million), so leaves are reused and FORS carries the security. C13 is about 25%
  cheaper to verify than 128-24 at a similar size, with about 100 times less signing work. C11
  signs in 390 s on a Ledger Nano S+ secure element. The C13 and SHA2-128-24 verifiers are
  hand-modelled in Lean 4 (`verity/README.md`).
- Relation: the closest prior art, the same approach on another runtime. This scheme differs in
  SHA-256, mixed-arity trees and folded tree tops, chosen for Solana's cost model.

### leanSPHINCS
Ethereum Foundation. <https://github.com/ethereum/lean-sphincs> (commit 6d62508)

- FORS k = 17, a = 10; hypertree 20 + 5 + 5; WOTS+C with 40 chains, w = 16, target 375. 6,772-byte
  signature, 40-byte public key, about 80.9k gas to verify on Prague (900 Keccak-256 calls).
  Signing limits of 130,687 (standard) or 33,981,680 (automated) per key, not enforced by the
  reference signer and verifier. A 159-bit SUF-CMA claim (one user, classical adversary, random
  permutation model) with a Lean proof. "Under audit ... Do not use in production."
- Its security model counts bits as Kudinov, Wagner and Wambsgans, "The Exact Bit Security of
  Hash-Based Signatures", 2026, <https://eprint.iacr.org/2026/2626>.
- Relation: its bits are counted in another model, and in another way, than the random-oracle bound of
  this repository ([LEAN.md](../LEAN.md#security-bound)), so the two figures do not compare. A
  different trade-off: a low signing limit and Keccak-256 for the EVM.

## 5. Solana

### Transaction size: SIMD-0296 and SIMD-0385
- SIMD-0296, "Larger Transaction Size" (jacobcreech, apfitzge), status Review, created 28 May
  2025. Proposes 4,096-byte transactions and lists "untruncated Winternitz one-time signatures"
  among its motivations.
  <https://github.com/solana-foundation/solana-improvement-documents/blob/a00e2e2/proposals/0296-larger-transactions.md>
- SIMD-0385, "Transaction V1 Format" (same authors), status Activated, created 24 October 2025. A
  v1 transaction holds up to 4,096 bytes (1,232 for legacy and v0) and 64 accounts, and has no
  address lookup tables. A header mask replaces ComputeBudget instructions; an unset
  compute-unit limit means 0.
  <https://github.com/solana-foundation/solana-improvement-documents/blob/a00e2e2/proposals/0385-transaction-v1.md>
- On mainnet the feature `txv1aq4pp281K9um3tnPgkfX8UqtFT6wcVW3hNezGLL` ("SIMD-0385: Transaction
  V1" in Agave) is active since slot 447,120,000, the start of epoch 1035 (feature account read on
  18 December 2026, in epoch 1118).
- Relation: the limit the parameter sets are built for. This project's benchmark transaction is
  3,940 bytes for a 3,692-byte signature, 156 bytes under it.

### SIMD-0742, Increase TxV1 Size Limit to 8192 Bytes
Andrew Fitzgerald (Anza). Status Draft, created 30 November 2026.
<https://github.com/solana-foundation/solana-improvement-documents/blob/a00e2e2/proposals/0742-increase-txv1-size-limit.md>

- Raises the v1 limit to 8,192 bytes, motivated by up to 128 accounts. Agave master (commit
  c945db6) has no feature gate for it on 18 December 2026.
- Relation: not relied on. With it, a 7,856-byte SLH-DSA-128s signature would fit one transaction
  with about 300 bytes to spare (table of SIMD-0759); its verification cost would not change.

### SIMD-0759, Typed Transaction Signers
Dean Little (Blueshift), Andrew Fitzgerald (Anza). Status Idea, created 8 December 2026.
<https://github.com/solana-foundation/solana-improvement-documents/blob/a00e2e2/proposals/0759-typed-transaction-signers.md>

- Transaction signers of several schemes, ML-DSA-44 first, checked by the validators themselves. A
  typed signer is a scheme byte, a bump byte, the public key and the signature, and costs one
  signature fee and 720 cost units whatever the scheme; version-2 transactions of up to 8,192
  bytes carry them. An ML-DSA-44 signer takes 3,734 bytes, which leaves about 360 of 4,096. PDA
  wallets with post-quantum schemes "are already viable today", but depend on an Ed25519 fee payer
  for liveness.
- Relation: this scheme serves that kind of wallet today: a program verifies the signature, and a
  classical key pays the fees. The [README](../README.md#throughput-on-solana) uses the
  typed-signer layout for the case where validators would check `B34_37C` themselves. It uses a
  164-byte version-1 System transfer with compute and data limits as a proxy for the message.
  Adding the 3,726-byte signer gives 3,890 bytes per transfer against 3,898 for ML-DSA-44 (computed).

### Cost of a SHA-256 call
Agave, master at commit c945db6.
<https://github.com/anza-xyz/agave/blob/c945db6/program-runtime/src/execution_budget.rs#L236-L256> ·
<https://github.com/anza-xyz/agave/blob/c945db6/syscalls/src/lib.rs>

- `sha256_base_cost` 85, `sha256_byte_cost` 1, `mem_op_base_cost` 10. A `sol_sha256` call costs 85
  plus, for each input slice, the larger of 10 and half its length in bytes. Keccak-256, Blake3
  and SHA-512 cost the same; `sol_sha256` and `sol_keccak256` are always available, the other two
  depend on feature gates.
- Relation: the cost model of the whole design. The number of calls counts first, then their
  length: hence no padding block, a 12-byte address, and on lower tree levels one call over four
  children instead of two calls over two.

### SIMD-0714, vector intrinsics
cavey, frank, ben, Philip Taffet (Jump), Dean Little (Blueshift), Joe Caulfield (Anza). Pull
request open, file status Draft, created 28 October 2026.
<https://github.com/solana-foundation/solana-improvement-documents/pull/714>

- Sixteen 512-bit vector registers for programs. Its measurements: Keccak-f[1600] from 11,824 to
  988 units per permutation, Falcon-512 verification from 182,738 to 21,394 units.
- Relation: no effect here, since `sol_sha256` is unchanged. If adopted, Falcon-512 would verify
  for fewer units than this scheme (55,644 for `B34_37C`).

### Anza's post-quantum prototype cluster
Anza. Blog post by Sam Kim, "Solana's Post-Quantum Path In the AI Era", 3 December 2026,
<https://www.anza.xyz/blog/solanas-post-quantum-path-in-the-ai-era> · Anza's post on X of 16
December 2026, cited by date.

- An Agave prototype in which validators check post-quantum transaction signatures natively, as
  they check Ed25519 signatures today. The blog post describes a private cluster of 8 validators
  and 2 load generators, without the hardware: with Falcon-512 signing transactions, block data
  (shreds) and gossip, a run on 1 December 2026 averaged about 18,400 transactions per second.
- The post on X reports 21,000 simple transfers per second with ML-DSA-44 and 11,000 with
  SLH-DSA-SHA2-128s, both signing shreds with Ed25519 as SIMD-0759 describes. Bytes set the limit
  there, at most 16k data shreds per block: "ML-DSA-44: 21k TPS at 3.9kB per transfer,
  SLH-DSA-128s: 11k TPS at 8kB per transfer. Twice the size, half the TPS".
- Relation: figures reported by Anza, not reproduced here. The
  [README](../README.md#throughput-on-solana) scales the ML-DSA-44 figure by bytes per transfer
  to estimate `B34_37C` with a typed signer at about 21,000 per second (computed:
  21,000 × 3,898 / 3,890).

## 6. Post-quantum verifiers on Solana

### SLH-DSA-SHA2-128s
All four verify the standard 7,856-byte signature over several transactions.

| Project (commit) | Compute units | Transactions | Status |
| --- | --- | --- | --- |
| [QuantuLabs/basalt](https://github.com/QuantuLabs/basalt) (5069ec1) | 345,284 to 373,615 per send on a local validator; 334,273 to 357,095 for SOL sends on devnet | 3 v1 transactions | Wallet, runs on mainnet |
| [vsmelov/qvault-solana](https://github.com/vsmelov/qvault-solana) (ab8a8f7) | verification 364,208 to 407,888; whole `execute` 374,543 to 418,233 (LiteSVM) | 9 to 10 legacy or v0 transactions | Research prototype, not audited |
| [qcommit/quantum-seal-wallet](https://github.com/qcommit/quantum-seal-wallet) (1c31c1a) | verification batch 498,313 to 539,508 on devnet | 12 legacy transactions | Devnet |
| [pqzk-labs/solana-pqzk-fullchain](https://github.com/pqzk-labs/solana-pqzk-fullchain) (5ec491b) | `finalize_sig`, verification and a write: mean 501,263, from 467,360 to 543,534 over 100 devnet runs (September 2025) | chunked uploads | Research code; paper ePrint 2025/1741 |

- [GGouris/qorveil](https://github.com/GGouris/qorveil) (b12dee3): devnet, unaudited, verification
  over several transactions, no compute units published.
- Relation: the baseline of the
  [README](../README.md#compared-with-other-post-quantum-signatures-verified-on-solana). `B34_37C`
  verifies in one transaction for 55,644 units (median, measured with `bash scripts/bench.sh`).

### Vector (Blueshift) and other schemes
<https://github.com/blueshift-gg/vector> (commit 43158f4). Accounts controlled by keys of any
supported scheme, one verifier program per scheme. Compute units of one signer's Verify and
Advance, measured in Mollusk:

| Verifier | Audit | Key | Signature | Compute units |
| --- | --- | --- | --- | --- |
| Ed25519 | in audit | 32 B | 64 B | 5.1K |
| ML-DSA-44 (FIPS 204) | in audit | 1,312 B | 2,420 B | 260K |
| Falcon-512 | none | 897 B | 666 B | 165K–175K |
| Winternitz, one signature per key | none | 41 B | 849 B | 36.9K |
| XMSS, 256 signatures per key | none | 41 B | 1,037 B | 38.3K |
| MAYO-2 | none | 2,928 B | 239 B | 429K |

- "Vector 2.0 is not deployed and no audit of it is complete." No SLH-DSA verifier is listed.
- Solana Winternitz Vault (Dean Little), <https://github.com/blueshift-gg/solana-winternitz-vault>
  (commit beb312c, moved from deanmlittle): one-time WOTS over Keccak-256 truncated to 224 bits.
  Each spend sends a chosen amount to one account and the remainder to a refund account. No
  compute units published.
- Relation: the comparison with other post-quantum schemes. `B34_37C` has a 32-byte key and a
  3,692-byte signature, verifies for 55,644 units, and is stateless up to 2^34 signatures (about
  17.2 billion).

## 7. Attacks and pitfalls

### Faults during signing
- Castelnovi, Martinelli, Prest, "Grafting Trees: A Fault Attack Against the SPHINCS Framework",
  PQCrypto 2018, pp. 165–184, <https://doi.org/10.1007/978-3-319-79063-3_8> ·
  <https://eprint.iacr.org/2018/102>. One faulted signature lets an attacker forge any message,
  and faulted signatures remain valid. Genêt, Kannwischer, Pelletier, McLauchlan, "Practical
  Fault Injection Attacks on SPHINCS", 2018, <https://eprint.iacr.org/2018/674>.
- Genêt, "On Protecting SPHINCS+ Against Fault Attacks", TCHES 2023(2), pp. 80–114,
  <https://doi.org/10.46586/tches.v2023.i2.80-114>. One random bit flip anywhere in signing can
  significantly lower security, and the faulty signature passes verification. Caching WOTS+
  values protects only marginally; the paper recommends redundancy checks.
- Boy, Purnal, Pätschke, Wilke, Eisenbarth, "SLasH-DSA: Breaking SLH-DSA Using an Extensible
  End-To-End Rowhammer Framework", arXiv 2509.13048, 16 September 2025, to appear at uASC 2026,
  <https://arxiv.org/abs/2509.13048>. Software-only Rowhammer gives universal forgeries against
  OpenSSL 3.5.1 for SHAKE-128f, SHA2-128s and SHAKE-192f, after 1 to 8 hours of hammering.
- SHRINCS states the rule for hardware at risk: compute intermediate roots twice, or compare them
  with cached copies.
- Relation: an attack the verifier cannot detect, defended in the signer: it computes the signed
  values twice, re-scans each counter search and verifies the signature before release
  ([SECURITY](SECURITY.md#82-fault-checks)). WOTS+C adds a second way to make one key sign twice,
  two different counters.

### SHA-256 at category 5
Perlner, Kelsey, Cooper, "Breaking Category Five SPHINCS+ with SHA-256", PQCrypto 2022,
pp. 501–522, <https://doi.org/10.1007/978-3-031-17234-2_23>

- The SHA-256 construction lacks distinct-function multi-target second-preimage resistance at
  category 5, an observation by Antonov; the paper turns it into a forgery about 40 bits below
  the claimed level. FIPS 205 (Appendix A) uses SHA-512 instead of SHA-256 in the category 3 and
  5 SHA2 sets because of the weaknesses found by this paper and others.
- Relation: no effect at category 1, where FIPS 205 keeps SHA-256, as this scheme does. A wider
  variant would have to switch to SHA-512.

### Multi-target attacks
Hülsing, Rijneveld, Song, "Mitigating Multi-target Attacks in Hash-Based Signatures", PKC 2016,
pp. 387–416, <https://doi.org/10.1007/978-3-662-49384-7_15>

- Defines multi-target notions of hash-function properties and the tightly secure XMSS-T. With
  many targets, breaking any one of them is cheaper by the number of targets. SPHINCS+ applies
  its mitigation by keying every hash call with PK.seed and an address (specification §8.1.1);
  FIPS 205 §4.2 uses a different address for each call of each function.
- Relation: defended the same way: every hash input starts with the key's bound seed and a
  12-byte address distinct within the key ([SECURITY](SECURITY.md#54-12-byte-addresses),
  [SECURITY](SECURITY.md#7-multi-user-and-multi-target-attacks)).

### Overuse of the cap
- The LAMPS draft and the SP 800-230 comments (section 1): a verifier cannot see overuse, a
  forgery after overuse looks genuine, and security declines from the first signature past the
  cap. Relation: accepted. [SECURITY](SECURITY.md#4-past-the-budget) gives the bits left past
  the cap and explains why a program can count onchain signatures but not offchain ones.

### Message binding
- FIPS 205 §11: SLH-DSA signatures are not message-bound. The key owner can make one signature
  valid for two messages through a collision on H_msg, cheaper than the claimed category for every
  set except the two 128f sets. FIPS 205 points to the BUFF transformation of Cremers, Düzlü,
  Fiedler, Janson, Fischlin, "BUFFing Signature Schemes Beyond Unforgeability and the Case of
  Post-Quantum Signatures", IEEE S&P 2021, pp. 1696–1714,
  <https://doi.org/10.1109/SP40001.2021.00093>.
- SHRINCS puts message binding at about 2^70 compressions (about 1.2 × 10^21).
- Relation: the same as SLH-DSA-128s, about 2^64 hash calls (about 18 billion billion) for a
  collision on one 16-byte node. The scheme claims unforgeability only
  ([SECURITY](SECURITY.md#10-what-is-not-claimed)).

## 8. Verification tools

### Charon
<https://github.com/AeneasVerif/charon> (0.1.324, commit 695be3d)

- Extracts a Rust crate, as rustc compiles it, into LLBC (low-level borrow calculus), the input of
  Aeneas. `proofs/scripts/extract.sh` runs it on `verify/` with its Aeneas preset and keeps the two hash
  functions opaque.
- Relation: used to translate the verifier, and trusted: the refinement proof assumes the translation
  is faithful ([LEAN.md](../LEAN.md#trusted-not-proved)).

### Aeneas
<https://github.com/AeneasVerif/aeneas> (nightly-2026.11.25-fb44cb4)

- Translates LLBC into Lean 4, where each Rust function becomes a function that returns its value or a
  failure (a panic, a failed bounds check, an integer overflow), and provides the Lean library these
  functions use. `proofs/scripts/extract.sh` writes the translation of `verify/` to
  `proofs/Fv/Extracted`.
- Relation: used to translate the verifier, and trusted: the refinement proof assumes the translation
  is faithful, and Lean imports the prebuilt Aeneas library without rechecking it
  ([LEAN.md](../LEAN.md#trusted-not-proved)).
