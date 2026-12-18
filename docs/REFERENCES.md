# References (annotated)

Scope: what matters for a verification-optimized, capped-signature SLH-DSA variant verified
inside a Solana sBPF program. Compiled 2026-12-18, second pass the same day (section 7).

How each number was checked (repository snapshots are named by short commit id):
- **[P]** confirmed in a primary source read in full during this compilation (a file on GitHub:
  spec, SIMD, BIP, README, source code). The file and line are given where it matters.
- **[S]** from a secondary source or from a search-engine summary of the primary page
  (ePrint, NIST, arXiv, Google Groups and ethresear.ch could not be opened from the build sandbox).
- **[U]** not verified.
- **[D]** derived here by arithmetic or inference from [P] numbers; not stated by any source.


## 1. Standards

### FIPS 205, Stateless Hash-Based Digital Signature Standard (SLH-DSA)
NIST, 13 August 2024. <https://csrc.nist.gov/pubs/fips/205/final> ·
<https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf>
- The baseline. SLH-DSA-SHA2-128s is `n=16, h=63, d=7, h'=9, a=12, k=14, lg_w=4, m=30` [P: the
  Table 2 copy in PyCryptodome `lib/Crypto/PublicKey/SLHDSA.py:164`], 7,856-byte signature [P: every
  Solana verifier README below], designed for 2^64 signatures per key [P: LAMPS draft below].
- Verification cost of 128s in the Blockstream model: 2,193 SHA-256 compressions on average [P:
  `SPHINCS-Parameters/document/content/4-candidate.tex`]. A WOTS-TW signature with w=16 costs the
  verifier 267.12 chain steps on average, not the 262 of the naive (w-1)·len/2 [P: `docs/model.md`].

### NIST SP 800-230 (initial public draft), Additional SLH-DSA Parameter Sets for Limited-Signature Use Cases
Quynh Dang, Dustin Moody. NIST, 13 April 2026; comments closed 12 June 2026.
<https://csrc.nist.gov/pubs/sp/800/230/ipd> · <https://doi.org/10.6028/NIST.SP.800-230.ipd>

Six sets, each limited to 2^24 signatures per key, "not approved for general-purpose use" [S].
No final version found as of this compilation [S]. Table 1 of the draft, as transcribed in
PyCryptodome (`lib/Crypto/PublicKey/SLHDSA.py:160-182`, commit a43666b) [P for the transcription;
the NIST PDF itself was not opened]:

| Set (SHA2 and SHAKE) | n | h | d | h' | a | k | lg_w | m | Signature | PK | SK |
|---|---|---|---|---|---|---|---|---|---|---|---|
| `SLH-DSA-*-128-24` | 16 | 22 | 1 | 22 | 24 | 6 | 2 | 21 | 3,856 B | 32 B | 64 B |
| `SLH-DSA-*-192-24` | 24 | 21 | 1 | 21 | 25 | 9 | 3 | 32 | 7,752 B | 48 B | 96 B |
| `SLH-DSA-*-256-24` | 32 | 21 | 1 | 21 | 25 | 12 | 2 | 41 | 14,944 B | 64 B | 128 B |

- Signature sizes [P] twice: the lengths of the vectors in PyCryptodome
  `test_vectors/.../SLHDSA/SLH-DSA-SP800-230-ipd.json`, and the table of the LAMPS draft below.
  They equal `n·(1 + k·(1+a) + h + d·len)` [D], with `len = 64 + 4 = 68` chains for 128-24 [D].
  One XMSS tree, no hypertree: one FORS signature, one WOTS signature, one 22-node path.
- Verifier hash calls for SLH-DSA-SHA2-128-24, counted by hand [D]: FORS 6·(1+24) = 150, T_k 1,
  WOTS about 68·1.5 = 102 chain steps on average (204 at most before the checksum constraint),
  T_len 1, path 22, H_msg 2: about 280 calls, against about 2,100 calls for 128s. Not measured.
- Signing and key generation are the cost: "about a billion hashes each", 16 to 137 s per
  key or signature with SHA-NI/AVX2 and 16 threads [P: PyCryptodome `SLHDSA/README.txt`]; ~1.07 B
  hash calls per signature without caching, ~200 M with the XMSS tree cached [P: SPHINCS- README].
  No official ACVP vectors and no OIDs exist for these sets yet [P: PyCryptodome files above].
- 2^24 is a usage cap, not the leaf count: the single tree has 2^22 leaves and the leaf is chosen
  pseudorandomly, so FORS instances are reused by design and the 128-bit claim at the cap is
  carried by FORS (k=6, a=24) [P: SPHINCS- README, notes ‡ and §; their analysis, not NIST's text].

### Public comments on SP 800-230 ipd
NIST, 2026. <https://csrc.nist.gov/files/pubs/sp/800/230/ipd/docs/sp800-230_ipd_comments_received.pdf> ·
pqc-forum: <https://groups.google.com/a/list.nist.gov/g/pqc-forum/c/AnVkX8Qc4-I>,
<https://groups.google.com/a/list.nist.gov/g/pqc-forum/c/oqTriimjGEk>
- Seen only through summaries [S]: a request to state explicitly that full security holds up to
  2^24 signatures; a Microsoft comment asking for narrow scope language; a comment that with ML-DSA
  and LMS/XMSS in CNSA 2.0 there is no use case; one urging publication without delay. No comment
  proposing WOTS+C, FORS+C or another construction appears in the summaries [U].
- Earlier thread on a 2^20 set and on misuse where 2^30 is needed [S]:
  <https://groups.google.com/a/list.nist.gov/g/pqc-forum/c/vtMTuE_3u-0>

### draft-kousidis-lamps-x509-slhdsa-fewsigs (SLH-DSA-FEW for X.509)
Bashiri, Knopp, Kousidis, Van Geest, Gazdag. IETF LAMPS individual draft, 2026.
<https://github.com/spec-workbench/x509-slhdsa-fewsigs> (commit 9203419)
- The clearest published statement of the operational risk [P]: beyond 2^24 signatures the security
  category is no longer guaranteed; a relying party cannot detect that the limit was exceeded; a
  forgery enabled by exceeding it is indistinguishable from a genuine signature; keys that sign on
  demand (TLS, OCSP) MUST NOT use these sets unless the count can be bounded. A wallet key signs on
  demand, but its owner controls the count [D].
- Names Kölbl–Philipoom (ePrint 2022/1725) and Fluhrer–Dang (ePrint 2024/018) as the background of
  SP 800-230 [P]. Caching the hypertree to speed up signing is permitted by SP 800-230 [P].

### NIST SP 800-208, Recommendation for Stateful Hash-Based Signature Schemes
NIST, October 2020. <https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-208.pdf>
- Approves LMS and XMSS; requires signing in hardware modules that do not export the key, because
  reusing a one-time key allows forgeries [S]. A revision to allow key export is in progress [S].
  State and backup guidance: RFC 10033 (2026) [S], <https://www.rfc-editor.org/rfc/rfc10033>

## 2. The SPHINCS+ line

### The SPHINCS+ Signature Framework
Bernstein, Hülsing, Kölbl, Niederhagen, Rijneveld, Schwabe. ACM CCS 2019.
<https://doi.org/10.1145/3319535.3363229> · <https://sphincs.org/data/sphincs+-paper.pdf> ·
round 3.1 specification: <https://sphincs.org/data/sphincs+-r3.1-specification.pdf>
- Introduces FORS and the tweakable-hash framework [S]. The specification holds the original
  parameter search script, which Blockstream ships updated [P: `SPHINCS-Parameters/reference/`].
- "SPHINCs-Simple" was not found as a separate scheme. The name matches the "simple" (no bitmask)
  instantiation of the SPHINCS+ submission, which is what FIPS 205 standardized [U].

### Recovering the Tight Security Proof of SPHINCS+
Hülsing, Kudinov. ASIACRYPT 2022 (ePrint 2022/346 [S]).
<https://iacr.org/archive/asiacrypt2022/137910192/137910192.pdf>
- Fixes the flawed WOTS proof by defining WOTS-TW; the bound loses only a factor w (16) [S]. Any
  change to w or to the checksum has to be argued against this proof. Machine-checked in EasyCrypt
  by Barbosa, Dupressoir, Hülsing, Meijers, Strub (ASIACRYPT 2024) [S]: <https://eprint.iacr.org/2024/910>

### SPHINCS+C: Compressing SPHINCS+ With (Almost) No Cost
Kudinov, Hülsing, Ronen, Yogev. IEEE S&P 2023, ePrint 2022/778. <https://eprint.iacr.org/2022/778>
- WOTS+C drops the checksum chains: the signer grinds a counter until the digit sum hits a fixed
  target. FORS+C drops the last FORS tree: the signer grinds until its index is 0 [S].
- 128-bit small variant: 6,304 B against 7,856 B, about 20% [S]. Verification is "slightly" faster
  per the paper [S]. "WOTS+C has none [no checksum chains] and grinds a counter instead" [P:
  Blockstream `docs/model.md`]. With a fixed digit sum the verifier's chain steps are constant [D].
- SHRINCS uses WOTS+C on its stateful path only: 32 chains of 4 bits, constant sum 240 [P:
  `SHRINCS.md` parameter table]. Grinding failure is below 2^-1450 for those parameters [P].

### Capped parameter sets before SP 800-230
Kölbl, Philipoom, "A Note on SPHINCS+ Parameter Sets", ePrint 2022/1725 (NIST PQC conference, April
2024), <https://eprint.iacr.org/2022/1725> · Fluhrer, Dang, "Smaller SPHINCS+", ePrint 2024/018,
<https://eprint.iacr.org/2024/018> · Dang's NIST slides, 25 September 2025:
<https://csrc.nist.gov/csrc/media/presentations/2025/sphincs-smaller-parameter-sets/sphincs-dang_2.2.pdf>
- Kölbl–Philipoom: one set per level at 2^20 signatures, firmware signing on OpenTitan as the case
  study [S]. `h=18, d=1, a=24, k=6, w=16` gives 3,264 B at 128 bits [S: SPHINCS- corpus file; the
  size matches the FIPS formula, D]. SP 800-230 has the same d=1 shape with w=4 instead of 16 [D].
- Fluhrer–Dang: sets for fewer signatures and how security degrades past the limit; its Equation 1
  is the FORS forgery formula used by the SPHINCS- sweeps [S: corpus file]. Tables not seen [U].

### SPHINCS-α and constant-sum Winternitz
Zhang, Cui, Yu. "Revisiting the Constant-sum Winternitz One-time Signature with Applications to
SPHINCS+ and XMSS", CRYPTO 2023, ePrint 2023/850. <https://eprint.iacr.org/2023/850.pdf> ·
SPHINCS-α specification (NIST additional signatures round 1, 31 May 2023):
<https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents/round-1/spec-files/sphincs-alpha-spec-web.pdf>
- Constant-sum encoding (Bos–Chaum 1992) makes WOTS+ size-optimal among tree-based one-time
  signatures; a 2019 constant-sum proposal is shown to be forgeable as stated [S].
- Gain is small: up to 1.78% for XMSS at unchanged parameters [S]. The authors' slides report
  slightly better size and signing but slower verification for SPHINCS-α [S]: the wrong direction
  for an on-chain verifier. The ePrint number 2022/059 for SPHINCS-α could not be confirmed [U].

### PORS, Octopus and PORS+FP
Aumasson, Endignoux, "Improving Stateless Hash-Based Signatures" (Gravity-SPHINCS), CT-RSA 2018,
<https://eprint.iacr.org/2017/933> · Abri, Katz, "Shorter Hash-Based Signatures Using Forced
Pruning", CRYPTO 2026, <https://eprint.iacr.org/2025/2069> ·
tool: <https://github.com/MehdiAbri/PORS-FP> (commit bdf38ee)
- PORS is "a more secure variant of HORS"; Octopus removes the redundancy between the
  authentication paths of the revealed leaves [S]. The size of an Octopus set is a distribution,
  not a constant [P: Blockstream ships `third_party/octopus_pmf.py` for it].
- Forced pruning: the signer retries until the authentication set is small enough (the tool's
  `m_max` and `expected_trials` [P]), so the size is bounded and smaller. Up to 20% off the
  Fluhrer–Dang sets with little signing cost [S].
- README example, `n=16 w=16 h=12 d=2 t=512 k=17 q=1024 m_max=118`: 3,492 B (-13.7%), 728
  verification hash calls (-2.4%), signing +1.6%, 131.4 bits [P].
- SHRINCS estimates that SPHINCS+C or PORS+FP would cut its stateless signature by about 15% at
  the same 2^40 budget, and declines them to stay on FIPS 205 algorithms [P: `SHRINCS.md`].

### At the Top of the Hypercube: Better Size-Time Tradeoffs for Hash-Based Signatures
Khovratovich, Kudinov, Wagner. CRYPTO 2025, ePrint 2025/889. <https://eprint.iacr.org/2025/889>
- Maps messages non-uniformly to the top layers of a larger hypercube, so the verifier walks fewer
  chain steps: 20% to 40% lower verification cost at the same size and security, plus a lower bound
  on verification cost for a given size [S]. This is the most direct published lever on verifier
  hash calls. The encoding has (hard to find) collisions, which the proof must cover [S].
- **TL-WOTS-TW** is named in the abstract of ePrint 2025/2203 next to SPHINCS+C and PORS+FP [S] and
  described by the SPHINCS- authors as "remaps messages for faster verify" [P: corpus file]. No
  standalone paper was found; it reads as this top-layer encoding applied to WOTS-TW [U].

## 3. Blockchain-oriented work

### Hash-based Signature Schemes for Bitcoin
Kudinov, Nick (Blockstream Research). ePrint 2025/2203, December 2025.
<https://eprint.iacr.org/2025/2203> · thread "Hash-Based Signatures for Bitcoin's Post-Quantum Future":
<https://groups.google.com/g/bitcoindev/c/gOfL5ag_bDU>
- Surveys the design space and picks parameters with SPHINCS+C, TL-WOTS-TW and PORS+FP under
  2^20, 2^30 and 2^40 budgets: about 3.1 to 4.0 KB depending on the budget [S]. Tables not seen [U].
- States the verifier trade plainly: signatures reveal values higher in the chains, and the extra
  work is done off-chain by the signer [S]. Objection on the list (G. Maxwell): 40x larger
  signatures make total validation cost a concern even at Schnorr's cost per byte [S].

### SPHINCS-Parameters (model, searches and report behind the SHRINCS parameters)
Blockstream Research, 2026. <https://github.com/BlockstreamResearch/SPHINCS-Parameters> (commit b84af7a)
- A cost and security model for SLH-DSA, WOTS+C, FORS+C, PORS+FP, BGS-CC and the stateful XMSS
  variants, in Sage, Python and JavaScript, with an explorer for budgets 2^20 to 2^60 [P]. Costs are
  SHA-256 compressions with the PK.seed block cached; ρ is verification compressions per byte [P].
- At 2^40: `(h,d,k,a,w) = (45,5,10,13,16)`, 5,776 B, 1,578 compressions to verify (0.72x of 128s),
  signing 0.77x [P: `4-candidate.tex`]. Its sweep keeps w in {2, 4, 16, 256} so digits stay
  byte-aligned [P: `2-parameters.tex`].
- Running this model on the SP 800-230 parameters was not done here (see open questions).

### SHRINCS (BIP 363, draft)
conduition, Heilman, Kudinov, Kurbatov, Nick, remix7531. Assigned 15 December 2026, version 0.2.0.
<https://github.com/SHRINCS/shrincs-bip/blob/main/SHRINCS.md> (commit e31cdfe) ·
<https://delvingbitcoin.org/t/shrincs-324-byte-stateful-post-quantum-signatures-with-static-backups/2158>
- Hybrid of a stateful path (unbalanced XMSS with WOTS+C; 548 to 4,615 B) and a stateless SLH-DSA
  fallback with a non-FIPS parameter set at 2^40 (5,777 B), SHA-256, n=16, 48-byte public key [P].
- Verification: 255 to 509 compressions stateful, 467 to 2,792 stateless [P]. The spread of the
  stateless count "can be controlled by the signer with no change to signature size", because
  WOTS-TW verification cost depends on a signer-controlled hash [P]. For comparison, BIP-340
  verification equals about 127 compressions in one benchmark [P].
- Claims EUF-CMA only: no SUF-CMA, no BUFF properties, and message binding is weak (a signer can
  make one signature valid for two messages in about 2^70 compressions) [P]. A fault during
  stateless signing can make a WOTS-TW key sign two values [P].
- Related: SHRIMPS, ~2,564 B across several stateful devices [S],
  <https://blog.blockstream.com/shrimps-2-5-kb-post-quantum-signatures-across-multiple-stateful-devices/>

### SLH-DSA (SPHINCS) Performance Optimization Techniques
conduition. bitcoin-dev, November 2025. <https://groups.google.com/g/bitcoindev/c/LAll07BHwjw> ·
code: <https://github.com/conduition/slh-experiments> (commit 94bc2f5) ·
<https://conduition.io/code/fast-slh-dsa/>
- Signing 128s in 11 ms on CPU against 94 ms for PQClean; batched verification near ECDSA speed [S].
- Caching the SHA-256 midstate of the PK.seed block speeds signing, keygen and verification by
  about 2x [P: README]. The `sol_sha256` syscall takes whole inputs, so a Solana verifier cannot
  reuse a midstate and pays the per-byte cost of that block on every call [D].
- Hypertree pruning (April 2026) trades signature budget for faster keygen and signing; signatures
  still verify as standard SLH-DSA [S]. <https://conduition.io/cryptography/hypertree-pruning/>

### BIP 360 (P2MR) and WOTS-Tree (ePrint 2026/374)
- BIP 360, Pay-to-Merkle-Root, Hunter Beast, Heilman, Duke, draft 0.13.0,
  <https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki>: a Taproot-like output without
  the key-path spend [P]. It adds no post-quantum signature itself [S].
- ePrint 2026/374 is "WOTS-Tree: Merkle-Optimized Winternitz Signatures for Post-Quantum Bitcoin",
  Javier Mateos, February 2026, <https://eprint.iacr.org/2026/374>. Stateful, not a SPHINCS
  variant: WOTS+ (n=16, w=256) under a Merkle tree, up to 2^21 signatures per address; 353 B fast
  path, 675 B fallback; its compact mode has about 60-bit Merkle binding [S].

### SPHINCS- (SPHINCS minus) for the EVM
ethresear.ch post: <https://ethresear.ch/t/sphincs-minus-efficient-stateless-post-quantum-signature-verification-on-the-evm/25165> ·
code: <https://github.com/lfglabs-dev/SPHINCS-> (commit 2a40d0a)

The closest prior art to this project: capped budgets, keccak256 instead of SHAKE, WOTS+C and
FORS+C, d=2. Figures from the README table [P]:

| Variant | h | d | a | k | w | Chains | Signature | Signer hashes | Verify gas | Cap |
|---|---|---|---|---|---|---|---|---|---|---|
| C7 (WOTS+C/FORS+C) | 24 | 2 | 16 | 8 | 8 | 43 | 3,704 B | 4.3 M | 127 K | 2^24 |
| C13 (WOTS+C/FORS+C) | 22 | 2 | 19 | 7 | 8 | 43 | 3,688 B | ~10 M | 105 K | 2^22 |
| C11 (WOTS+C/FORS+C) | 16 | 2 | 11 | 13 | 8 | 43 | 3,976 B | 292 K | 116 K | 2^16 |
| SLH-DSA-SHA2-128-24 | 22 | 1 | 24 | 6 | 4 | 68 | 3,856 B | ~1.07 B | ~142 K | 2^24 |
| SLH-DSA-Keccak-128-24 | 22 | 1 | 24 | 6 | 4 | 68 | 3,856 B | ~1.07 B | ~94 K | 2^24 |

- A d=2 WOTS+C/FORS+C set reaches the size of SP 800-230's 128-24 with about 100x to 250x less
  signing work, and d=2 was the gas optimum in every sweep [P for the table, S for the sweep remark].
- Hardware signing is the limit: 390 s for C11 on a Ledger secure element [P].
- Verity write-up: `verity/README.md` hand-models the C13 and SLH-DSA-SHA2-128-24 verifiers in
  Lean 4 and proves refinement of a functional spec; C7 is not modeled, and the models are
  transcriptions of the assembly, not the deployed bytecode [P]. <https://github.com/lfglabs-dev/verity>
- Research prototype, unaudited [P]. Companion design JARDIN: <https://github.com/nconsigny/JARDIN>

### leanSPHINCS
Ethereum Foundation. <https://github.com/ethereum/lean-sphincs> (commit aa96d6b)
- `FORS k=17, a=10 · hypertree h=20+5+5 · WOTS+C v=40, w=16, T=375`; 6,772 B; 900 Keccak-256 calls
  and about 80.9k gas to verify; 159-bit SUF-CMA claim with a Lean 4 proof; signing limits of
  130,687 (standard) or 33,981,680 (automated) requests per key [P]. Under audit [P].
- Shows the opposite corner: a wide hash (n=20 implied by the 40 B key [D]) and few signatures.

### Hash-Based Multi-Signatures for Post-Quantum Ethereum (leanSig)
Drake, Khovratovich, Kudinov, Wagner. IACR CiC 2(1), ePrint 2025/055. <https://eprint.iacr.org/2025/055> ·
LeanSig note: <https://eprint.iacr.org/2025/1332>
- Generalized XMSS with "incomparable encodings"; section 5.2 defines Target Sum Winternitz, which
  removes the checksum by fixing the digit sum [S]. Built for SNARK aggregation with Poseidon2, so
  its parameters do not transfer, but its security treatment of target-sum encodings does [S].
- EVM baseline, poqeth (Kysil et al., ASIA CCS 2025, <https://eprint.iacr.org/2025/091.pdf>):
  W-OTS+ 222k to 272k gas, XMSS ~4.3M, SPHINCS+ ~11.6M [S: SPHINCS- corpus file].

### Full L1 On-Chain ZK-STARK+PQC Verification on Solana: A Measurement Study (ePrint 2025/1741)
Jotaro Yano. September 2025. <https://eprint.iacr.org/2025/1741> · JOSS 10.21105/joss.09923 ·
<https://github.com/pqzk-labs/solana-pqzk-fullchain> (commit 5ec491b)
- Devnet, 100 runs: mean `finalize_sig` (SLH-DSA verification) about 5.01·10^5 CU, mean
  `verify_stark` about 1.10·10^6 CU, both under the 1.4M limit [S]. Chunked uploads with a rolling
  SHA-256 chain [P: `paper.md`]. No CU figure in the README [P]; parameter set not identified [U].

## 4. Solana specifics

### Transaction size
- **SIMD-0296, Larger Transaction Size** (jacobcreech, apfitzge). 4,096 bytes; names "untruncated
  Winternitz one-time signatures" as a motivation [P: `proposals/0296-larger-transactions.md`].
  The file header still says "Review" [P], while solana.com lists the change as live on mainnet
  since epoch 1035, feature gate `txv1aq4pp281K9um3tnPgkfX8UqtFT6wcVW3hNezGLL` [S]:
  <https://solana.com/upgrades/larger-transaction-sizes>
- **SIMD-0385, Transaction V1 Format**. Status Activated [P]. 4,096 bytes for v1, 1,232 for legacy
  and v0; the compute-unit limit moves into a header mask, and ComputeBudget instructions are
  ignored for v1 [P: lines 205-234]. No address lookup tables; unset limits default to 0 [S].
- **SIMD-0742, Increase TxV1 Size Limit to 8192 Bytes** (Andrew Fitzgerald, Anza). Status Draft,
  created 2026-11-30, no feature gate [P]. Stated motivation is 128 accounts, not signatures [P].
  No activation date [S]. <https://github.com/solana-foundation/solana-improvement-documents/blob/main/proposals/0742-increase-txv1-size-limit.md>
- **SIMD-0759, Typed Transaction Signers** (Dean Little, Andrew Fitzgerald). Status Idea, created
  2026-12-08 [P]. A v2 format with ML-DSA-44 as the only post-quantum scheme. Its table rejects
  SLH-DSA-128s for transaction signing: 7,856 B leaves about 300 B of an 8,192-byte transaction [P:
  lines 278-284]. It says PDA wallets with other schemes are "already viable today" and still depend
  on an Ed25519 fee payer for liveness [P].
- SIMD repository snapshot: commit 74c5098 (2026-12-17).

### Compute
- `sha256_base_cost: 85`, `sha256_byte_cost: 1`, `syscall_base_cost: 100`, `mem_op_base_cost: 10`
  [P: agave `program-runtime/src/execution_budget.rs:236-256`, master]. The hash syscall charges 85
  plus, per input slice, the larger of 10 and one unit per two bytes [S].
- **SIMD-0714, vector intrinsics** (cavey, frank, ben, Taffet, Little, Caulfield). Draft, pull
  request 714, not merged [P]. Sixteen 512-bit registers; Falcon-512 verification 182,738 to 21,394
  CU, Keccak-f[1600] 11,824 to 988 CU per permutation [P]. It does not change `sol_sha256`, so it
  does not help a SHA-256 verifier, and 988 CU per Keccak permutation is still about ten times the
  cost of one `sol_sha256` call on a short input [D].
  <https://github.com/solana-foundation/solana-improvement-documents/pull/714>

### Other on-chain post-quantum verifiers
- **Vector** (Blueshift). <https://github.com/blueshift-gg/vector> (commit 4a6177e). Verify plus
  Advance, measured in Mollusk [P: `Readme.md`, Verifiers table]: Winternitz 849 B, 36.2K CU, one
  signature per key; XMSS 1,037 B, 37.8K CU, 256 signatures per key; Falcon-512 666 B, ~174K CU;
  ML-DSA-44 2,420 B, 260K CU; MAYO-2 239 B, 429K CU. Vector 2.0 is not deployed and not audited [P].
  No SLH-DSA verifier is listed [P]. These are the numbers a capped SLH-DSA variant is compared to.
- **Solana Winternitz Vault** (Dean Little). <https://github.com/deanmlittle/solana-winternitz-vault>
  (commit beb312c, January 2025). One-time WOTS with Keccak256 truncated to 224 bits; the vault is
  closed and reopened at every spend [P]. The README gives no CU figure; the tests request a
  900,000 CU limit [P: `src/tests.rs:125`].
- Anza's prototype cluster: 21,000 TPS with ML-DSA-44 and 11,000 TPS with SLH-DSA-128s transfers
  (16 December 2026); target of 31 March 2027 for post-quantum asset security on mainnet [S].
  <https://solana.com/news/post-quantum-update-december-14>

### Existing SLH-DSA verifiers on Solana
All use SLH-DSA-SHA2-128s with the 7,856-byte signature. All figures [P].

| Project (commit) | Compute units | Transactions | Where the number appears |
|---|---|---|---|
| QuantuLabs/basalt (5069ec1) | 345,284 to 373,615 per send, summed over 3 transactions; 334,273 to 357,095 on devnet | 3 v1 transactions of 3,389 / 3,753 / 1,849 B | `README.md:50`, `README.md:186-194`; per transaction 35,352 / 236,168 / 94,754 CU in `docs/INTEGRATION.md:34-36`; 4,096-byte limit, five layers per `advance` in `DESIGN.md:204` |
| vsmelov/qvault-solana (ab8a8f7) | verify 364,208 to 407,888; whole `execute` 374,543 to 418,233 (LiteSVM, 20 digests); worst case estimated ~0.75M | 9 to 10 legacy/v0 transactions (8 buffer writes, 9 on mainnet) | `README.md:11`; `docs/solana-program.md:105-106`, `:114`, `:208-209` |
| qcommit/quantum-seal-wallet (1c31c1a) | largest batch 498,313 to 539,508 (devnet); maximum observed 524,876 (localnet) | 12 legacy transactions, 11 chunks of at most 768 B, largest 1,145 B | `README.md:22-24`, `:63`, `:91`, `:95`, `:181-182` |
| GGouris/qorveil (b12dee3) | none reported; each transaction requests a 500,000 CU limit | 3 v1 transactions | `README.md:85-95`; `wallet/core.mjs:164`, `:181` |
| dodo1653/dirac (d74195a) | none: no on-chain verification | 1 memo transaction that commits a Merkle root of three PQ keys | `README.md:26-30`, `:87` |

Best reported: about 334K to 374K CU for a full send (Basalt), 364K to 408K for the verification
alone in one instruction (qvault). Nobody verifies in fewer than 3 transactions.

## 5. Attacks and pitfalls for a custom variant

### Grafting Trees: a Fault Attack against the SPHINCS Framework
Castelnovi, Martinelli, Prest. PQCrypto 2018, ePrint 2018/102. <https://eprint.iacr.org/2018/102>
- One faulted signature makes a WOTS key sign two values and yields universal forgery; the
  faulted signatures stay valid, so verification does not catch it [S]. d=1 leaves one WOTS key
  under every FORS instance, so a fault there has the same effect [D].
- Genêt, Kannwischer, Pelletier, McLauchlan, "Practical Fault Injection Attacks on SPHINCS",
  ePrint 2018/674, <https://eprint.iacr.org/2018/674>: first practical demonstration, on an ARM
  Cortex-M3 [S]. Genêt, "On Protecting SPHINCS+ Against Fault Attacks", TCHES 2023(2),
  <https://eprint.iacr.org/2023/042>: no efficient countermeasure found; recommends redundant
  recomputation; applies to every SPHINCS variant [S].
- Boy, Purnal, Pätschke, Wilke, Eisenbarth, "SLasH-DSA", arXiv 2509.13048,
  <https://arxiv.org/abs/2509.13048>: software-only Rowhammer on OpenSSL 3.5.1 gives universal
  forgery after hours of hammering [S]. A signer that caches tree nodes, as SP 800-230 allows,
  keeps more faultable state in memory [D].

### Breaking Category Five SPHINCS+ with SHA-256
Perlner, Kelsey, Cooper. PQCrypto 2022, ePrint 2022/1061. <https://eprint.iacr.org/2022/1061>
- Forgery about 40 bits below the claim for the category 5 SHA-256 sets, from Antonov's
  observation on the SHA-256 construction (missing DM-SPR) [S]. FIPS 205 uses SHA-512 next to
  SHA-256 for categories 3 and 5 [P: PyCryptodome `SLHDSA.py:78-96`]; that this attack is the reason
  was not checked [U]. A variant at n=16 is not the target; one that widens n has to follow FIPS 205.

### Mitigating Multi-Target Attacks in Hash-based Signatures
Hülsing, Rijneveld, Song. PKC 2016, ePrint 2015/1256. <https://eprint.iacr.org/2015/1256>
- Generic attacks gain a factor p classically (√p quantum) over p targets unless every hash call
  is domain-separated by address and key [S]. Shortening or merging ADRS fields to save bytes per
  call is the classic way to reintroduce this. SHRINCS records the same for unstructured trees [P].

### Grinding, target sums and capped sets
- A flawed constant-sum WOTS proposal allowed trivial forgery (ePrint 2023/850) [S]. Non-injective
  encodings (ePrint 2025/889) rely on collisions being hard to find [S].
- The signer controls verification cost, and message binding in SHRINCS is only about 2^70 [P].
- Capped sets: the security considerations of the LAMPS draft (section 1) are the strongest written
  criticism [P]. In SLH-DSA-128-24 the cap 2^24 exceeds the 2^22 leaves, so security rests on FORS
  alone [P: SPHINCS- README]. No published cryptanalysis of the SP 800-230 sets was found [U].

## 6. Recent and preprint-level work (2025-2026)

### Shorter Hash-based Signatures via Bucket Thinning (BPORS+FP)
Ren, Zhang, Yu (authors from a slide deck [S]). ePrint 2026/1328. <https://eprint.iacr.org/2026/1328>
- Replaces the few-time layer. For NIST's limited-signature SLH-DSA sets it cuts the total
  signature by about 22% to 26%, against 10% to 14% for PORS+FP [S]. FORS is 2,400 of the 3,856
  bytes of SLH-DSA-128-24 [D], so this layer is where the bytes are.
- Successor: Wang, Liu, Cui, Hu, Yu, "Shorter Few-Time Signatures from Hash Chains and Blockwise
  Forced Pruning" (BPORS-C+BFP), ePrint 2026/2374, <https://eprint.iacr.org/2026/2374>: 8.3% to
  18.1% smaller complete signatures in six standard settings, against 3.7% to 13.4% for
  BPORS+FP [S]. Its effect on verifier hash calls was not seen [U].

### Shorter Hash-Based Signatures via Guarded Sharing in a DAG Model (BGS-CC)
Ren, Yu (Tsinghua). ePrint 2026/2502. <https://eprint.iacr.org/2026/2502>
- Claims the first SPHINCS-style stateless signature below ML-DSA-44's 2,420 B [S]. Blockstream
  already searches BGS-CC under hypertrees for budgets 2^20 to 2^60 at n=16 and ranks candidates
  by verification compressions per byte [P: `SPHINCS-Parameters/docs/bgs_cc.md`]. Weeks old, no
  independent analysis found [U]. Implementation <https://github.com/nekomelisa/bgs-cc> [U: clone failed].

### Other 2026 preprints
- Ren, "Prepared Episodes for Short Online Hash Based Signatures" (SPHINCS-PE), ePrint 2026/1708,
  <https://eprint.iacr.org/2026/1708>: splits the hypertree at an episode boundary; a verifier that
  caches the upper certificate sees online signatures 24% to 48% smaller (short profiles) [S]. An
  on-chain account can hold that certificate [D].
- Judd, Tajan, Deegan, Akal, "CUTS: Chained Uniform-sum Tree Signatures", ePrint 2026/2455,
  <https://eprint.iacr.org/2026/2455>: trees of hash chains; what a second signature under a
  one-time key reveals [S]. Details not seen [U].
- Kumar, "Limits on the Efficiency of Hash-Based Signatures", ePrint 2026/3224,
  <https://eprint.iacr.org/2026/3224>: Ω(λ²/log λ) on one-time signature length for a broad
  class [S]. Chayet, ePrint 2026/2237: a similar bound on public key plus signature [S].

### Not found
- No 2025-2026 paper on high-arity Merkle trees for hash-based signature verification, and none
  that targets Solana's cost model. At 85 CU per call plus half a unit per byte, a 4-ary node
  replaces two binary levels (two calls) by one call, but its path carries 3 siblings instead of
  2: it trades signature bytes for compute units [D].

## 7. Second pass, 18 December 2026

The ePrint abstract pages below were read directly this time (tag [A]: confirmed in the abstract;
the PDFs still could not be downloaded). What changed for this design is stated per entry.

- **ePrint 2025/889** (Khovratovich, Kudinov, Wagner) [A]: "20 % to 40 % improvement in the
  verification cost ... while keeping the same security level and the same size", by mapping into
  the top layers of a larger hypercube with a non-injective encoding. WOTS+C with a low target sum
  takes the same direction by rejection sampling: the signer grinds until the digits land in a
  layer that costs the verifier few steps. At equal bytes, rejection needs fewer steps than a direct
  map into a layer of 2^128 codewords, because the layer only has to be reachable, not large [D].
- **ePrint 2025/2236**, Qin, Sun, Zheng, "Extending the SPHINCS+ Framework: Varying the Tree Heights
  and Chain Lengths" [A]. New here. Trees of different heights per layer and chains of different
  lengths, with a reduction for the generalised structure; includes sets for fewer than 2^64
  signatures. Used here: the top tree is built once and cached, so it can be taller than the trees
  rebuilt at every signature (`tools/params.py` now searches unequal heights).
- **ePrint 2025/2203** (Kudinov, Nick) [A]: applies SPHINCS+C, TL-WOTS-TW and PORS+FP with a reduced
  signature count, with public scripts. Tables still not seen.
- **ePrint 2025/2069** (Abri, Katz) [A]: forced pruning improves on SPHINCS+C "in all respects" and
  cuts the Fluhrer–Dang sets by up to 20% "with minimal effect on signing time".
- **ePrint 2026/1328** (Ren, Zhang, Yu) [A], **2026/2374** (Wang, Liu, Cui, Hu, Yu) [A]: figures as
  listed in section 6. 2026/2374 adds, for three limited-use settings, 32.5% to 36.5% smaller
  complete signatures against FORS (22.0% to 26.0% for BPORS+FP).
- **ePrint 2026/2502** (Ren, Yu) [A]: complete signatures of 2,228 B at 128 bits for 2^24 signatures.
- **ePrint 2026/1708** (Ren, Zhang, Cui, Yu) [A]: online signatures 24% to 48% smaller for short
  profiles when the verifier caches the upper certificate.
- **Blockstream cost model** (`docs/model.md`, read in full) [P]: its WOTS+C target sum is the middle
  of the digit-sum distribution (240 for w = 16), chosen for signing speed, so its verification
  counts are not minimal. PORS+FP there costs the verifier `k + mmax` values and `2k + mmax − 1`
  calls, with `mmax` starting at `(k − 1)·a − 22`: fewer bytes and fewer calls than FORS+C.

What the few-time literature gives a verifier that pays per hash call [D]:

- These constructions shrink signatures; none targets the number of verifier hash calls. On
  Blockstream's data for 2^24 signatures (`bgs_cc/q24_sets.csv`, h = 22) BGS-CC offers 1,028 B with
  142 calls or 1,876 B with 117 calls, against 2,128 B and 134 calls for FORS+C (k = 7, a = 18).
- Saved bytes convert back into calls only through wider Merkle nodes (16 B per call saved going
  from arity 2 to 4) or a smaller Winternitz base (about 7 B per call from w = 16 to w = 4, 64 B per
  call from w = 4 to w = 2). With BGS-CC in place of FORS+C a 3.7 KB signature goes from about 199
  to about 191 calls: 4% for a construction published weeks ago. Not adopted.
- PORS+FP (peer review status of the venue not checked) is the reasonable next step: about 16%
  fewer bytes and 11% fewer calls on the few-time part, at the price of an Octopus path walk in
  the verifier.
- The largest lever left outside the signature scheme is the one of ePrint 2026/1708: an on-chain
  account that keeps the verified upper certificate. It needs a signer that chooses the tree, so a
  different security analysis; not part of this scheme.

## Open questions / things I could not confirm

1. The SP 800-230 PDF and its comments PDF were not opened. The parameter table is the
   PyCryptodome transcription, cross-checked by signature size against two other files. The
   draft's security analysis, its behaviour beyond 2^24, whether a final version changes the sets,
   and whether a commenter proposed WOTS+C/FORS+C are unknown.
2. The tables of ePrint 2025/2203 (sizes and verification counts at 2^20, 2^30, 2^40) and of
   ePrint 2024/018 were not seen. TL-WOTS-TW has no confirmed standalone definition.
3. The verifier hash-call count for SLH-DSA-SHA2-128-24 (about 280) is hand arithmetic. Running
   Blockstream's model on those parameters was blocked in this sandbox (it executes downloaded
   code) and was not done another way; it needs a run in a trusted setting, then a CU measurement.
4. Whether a 3,856-byte signature plus message, key and accounts fits one 4,096-byte v1
   transaction is unmeasured: 240 bytes remain, and Basalt's first transaction carries 461 bytes
   besides its 2,928-byte signature head [D from `docs/INTEGRATION.md:24,34`].
5. SIMD-0296's file says "Review" while solana.com says live on mainnet. Basalt and qorveil send
   v1 transactions today, which supports "live"; the feature gate was not queried. SIMD-0742
   (8,192 bytes) has no feature gate and no date; Edgenet is reported to run it [S].
6. ePrint 2025/1741's SLH-DSA parameter set and per-instruction CU were not found in its repository.
   Qorveil and the Winternitz Vault publish no measured compute units.
7. Unconfirmed: SPHINCS-α's ePrint number, the ePrint number of the CCS 2019 SPHINCS+ paper, and
   the repositories `nekomelisa/bgs-cc` and `few-time-signature/challenge` (both failed to clone).
