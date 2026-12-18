# Security notes

Status: working analysis by the authors of this repository. Not a proof, not
an audit. The scheme assembles published components (SPHINCS+, WOTS+C, FORS+C)
with parameters nobody else has reviewed.

## What stays the same as SLH-DSA-SHA2-128s

- Only assumption: properties of SHA-256 truncated to 16 bytes. Category 1.
- Same quantum posture: every attack below is a generic search over hashes.
- Stateless. Exceeding the signature cap lowers security gradually; nothing
  breaks at once.
- 32-byte public key.

## What is given up

### 1. Margin on the few-time layer

After q signatures, the chance that one hash query of the adversary yields a
forgery through reused FORS keys is

    eps(q) = Σ_g Bin(g; q, 2^−h) · (1 − (1 − 2^−a)^g)^k · 2^−z

(`epsBin` in [LEAN.md](../LEAN.md)). `tools/params.py` evaluates its Poisson
form, Pois(g; q/2^h) in place of Bin(g; q, 2^−h), which agrees with it to
0.001 bit at the sets below; `tools/security_checks.py` compares it with a
simulation on small parameters (agreement within 0.1 bit) and reproduces the
133.7 bits of SLH-DSA-128s at 2^64 signatures.

| Signatures per key | FV-128-4K | FV-128-8K | SLH-DSA-128s |
| --- | --- | --- | --- |
| 2^24 | 128 | 128 | 128 |
| 2^28 | 128 | 128 | 128 |
| 2^32 | 115 | 118 | 128 |
| 2^40 | 70 | 78 | 128 |

Values are capped at 128, the generic bound of 16-byte hashes. Uncapped,
SLH-DSA-128s sits near 207 bits at 2^24 signatures: its few-time layer is never
the weakest part. Here it becomes the weakest part once the cap is reached, so
an improved attack on that layer would cost this scheme bits that the standard
would absorb.

### 2. A signature budget that nothing enforces

The cap counts every signature the key ever produces, including ones that never
reach the chain and ones made on several devices. A person cannot approach
2^28. An automated signer at 10 signatures per second reaches 2^24 in 19 days
and 2^28 in 10 months. A program can bound the on-chain count (for example with
a per-key nonce) and force a key change; it cannot see off-chain signatures.

### 3. The standard

This is neither FIPS 205 nor a draft SP 800-230 parameter set. No ACVP vectors,
no interoperability with OpenSSL or BoringSSL, no HSM support.

### 4. A new way to misuse the signer

With WOTS+C, two same-sum codewords never dominate one another, which is why
the checksum can go (checked exhaustively on a toy instance in
`tools/security_checks.py`). The converse is the pitfall: if one WOTS key signs
under two different counters, the adversary learns the lower position on every
chain, and a forgery on that key costs far less than 2^128 hash queries. Over
1,000 uniformly sampled pairs of codewords (`tools/security_checks.py`), the
median cost is 2^55.5 for w = 16, l = 32, T = 128 (10th percentile 2^51.2,
minimum 2^45.2) and 2^63.8 for w = 4, l = 64, T = 56. Forging one WOTS key is
enough to graft a tree and sign arbitrary messages. Standard SLH-DSA has the
same class of problem under fault injection; WOTS+C adds the counter as one
more thing that must be deterministic.

### 5. Message binding is the same as SLH-DSA-128s, and weak

A signer who wants one signature valid for two messages does not need the two message digests to
agree: it is enough that the two verifications meet again on one 16-byte node, which a collision
search finds in about 2^64 hash calls. This holds for every scheme with 16-byte nodes, SLH-DSA-128s
included. The digest here uses k·a + h + z bits (160 for FV-128-4K), so agreeing on it would cost
about 2^80: it is not the weak link, and a wider digest would change nothing. The scheme claims
unforgeability only, like SHRINCS.

### 6. Signer cost

The verifier's savings are paid by the signer: larger trees, larger FORS, and
grinding. The model in `tools/params.py` gives about 2^24.5 hash calls per
signature for the draft sets against about 2^21 for SLH-DSA-128s, roughly ten
times more. To be replaced by measured signing times.

## Not yet done

- A reduction for the scheme itself. [LEAN.md](../LEAN.md) proves in Lean a
  SUF-CMA bound for an idealised game: one user, a classical adversary, SHA-256
  as a random oracle whose outputs at the honest public inputs are a fixed
  table, deterministic signing with an ideal `R` and no counter searches. It
  does not prove that this game bounds the scheme, nor multi-user or quantum
  security.
- Review of the compact ADRS for injectivity across all hash uses.
- Independent review of the parameter formula with wide-arity trees (arity
  changes cost and size, not the security formula, but this deserves a check).
- Side-channel and fault analysis of a concrete signer.
