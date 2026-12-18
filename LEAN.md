# Lean proofs

`proofs/` holds an executable Lean 4 specification of verification (`Fv/Spec`, read against
[docs/SPEC.md](docs/SPEC.md)) and theorems about it (`Fv/Theorems`). Lean 4.36, core library only.
The hash function is a parameter (`Fv.HashModel`): every theorem below holds for every function
`Bytes → 32 bytes`, except the three SHA-256 digests, which are about the executable SHA-256.

Check everything with one command (about 2 minutes):

    python3 proofs/scripts/check.py

It rebuilds every module from scratch with warnings as errors, replays `vectors/fv-vectors.jsonl`,
refuses `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern` and similar words
in the sources, and checks that every declaration, and every theorem in the table, depends on `propext`,
`Classical.choice` and `Quot.sound` only.

## Proved

A *collision* below is two distinct hash inputs, at the same position of the two runs' lists of hash
inputs, whose SHA-256 outputs agree on the first 16 bytes (`Fv.CollidesIn`).

| Theorem | Statement |
| --- | --- |
| `Fv.Sha256.hash_empty` `Fv.Sha256.hash_abc` `Fv.Sha256.hash_two_block` | SHA-256 of the FIPS 180-4 examples (kernel evaluation) |
| `Fv.Adrs.encode_injective_on_domain` | for valid parameters, two addresses whose fields are in range for those parameters and that have the same 12 bytes are equal |
| `Fv.Adrs.encode_ne_of_type_ne` | addresses of two different types (of the nine) never have the same 12 bytes |
| `Fv.tweakInput_ne_hmac` | no hash input `PK.seed ∥ ADRS ∥ payload` with a 16-byte `PK.seed` starts with an HMAC-SHA-256 key block (`ipad` or `opad`) of a 16-byte key |
| `Fv.digits_dominance` | two accepted WOTS+C digit vectors, one coordinatewise ≤ the other, are equal |
| `Fv.digits_determined` | the WOTS+C decoding depends only on the first `l·lgw` bits of the digest |
| `Fv.chain_add` | `s` chain steps then `t` steps are `s + t` steps, hash inputs included |
| `Fv.chain_binding` | two runs of the same chain steps from different values to the same end contain a collision |
| `Fv.wots_forgery_signed` | a WOTS+C signature accepted under the public key of a key that signed once, with digits `cs₀`: it has digits `cs₀`, or it holds on some chain the honest chain value at a position below the published one, or it and the key's computation contain a collision anywhere (`Fv.CollideAnywhere`) |
| `Fv.wots_forgery_unused` | the same under a key that never signed: it holds an honest chain value below the chain end, or a collision anywhere |
| `Fv.climb_authPath` | any arity schedule, 16-byte leaves: from leaf `pos`, the signer's authentication path climbs to the signer's node `pos >> Σb` at the top level (the root when `pos < 2^Σb`) |
| `Fv.climb_binding` | any arity schedule: two different 16-byte nodes that climb from one position to the same node, with paths at least as long as the verifier reads, contain a collision |
| `Fv.climb_binding_pair` | the same for two different (node, path) pairs, with paths exactly as long as the verifier reads |
| `Fv.forsIndex_eq_bits` `Fv.leafIndex_eq_bits` | `x_i` and `idx` are the digest bits from `i·a` and from `k·a`, most significant first |
| `Fv.zeroOK_iff` | the zero test holds exactly when the `z` digest bits after `idx` are 0 |
| `Fv.verify_zero_bits` | an accepted signature's message digest has those `z` bits at 0 |
| `Fv.fors_node_index` `Fv.fors_slot` | `(i·2^a + x) >> s = i·2^(a−s) + (x >> s)` for `s ≤ a`, and its slot `mod 2^b` is `(x >> s) mod 2^b` for `s + b ≤ a`: the SPEC type 3 node index and slot |
| `Fv.forsPk_binding` | two different FORS signatures (same tree count, paths as long as the verifier reads) of one digest under one FORS instance that give the same FORS public key contain a collision |
| `Fv.verify_wrong_length` | a signature whose length is not `size` is rejected with no hash evaluation |
| `Fv.parse_wellFormed` `Fv.parse_bytes` | for length `size`, the parsed fields have the SPEC lengths and, in order, are the signature |
| `Fv.parse_of_wellFormed` `Fv.SigParts.bytes_length` | fields with the SPEC lengths take `size` bytes and parse back to themselves |
| `Fv.verify_hashCalls` | an accepting verification evaluates the hash exactly `hash_calls` times |
| `Fv.Params.sigLen_eq` | `size` equals the closed formula of SPEC "Signature" |
| `Fv.Sets.checked` | FV_128_4K, FV_128_8K, Q28_B, Q28_C, Q24_A, Q24_B, Q24_C are valid, with sizes 3448, 5528, 3608, 3656, 3608, 3620, 3492 and 412, 194, 296, 315, 296, 216, 208 hash calls |
| `Fv.sign_complete` | for valid parameters, the model signer's signature is accepted under `PK.seed ∥ PK.root` (hypotheses below) |

## Assumed

- Lean's kernel and the axioms `propext`, `Classical.choice`, `Quot.sound`.
- That `Fv/Spec` says what docs/SPEC.md says. It is a transcription, checked by reading and by the replay:
  with SHA-256 it accepts the six vectors of the Rust signer, with exactly `hash_calls` evaluations each,
  and rejects 21,882 changed inputs (a one-bit change in each signature byte, shorter, longer, other
  message, context or key).
- `Fv.sign_complete` takes the outcome of the signer's grinding as hypotheses: the digest of `R` has its
  `z` bits at 0, and the counter function returns, for every WOTS key and value, a 4-byte counter whose
  digest is accepted. Also: `PK.seed` and `R` of 16 bytes, a context of at most 255 bytes.

## Not covered

- The security bound of [docs/SECURITY.md](docs/SECURITY.md) and any property of SHA-256: the binding
  theorems exhibit collisions, they do not say collisions are hard to find.
- Unforgeability of whole signatures: only the WOTS+C step for one key is proved; no theorem combines
  FORS, WOTS+C and the hypertree into a reduction of a forgery.
- The Rust code: the link between `verify/src` and `Fv.verify` (phase 2: the crate does not extract with
  Charon and Aeneas yet), the Rust signer, the SBF build and the onchain program.
- The signer's HMAC, grinding loops and counter search; the model signer takes `R` and the counters as inputs.
