# Lean proofs

`proofs/` holds an executable Lean 4 specification of SLH-DSA-128B verification, draft v0.2 (`Fv/Spec`,
read against [docs/SPEC.md](docs/SPEC.md)), and theorems about it (`Fv/Theorems`). Lean 4.36, core library
only. The hash function is a parameter (`Fv.HashModel`): every theorem below holds for every function
`Bytes → 32 bytes`, except the three SHA-256 digests, which are about the executable SHA-256.

Check everything with one command (about 2 minutes):

    python3 proofs/scripts/check.py

It rebuilds every module from scratch with warnings as errors, checks that `Fv/Spec/Sets.lean` is the one
`verify/src/sets.rs` gives, replays `vectors/vectors.jsonl`, refuses `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `implemented_by`, `extern` and similar words, and checks that every declaration,
and every theorem below, depends on `propext`, `Classical.choice` and `Quot.sound` only.

## Proved

A *collision* is two distinct hash inputs, at the same position of the two runs' lists of hash inputs,
whose SHA-256 outputs agree on their first 16 bytes (`Fv.CollidesIn`). `s(t)` is the shift of SPEC "Tree
shape": the ancestor at level `t` of leaf `p` is node `p >> s(t)`.

| Theorem | Statement |
| --- | --- |
| `Fv.Sha256.hash_empty` `Fv.Sha256.hash_abc` `Fv.Sha256.hash_two_block` | SHA-256 of the FIPS 180-4 examples (kernel evaluation) |
| `Fv.Adrs.encode_injective_on_domain` | for valid parameters, two addresses in their range with the same 12 bytes are equal |
| `Fv.Adrs.encode_ne_of_type_ne` `Fv.tweakInput_ne_of_type_ne` | the eight roles (type 4 retired) never share an address, hence never a hash input |
| `Fv.Adrs.tree_nodes_distinct` `Fv.Adrs.fors_nodes_distinct` | two nodes `p >> s(t)` of one tree, or of one FORS instance, with the same address have the same level and index: quaternary and binary levels never collide |
| `Fv.climb_sched_adrs` | a climb hashes level `t` at node index `p >> s(t)` (SPEC types 2 and 3) |
| `Fv.tweakInput_ne_hmac` | no hash input with a 16-byte `PK.seed` starts with an HMAC-SHA-256 key block of a 16-byte key |
| `Fv.wotsDigestInput_inj` | `PK.seed ∥ ADRS(5) ∥ P_j ∥ ctr` determines the key, `P_j` (of any length) and the 4-byte counter |
| `Fv.msgInput_inj` | the message digest input determines `PK.seed`, `R`, `PK.root`, `ctx` (via `len(ctx)`, at most 255 bytes), `M` and `ctr` |
| `Fv.digits_dominance` | two accepted WOTS+C digit vectors, one coordinatewise ≤ the other, are equal |
| `Fv.digits_determined` | the WOTS+C decoding depends only on the first `l·lgw` digest bits |
| `Fv.chain_add` `Fv.chain_binding` | chain steps compose; two runs of the same steps from different values to the same end contain a collision |
| `Fv.wots_forgery_signed` | a WOTS+C signature accepted under a key that signed once with digits `cs₀` has digits `cs₀`, or an honest chain value below the published one, or a collision with the key's computation (`Fv.CollideAnywhere`) |
| `Fv.wots_forgery_unused` | under a key that never signed: an honest chain value below the chain end, or a collision |
| `Fv.sched_sum` `Fv.sched_length` `Fv.pathLen_sched` `Fv.sched_take_sum` | the v0.2 schedule (`q` levels of 4, then levels of 2): sum `H`, `H − q` levels, `16·(H + q)` path bytes, prefix sums `s(t)` |
| `Fv.climb_authPath` | any arity schedule, the v0.2 one included: the signer's path climbs from leaf `p` to its ancestor at the top |
| `Fv.climb_binding` `Fv.climb_binding_pair` | any schedule: two different nodes, or (node, path) pairs, that climb to the same node contain a collision |
| `Fv.climbTop_authPath` | folded top: the signer's path gives the two children of the top node, left then right |
| `Fv.climbTop_binding_pair` `Fv.layerTop_binding` | folded top: two different (node, path) pairs, top sibling included, that give the same two children contain a collision; so for `P_1` |
| `Fv.forsMsg_binding` | two different FORS signatures (secret values and whole paths) of one digest and instance that give the same `P_0` contain a collision |
| `Fv.forsIndex_eq_bits` `Fv.leafIndex_eq_bits` `Fv.zeroOK_iff` | `x_i`, `idx` and the zero bits are the digest bits of SPEC step 1, most significant first |
| `Fv.verify_zero_bits` | an accepted signature's message digest has its `z` bits at 0 |
| `Fv.fors_node_index` `Fv.fors_slot` | `(i·2^a + x) >> s = i·2^(a−s) + (x >> s)` and its slot: the SPEC type 3 index |
| `Fv.verify_wrong_length` | a signature whose length is not `size` is rejected with no hash evaluation |
| `Fv.parse_wellFormed` `Fv.parse_bytes` `Fv.parse_of_wellFormed` `Fv.SigParts.bytes_length` | `R ∥ ctr ∥ FORS ∥ layers`: parsing and serialising are inverse on `size` bytes |
| `Fv.verify_hashCalls` | an accepting verification evaluates the hash exactly `1 + k(a − fq) + Σ_j (T + 2 + h_j − q_j) − (d − 1)` times |
| `Fv.Params.sigLen_eq` | `size = 20 + 16k(1 + a + fq) + Σ_j (4 + 16l + 16(h_j + q_j))` for valid parameters |
| `Fv.Sets.checked` | the 11 sets of `verify/src/sets.rs` are valid, with their sizes and hash calls |
| `Fv.sign_complete` | for valid parameters, the model signer's signature is accepted under `PK.seed ∥ PK.root` |

## Assumed

- Lean's kernel and the axioms `propext`, `Classical.choice`, `Quot.sound`.
- That `Fv/Spec` says what docs/SPEC.md says. It is a transcription, checked by reading and by the replay:
  with SHA-256 it accepts the six vectors of the Rust signer with exactly their `hash_calls` evaluations,
  and rejects 14,070 changed inputs (a one-bit change in each signature byte, shorter, longer, other
  message, context or key).
- `Fv.sign_complete` takes the outcome of the signer's grinding as hypotheses: the message digest of
  `R ∥ … ∥ ctr` has its `z` bits at 0, and the WOTS+C counter function returns, for every key and signed
  value, a 4-byte counter whose digest is accepted. Also: `PK.seed` and `R` of 16 bytes, `ctx` ≤ 255 bytes.

## Not proved

- Cryptographic security: the binding theorems exhibit a collision of `Trunc16 ∘ SHA-256` (or an honest
  chain value the signer never published); that finding either is hard is an assumption, not a theorem.
  The bound of [docs/SECURITY.md](docs/SECURITY.md) is not in Lean.
- Unforgeability of whole signatures: no theorem chains FORS, WOTS+C and the hypertree into a reduction.
- The Rust code: the link between `verify/src` and `Fv.verify`, the Rust signer, the SBF build and the
  onchain program.
- The signer's HMAC, grinding loops and counter search; the model signer takes `R` and the counters as inputs.
