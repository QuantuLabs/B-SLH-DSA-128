# Lean proofs

`proofs/` holds a Lean 4 development about B-SLH-DSA-128 verification ([docs/SPEC.md](docs/SPEC.md)): an
executable specification (`Fv/Spec`), theorems about it (`Fv/Theorems`), a security bound (`Fv/Security`), the
Rust verifier `verify/src` translated to Lean by Charon and Aeneas (`Fv/Extracted`), and the proof that the
translation computes the specification (`Fv/Refine`, `Fv/Loop`). The hash function is a parameter
(`Fv.HashModel`): every theorem holds for every hash function, except the SHA-256 examples and the security bound.

## What is machine-checked

1. **Specification**, replayed (a test, not a proof). `Fv.verify` transcribes the verification of SPEC.
   Run with an executable SHA-256 (`Fv.Sha256.hash`, which gives the FIPS 180-4 example digests by kernel
   evaluation), it accepts the 6 vectors of `vectors/vectors.jsonl`, each with the number of hash calls it
   states, and rejects 14,188 mutations of them: a bit flipped in each signature byte, each parameter field
   changed by one, a longer message, another or a 256-byte context, a changed first or last key byte, a
   shorter or longer signature.
2. **Structure** ([table](#specification-theorems)). For a fixed seed and valid parameter set, distinct
   in-domain (address, payload) pairs give distinct hash inputs. Parsing inverts serialising. An accepting
   verification makes exactly `hashCalls` hash calls. The specified signer is complete, and chains, trees,
   FORS openings and the parameter binding bind their values.
3. **Refinement** ([details](#refinement-of-the-rust-verifier)). The Rust `verify`, as translated, never
   panics and returns what `Fv.verify` returns for its parameter set (false if not canonically encoded).
4. **Security** ([details](#security-bound)). Where SHA-256 is a random oracle, an adversary with Q hash
   queries and at most 2^34 signing queries (about 17.2 billion) outputs a new accepted B34_37C (context,
   message, signature) triple with probability at most (13Q + 3441)/2^130: about 126.3 bits. B32_37: the
   same form, at 2^32 signing queries (about 4.3 billion).

`proofs/scripts/check.py` rebuilds the 54 modules from scratch with warnings as errors, refuses `sorry`,
`axiom`, `native_decide` and similar words, and checks that the 7004 declarations, among them the 318 theorems
it lists by name (all those cited here), depend on the axioms `propext`, `Classical.choice`, `Quot.sound` only.

## Refinement of the Rust verifier

`Fv.Refine.verify_refines` (`proofs/Fv/Refine/Verify.lean`) covers `verify` and every function it calls:

    theorem verify_refines [HashModel] (rp : slh_dsa_fv.Params) (pk : Array U8 32#usize)
        (ctx msg sig : Slice U8) :
        slh_dsa_fv.verify rp pk ctx msg sig ⦃ b =>
          b = (canonical rp && Fv.verify (toSpec rp) (slh_dsa_fv.toBytes pk.val)
            (slh_dsa_fv.toBytes ctx.val) (slh_dsa_fv.toBytes msg.val) (slh_dsa_fv.toBytes sig.val)) ⦄

For every hash function, parameter encoding `rp`, public key, context, message and signature, the Rust
`verify` translated by Charon and Aeneas terminates without panic and returns
`canonical rp && Fv.verify (toSpec rp) pk ctx msg sig`. `x ⦃ b => P b ⦄` is total correctness in Aeneas:
`x` returns some `b` with `P b`, with no panic, failed bounds check, integer overflow or divergence.
`Fv.Refine.toSpec` is the set that `rp` encodes; `Fv.Refine.canonical` means at most two layers, and a zero
second tree with one layer.

- `Fv.Refine.verify_refines_B34_37C`, `Fv.Refine.verify_refines_B32_37`: `verify` called with the constant
  `sets::B34_37C` (or `sets::B32_37`) returns exactly `Fv.verify` with `Fv.Sets.B34_37C` (or
  `Fv.Sets.B32_37`), with no panic, on every input.
- `Fv.Refine.sets_ALL_spec`: `sets::ALL`, from which the program takes its set, holds these two in this order.

| `verify/src` | Theorems | Status |
| --- | --- | --- |
| `lib.rs` `verify` | `Fv.Refine.verify_refines`, `Fv.Refine.verify_rejects_invalid`, `Fv.Refine.verify_rejects_long_ctx`, `Fv.Refine.verify_rejects_wrong_len` | proved, every input |
| `lib.rs` `Params::{is_valid, signature_len, hash_calls, height, encode}`, `layer_ok` | `Fv.Refine.is_valid_refines`, `Fv.Refine.signature_len_refines`, `Fv.Refine.hash_calls_refines`, `Fv.Refine.height_refines`, `Fv.Refine.encode_refines`, `Fv.Refine.layer_ok_spec` | proved; `height`, `encode` on canonical encodings with `1 ≤ layers` |
| `lib.rs` `words`, `bits`, `wots_sum` with `lane_mask`, `word_digit_sum` | `Fv.Refine.words_bits_refines`, `Fv.Refine.words_wots_sum_all_refines` | proved; `bits` for `1 ≤ n ≤ 64` and `off + n ≤ 256`; `wots_sum` for `1 ≤ lgw ≤ 8` and `l·lgw ≤ 256` |
| `lib.rs` `bound_seed`, `message_digest` | `Fv.Refine.bound_seed_refines`, `Fv.Refine.message_digest_refines` | proved; `bound_seed` on canonical encodings with `1 ≤ layers`; `message_digest` when `ctx ≤ 255` bytes and `sig ≥ 20` bytes |
| `lib.rs` chains: `chain_step`, `chain_w16`, `chain_into`, `wots_one`, `wots_word16`, `wots_layer` | `Fv.Refine.chain_w16_spec`, `Fv.Refine.chain_into_spec`, `Fv.Refine.wots_layer_spec` | proved under range and buffer hypotheses that `verify` meets |
| `lib.rs` trees: `put*`, `halves`, `set_adrs2`, `load_sibling`, `bin_*`, `quat_*`, `climb*`, `fors_tree*`, `layer` | `Fv.Refine.climb_spec`, `Fv.Refine.fors_tree_spec`, `Fv.Refine.layer_spec` | same |
| `hash.rs` `set_adrs`, `set_b7`, `set_b8` | `Fv.Refine.write_adrs_encode` | proved for `28 ≤ buf.length` and matching `Adrs` fields |
| `hash.rs` `sha256`, `sha256_to` | modelled by hand ([trusted](#trusted-not-proved)); `sha256_uncounted` and the counter of the feature `count` are not translated | trusted |
| `sets.rs` | `Fv.Refine.sets_B34_37C_spec`, `Fv.Refine.sets_B32_37_spec`, `Fv.Refine.sets_ALL_spec`, `Fv.Sets.checked` | proved; `Fv/Spec/Sets.lean` is generated from `sets.rs` and compared |

## Security bound

The game `Fv.Security.sufCmaGameUniformPub` (`proofs/Fv/Security/UniformOracle.lean`), for a set p:

1. SHA-256 is a random oracle. PK.seed is any 16 bytes and SK.seed is uniform. Each hash input of the key
   (binding, WOTS public keys, tree and FORS nodes, secret chain and FORS values) gets a uniform 32-byte
   output, each WOTS+C counter search runs from 0, and any other input gets a uniform output when first asked.
2. The adversary receives the public key and makes, adaptively, at most Q hash queries and q signing queries.
3. For a new (ctx, msg) the signer draws a uniform 16-byte R, tries message counters from 0 to `maxMsgCtr` − 1,
   and returns the signature that `Fv.sign` computes on the game's oracle (`Fv.Security.sign_mkHashModel`),
   or a refusal if no counter works or ctx exceeds 255 bytes. A repeated (ctx, msg) gets its first answer.
4. The adversary wins if `Fv.verify`, on the same oracle, accepts its output (ctx*, msg*, sig*) and the
   signer never returned that triple.
5. If a WOTS+C search finds no counter below `maxWotsCtr`, the game ends and the adversary loses.

For every valid p, 16-byte PK.seed and adversary, `Fv.Security.rom_suf_cma_security_uniform_pub`
bounds the win probability when `maxWotsCtr` and `maxMsgCtr` are each at most 2^32.

    Pr[win] ≤ (3Q + 2·hashCalls) / 2^128 + (Q + 1) · ε(q)

Here `hashCalls` counts the hash calls of an accepting verification. Draw a leaf and its FORS indices
uniformly and independently q times. For an independent uniform digest, the probability of the FORS+C
event, averaged over the q draws, is ε(q) (`Fv.Security.epsBin`), as proved by
`Fv.Security.fors_avg_binomial`. The bound uses the full signing allowance q even if requests repeat.
The three 2^−128 terms per query are a fresh R that meets an input the adversary already asked, a query
that hits a secret value, and a second preimage of an output of the key.

| | B34_37C | B32_37 |
| --- | --- | --- |
| Signing queries q | up to 2^34 (about 17.2 billion) | up to 2^32 (about 4.3 billion) |
| hashCalls, and ε(q) at most | 430, 2^−130 | 426, 2^−130 |
| Bound | (13Q + 3441) / 2^130 | (13Q + 3409) / 2^130 |
| Theorem | `Fv.Security.B34_37C_suf_cma_uniform_pub_tight` | `Fv.Security.B32_37_suf_cma_uniform_pub_tight` |
| Bound at Q = 2^64 queries | about 2^−62.3 | about 2^−62.3 |

The coefficient of Q is 13/2^130, about 2^−126.30. The bounds also include the constant terms shown
in the table. SPEC estimates that the best known attack needs about 2^127.8 queries. That estimate
counts one 2^−128 term per query.

The fixed-table game `Fv.Security.sufCmaGame` fixes the oracle's public outputs in advance and programs the
signer's digests: its bound `Fv.Security.rom_suf_cma_security` has the same form but is not a random-oracle bound.

**Completeness of the uniform game.** `Fv.Security.sufCmaGameUniformPub_faithful_complete`
(`proofs/Fv/Security/UniformCorrectness.lean`) applies to valid parameters, a 16-byte seed and
`maxWotsCtr ≤ 2^32`. With probability 1 in the full specification game `Fv.Security.sufCmaGameUniformPubFull`,
whenever key generation succeeds there is a single total oracle agreeing with the key, all WOTS+C and
message counter searches and all lazy oracle answers. Every returned signature matches `Fv.sign` and
is accepted by `Fv.verify` on that oracle. For the production sets the translated verifier also accepts
the reply when the signed message fits in a Rust slice (`msg.length ≤ Usize.max`).

With one signing query, at most 255 context bytes and no hash queries, a replay adversary receives
an accepted signature with strictly positive probability for both production sets whenever
`1 ≤ maxWotsCtr, maxMsgCtr ≤ 2^32` (`Fv.Security.replayAdv_uniformPub_verifies_eq`,
`Fv.Security.B34_37C_replayAdv_uniformPub_verifies_pos`, `Fv.Security.B32_37_replayAdv_uniformPub_verifies_pos`).
Replaying it wins with probability 0 (`Fv.Security.replayAdv_uniformPub_loses`).

**Counter-search failure bounds.** `proofs/Fv/Security/CounterBounds.lean` bounds the probability that any
WOTS+C or message-counter search fails below `2^32` (about 4.3 billion), from the exact per-trial success
probabilities:

- For every valid `p`, `Fv.Security.prob_unifDigestVec_wots_exact` proves that one WOTS+C trial succeeds with
  probability `digitSumCount p.w p.l p.T / p.w^p.l`. Kernel evaluation (`Fv.Security.digitSumCount_16_32_136`)
  gives `1,380,068,283,921,956,377,946,093,925,910,180 / 2^128` (at least `1/2^18`, about `2^−17.91`) for both
  `B34_37C` and `B32_37` (`Fv.Security.B34_37C_wots_trial_exact`, `Fv.Security.B32_37_wots_trial_exact`). Over
  all keys at `maxWotsCtr = 2^32` (about 4.3 billion), the probability that any WOTS+C search fails is at most
  `1/2^16348` for `B34_37C` (`2^35 + 2^22` keys, `Fv.Security.B34_37C_wots_search_fail_le`) and at most
  `1/2^16350` for `B32_37` (`2^33 + 2^21` keys, `Fv.Security.B32_37_wots_search_fail_le`).
- For every valid `p`, `Fv.Security.prob_unifDigestVec_zeroOK` proves that one message-counter trial succeeds
  with probability `2^−z`. At `z = 19` and `maxMsgCtr = 2^32` (about 4.3 billion), one message-counter search
  fails with probability at most `1/2^8192` (`Fv.Security.B34_37C_msg_ctr_one_fail_le`,
  `Fv.Security.B32_37_msg_ctr_one_fail_le`); across the whole game (single-pass refusal at `outer = 0`), a
  message-counter search fails with probability at most `Q/2^128 + 1/2^8158` for `B34_37C` at `q ≤ 2^34`
  (about 17.2 billion, `Fv.Security.B34_37C_msg_search_fail_le`) and at most `Q/2^128 + 1/2^8160` for `B32_37`
  at `q ≤ 2^32` (about 4.3 billion, `Fv.Security.B32_37_msg_search_fail_le`).
- In the full specification game `Fv.Security.sufCmaGameUniformPubFull`, the following bounds use the
  signing caps above and both search limits set to 2^32 (about 4.3 billion attempts per search).
  - A win or any failed search (`Pr[win ∨ anySearchFailed]`) has probability at most
    `(13Q + 3441)/2^130 + 1/2^8157` for `B34_37C` (`Fv.Security.B34_37C_suf_cma_uniform_pub_or_fail_tight`)
    and `(13Q + 3409)/2^130 + 1/2^8159` for `B32_37` (`Fv.Security.B32_37_suf_cma_uniform_pub_or_fail_tight`).
  - Explicit sum form (`Pr[win] + Pr[anySearchFailed]`): at most `(17Q + 3441)/2^130 + 1/2^8157` for `B34_37C`
    (`Fv.Security.B34_37C_suf_cma_uniform_pub_add_any_fail`) and `(17Q + 3409)/2^130 + 1/2^8159` for `B32_37`
    (`Fv.Security.B32_37_suf_cma_uniform_pub_add_any_fail`), and for WOTS+C search failure alone,
    `Fv.Security.B34_37C_suf_cma_uniform_pub_add_wots_fail` (`+ 1/2^16348`) and
    `Fv.Security.B32_37_suf_cma_uniform_pub_add_wots_fail` (`+ 1/2^16350`).
- With both limits set to 2^32, one signing query, at most 255 context bytes and no hash queries,
  `Fv.Security.B34_37C_replayAdv_uniformPub_verifies_ge` and `Fv.Security.B32_37_replayAdv_uniformPub_verifies_ge`
  give a probability of at least `1 − 1/2^8191` that `Fv.verify` accepts the replay.

**From the Rust verifier to the bound.** `Fv.Refine.sufCmaGameUniformPubRust` (`proofs/Fv/Refine/Security.lean`)
is the same game as `Fv.Security.sufCmaGameUniformPub`, except that its win check runs the translated Rust
verifier `slh_dsa_fv.verify` with `slh_dsa_fv.sets.B34_37C` (or `slh_dsa_fv.sets.B32_37`) on the game's
realised oracle. The gate pins the types of `Fv.Refine.B34_37C_rust_suf_cma_uniform_pub_tight` and
`Fv.Refine.B32_37_rust_suf_cma_uniform_pub_tight`. For a 16-byte seed and each search limit at most
2^32, they bound the win probability for every adversary by (13Q + 3441)/2^130 for B34_37C at
q ≤ 2^34 (about 17.2 billion) and (13Q + 3409)/2^130 for B32_37 at q ≤ 2^32 (about 4.3 billion).

The gate also pins `Fv.Refine.sufCmaGameUniformPubRust_eq`. For a 16-byte seed and either production
set, the Rust and specification games have equal winning probabilities if the final output message fits
in a Rust slice for every public-key byte string and every branch of the answer tree, including unreachable
branches. This condition leaves signing queries unrestricted. For messages that fit,
`Fv.Refine.runRustVerify_B34_37C` and `Fv.Refine.runRustVerify_B32_37` show that the translated verifier
returns the specification's answer without panic.

## Specification theorems

For every hash function. A collision is two different inputs whose outputs agree on their first 16 bytes.

| SPEC area | Proved | Theorems |
| --- | --- | --- |
| Parameters | the sets of `sets.rs` are valid, with their sizes and hash calls; the size formula | `Fv.Sets.checked`, `Fv.Params.sigLen_eq` |
| Hash inputs | the 12-byte address is injective on valid parameters; different types never share an address; for a fixed seed and valid set, distinct in-domain (address, payload) pairs give distinct inputs; no input starts with an HMAC key block | `Fv.Adrs.encode_injective_on_domain`, `Fv.Adrs.encode_ne_of_type_ne`, `Fv.Security.tweakInput_inDomain_inj`, `Fv.tweakInput_ne_hmac` |
| Parameter binding | ENC is injective on valid sets; the binding input differs from every other input and determines PK.seed and the set; a key's signature accepted under another valid set yields a collision of the two binding inputs or a second preimage of PK.root (deterministic, no probability) | `Fv.Params.enc_injective`, `Fv.tweakInput_ne_bindInput`, `Fv.bindInput_injective`, `Fv.cross_set_forgery` |
| Signature layout | parsing and serialising are inverse at the right size; any other length is rejected with no hash call | `Fv.parse_bytes`, `Fv.parse_of_wellFormed`, `Fv.verify_wrong_length` |
| Message digest | indices and zero bits are the digest bits of step 1; an accepted signature has its z bits at 0; the input determines its fields | `Fv.forsIndex_eq_bits`, `Fv.leafIndex_eq_bits`, `Fv.verify_zero_bits`, `Fv.msgInput_inj` |
| WOTS+C | two accepted digit vectors, one at most the other, are equal; a WOTS+C signature accepted under an honest key has the signed digits, or reveals an honest chain value below the published one, or contains a collision | `Fv.digits_dominance`, `Fv.chain_binding`, `Fv.wots_forgery_signed`, `Fv.wots_forgery_unused` |
| Trees and FORS | the signer's path climbs to the root for any arity schedule; two different well-formed openings at the same position of the same tree, with the same arity schedule and correctly sized paths, yield a collision if they reach the same node or folded top. So do two distinct well-formed FORS openings giving one P_0 for one digest and instance | `Fv.climb_authPath`, `Fv.climb_binding_pair`, `Fv.climbTop_binding_pair`, `Fv.forsMsg_binding` |
| Verification | an accepting verification makes exactly `hashCalls` hash calls | `Fv.verify_hashCalls` |
| Signing | the specified signer's signature is accepted, given counters that its searches return | `Fv.sign_complete_honest` |
| Forgery | a new accepted triple yields a same-address collision, a WOTS or FORS preimage, or the FORS+C event | `Fv.Security.suf_cma_extraction` |

## Trusted, not proved

- Lean's kernel and the axioms `propext`, `Classical.choice` and `Quot.sound`; the replay runs compiled code.
- That `Fv/Spec` says what SPEC says: a transcription, checked by reading and by the replay.
- That Charon 0.1.324 and Aeneas (nightly 2026-11-25) translate `verify/src` faithfully, and the prebuilt
  Aeneas library and Mathlib that `proofs/vendor` links to, which Lean imports without rechecking them.
- That the `sol_sha256` syscall (the `sha2` crate on a host) behaves as the hand-written model of `hash::sha256`
  and `hash::sha256_to` in `Fv/Extracted/FunsExternal.lean`: SHA-256 of the parts, written at `out[o..o + 32]`.
- The Rust compiler and the SBF code generation: the theorems are about the source as translated.
- The program (`program/src/lib.rs`) and the signer (`sign/`): not translated; their tests cover them.

## Not proved

- SHA-256 as it is: the bound treats it as a random oracle, with no Merkle–Damgård or compression structure.
- Several keys (multi-user security) and quantum adversaries.
- Hedged signing of one (ctx, msg) twice. The game draws one R per distinct (ctx, msg) and repeats its
  answer, which covers deterministic signing, and hedged signing when no (ctx, msg) is signed twice; a fresh
  R at every query would add about q·Q/2^128 to this proof.
- HMAC-SHA-256: the game draws R uniformly, an ideal randomiser; `SK.prf` is not in it.
- The number of hash calls the Rust verifier makes: tested with the vectors (feature `count`);
  `Fv.Refine.verify_accept_hash_calls` counts those of the specification.

## How to reproduce

Prerequisites:

- Lean 4.36.0 via `elan` (`leanprover/lean4:v4.36.0`) and Python 3.
- The supported Aeneas backend is `backends/lean` from release `nightly-2026.11.25-fb44cb4` with its
  prebuilt archive for Apple Silicon macOS at
  `backends/lean/.lake/lean-build-aeneas-arm64-apple-darwin24.6.0.tar.gz`.
  Use prebuilt copies of Mathlib at `v4.36.0` (git revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
  and the remaining dependencies pinned in Aeneas's `backends/lean/lake-manifest.json` (`batteries`,
  `Qq`, `aesop`, `proofwidgets`, `importGraph`, `LeanSearchClient`, `plausible`). `Cli` is optional.
- Link those prebuilt copies into `proofs/vendor/` once with:

      bash proofs/scripts/link-aeneas.sh AENEAS_BACKEND LAKE_PACKAGES UNPACK_DIR

  The script checks the source digest of `AENEAS_BACKEND` (`backends/lean`). For each required package
  in `LAKE_PACKAGES` it checks that the literal `.git/HEAD` text matches the pinned revision and that
  `.lake/build/lib/lean` exists as a directory. Use ordinary detached checkouts. The package binaries
  are trusted. For a fresh unpacking, the script verifies the archive's SHA-256 digest and extracts it
  into an empty `UNPACK_DIR`. For reuse it checks the recorded digest and presence of `lib/lean/Aeneas.olean`.
  It links `aeneas-lean`, `aeneas-build` and `lean-packages` under `proofs/vendor/`. The proof build only
  reads through these links. The target permissions are unchanged.
- To regenerate and compare both extracted files byte for byte, run `proofs/scripts/extract.sh --check`
  with a clean `verify/`, Charon `0.1.324` (commit `695be3d6292e988eedd8afcb7a709146a0ff4f01`),
  Aeneas `nightly-2026.11.25-fb44cb4` and Rust `nightly-2026-09-17`.

Run the full check:

    python3 proofs/scripts/check.py

It runs one Lean process at a time, compiles the Aeneas-dependent modules directly with `lean` against
`proofs/vendor/` so Lake never rebuilds or writes to the vendored libraries, takes 4 to 6 minutes, and
ends with:

    PASS 6 vectors, 14188 mutations rejected
    Audited 7004 declarations in 54 modules; 318 listed theorems depend on propext, Classical.choice, Quot.sound only.
    LEAN.md matches the run: its names exist, its theorems are in the lists, its counts are these.
    CHECK PASSED

The check compares both `Fv/Extracted` header digests with the current verifier sources and compares
`Fv/Spec/Sets.lean` with the rendering of `verify/src/sets.rs`. It checks this page's backticked
names in the `Fv` and `slh_dsa_fv` namespaces and the five run totals shown above.

`Fv/Security/Statements.lean` pins the 11 definitions and 35 theorem types restated there by definitional
equality. The Aeneas-dependent check in `scripts/Audit.lean.in` pins the three Rust theorem types named
[above](#security-bound), the two `_tight` bounds and the general game equality. Shared dependencies
can change on both sides of a pin.
