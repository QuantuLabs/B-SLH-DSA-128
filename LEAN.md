# Lean proofs

This Lean 4 development covers B-SLH-DSA-128 verification as described in the
[specification](docs/SPEC.md). It contains an executable specification
(`BSlhDsa128/Spec`), its theorems (`BSlhDsa128/Theorems`) and a security bound
(`BSlhDsa128/Security`).

Charon and Aeneas translate the Rust verifier in `verify/src`, the Solana
program wrapper in `program/src`, and the translatable core of the Rust signer
in `sign/src` to Lean (`BSlhDsa128/Extracted`). Refinement proofs show that
these translations compute the specification (`BSlhDsa128/Refine`,
`BSlhDsa128/Loop`).

The hash function is a parameter (`BSlhDsa128.HashModel`). Every theorem holds
for every hash function except the SHA-256 examples and the security bound.

## What is machine-checked

1. **Specification**, replayed (a test, not a proof). `BSlhDsa128.verify` transcribes the verification of SPEC.
   Run with an executable SHA-256 (`BSlhDsa128.Sha256.hash`, which gives the FIPS 180-4 example digests by kernel
   evaluation), it accepts the 5 vectors of `vectors/vectors.jsonl`, each with the number of hash calls it
   states, and rejects 10,469 mutations of them: a bit flipped in each signature byte, each parameter field
   changed by one, a longer message, another or a 256-byte context, a changed first or last key byte, a
   shorter or longer signature.
2. **Structure** ([table](#specification-theorems)). For a fixed seed and valid parameter set, distinct
   in-domain (address, payload) pairs give distinct hash inputs. Parsing inverts serialising. An accepting
   verification makes exactly `hashCalls` hash calls. The specified signer is complete, and chains, trees,
   FORS openings and the parameter binding bind their values.
3. **Refinement** ([details](#refinement-of-the-rust-verifier)). The Rust `verify`, as translated, never
   panics and returns what `BSlhDsa128.verify` returns for its parameter set (false if not canonically encoded).
   The translated Solana program entrypoint `b_slh_dsa_128_program.process` never panics and accepts an
   instruction if and only if it parses under SPEC "Solana program" (inline or staged form) and
   `BSlhDsa128.verify` accepts for `B_SLH_DSA_128`. Twenty-four functions and `lanes::IV` of the unmodified
   Rust signer (`sign/src`) are translated and proved against `BSlhDsa128.Sha256.hash`,
   `BSlhDsa128.Security.specRandomiser`, and `BSlhDsa128.verify`, including streaming SHA-256,
   counter-search padding, the SPEC HMAC-SHA-256 randomiser,
   WOTS+C chains, FORS secrets, authentication-path assembly, lane-rotation invariance, and the top-level
   `b_slh_dsa_128_sign.Signer.sign` self-check gate against `BSlhDsa128.verify`.
4. **Security** ([details](#security-bound)). Where SHA-256 is a random oracle, an adversary with Q hash
   queries and at most 2^34 signing queries (about 17.2 billion) outputs a new accepted B-SLH-DSA-128 (context,
   message, signature) triple with probability at most (13Q + 3441)/2^130: about 126.3 bits.

`proofs/scripts/check.py` rebuilds 68 modules with warnings as errors and rejects
`sorry`, `axiom`, `native_decide` and related shortcuts. It checks 9300 declarations.
The 395 listed theorems, including those cited here, depend only on `propext`,
`Classical.choice` and `Quot.sound`.

## Refinement of the Rust verifier

`BSlhDsa128.Refine.verify_refines` (`proofs/BSlhDsa128/Refine/Verify.lean`) covers `verify` and every function it calls:

    theorem verify_refines [HashModel] (rp : b_slh_dsa_128.Params) (pk : Array U8 32#usize)
        (ctx msg sig : Slice U8) :
        b_slh_dsa_128.verify rp pk ctx msg sig ⦃ b =>
          b = (canonical rp && BSlhDsa128.verify (toSpec rp) (b_slh_dsa_128.toBytes pk.val)
            (b_slh_dsa_128.toBytes ctx.val) (b_slh_dsa_128.toBytes msg.val) (b_slh_dsa_128.toBytes sig.val)) ⦄

For every hash function, parameter encoding `rp`, public key, context, message and signature, the Rust
`verify` translated by Charon and Aeneas terminates without panic and returns
`canonical rp && BSlhDsa128.verify (toSpec rp) pk ctx msg sig`. `x ⦃ b => P b ⦄` is total correctness in Aeneas:
`x` returns some `b` with `P b`, with no panic, failed bounds check, integer overflow or divergence.
`BSlhDsa128.Refine.toSpec` is the set that `rp` encodes; `BSlhDsa128.Refine.canonical` means at most two layers, and a zero
second tree with one layer.

- `BSlhDsa128.Refine.verify_refines_B_SLH_DSA_128`: `verify` called with the constant
  `sets::B_SLH_DSA_128` returns exactly `BSlhDsa128.verify` with `BSlhDsa128.Sets.B_SLH_DSA_128`, with no panic, on every input.
- `BSlhDsa128.Refine.sets_ALL_spec`: `sets::ALL` holds the production set.

| `verify/src` | Theorems | Status |
| --- | --- | --- |
| `lib.rs` `verify` | `BSlhDsa128.Refine.verify_refines`, `BSlhDsa128.Refine.verify_rejects_invalid`, `BSlhDsa128.Refine.verify_rejects_long_ctx`, `BSlhDsa128.Refine.verify_rejects_wrong_len` | proved, every input |
| `lib.rs` `Params::{is_valid, signature_len, hash_calls, height, encode}`, `layer_ok` | `BSlhDsa128.Refine.is_valid_refines`, `BSlhDsa128.Refine.signature_len_refines`, `BSlhDsa128.Refine.hash_calls_refines`, `BSlhDsa128.Refine.height_refines`, `BSlhDsa128.Refine.encode_refines`, `BSlhDsa128.Refine.layer_ok_spec` | proved; `height`, `encode` on canonical encodings with `1 ≤ layers` |
| `lib.rs` `words`, `bits`, `wots_sum` with `lane_mask`, `word_digit_sum` | `BSlhDsa128.Refine.words_bits_refines`, `BSlhDsa128.Refine.words_wots_sum_all_refines` | proved; `bits` for `1 ≤ n ≤ 64` and `off + n ≤ 256`; `wots_sum` for `1 ≤ lgw ≤ 8` and `l·lgw ≤ 256` |
| `lib.rs` `bound_seed`, `message_digest` | `BSlhDsa128.Refine.bound_seed_refines`, `BSlhDsa128.Refine.message_digest_refines` | proved; `bound_seed` on canonical encodings with `1 ≤ layers`; `message_digest` when `ctx ≤ 255` bytes and `sig ≥ 20` bytes |
| `lib.rs` chains: `chain_step`, `chain_w16`, `chain_into`, `wots_one`, `wots_word16`, `wots_layer` | `BSlhDsa128.Refine.chain_w16_spec`, `BSlhDsa128.Refine.chain_into_spec`, `BSlhDsa128.Refine.wots_layer_spec` | proved under range and buffer hypotheses that `verify` meets |
| `lib.rs` trees: `put*`, `halves`, `set_adrs2`, `load_sibling`, `bin_*`, `quat_*`, `climb*`, `fors_tree*`, `layer` | `BSlhDsa128.Refine.climb_spec`, `BSlhDsa128.Refine.fors_tree_spec`, `BSlhDsa128.Refine.layer_spec` | same |
| `hash.rs` `set_adrs`, `set_b7`, `set_b8` | `BSlhDsa128.Refine.write_adrs_encode` | proved for `28 ≤ buf.length` and matching `Adrs` fields |
| `hash.rs` `sha256`, `sha256_to` | modelled by hand ([trusted](#trusted-not-proved)); `sha256_uncounted` and the counter of the feature `count` are not translated | trusted |
| `sets.rs` | `BSlhDsa128.Refine.sets_B_SLH_DSA_128_spec`, `BSlhDsa128.Refine.sets_ALL_spec`, `BSlhDsa128.Sets.checked` | proved; `BSlhDsa128/Spec/Sets.lean` is generated from `sets.rs` and compared |

**Solana program wrapper.** `proofs/BSlhDsa128/Refine/Program.lean` proves total correctness of the
translated entrypoint `b_slh_dsa_128_program.process` (`program/src/lib.rs`) for every hash function,
instruction byte slice and account list:

- `BSlhDsa128.Refine.process_refines` proves that `b_slh_dsa_128_program.process` terminates without panic
  and returns `Err err` when `BSlhDsa128.Refine.parseProgramIx` rejects the instruction, `Ok ()` when it
  parses and `BSlhDsa128.verify` accepts with `BSlhDsa128.Sets.B_SLH_DSA_128`, and `Err (Custom 1)` when it
  parses and verification returns false.
- `BSlhDsa128.Refine.process_refines_rust_verify` states the same equality directly against the translated
  Rust verifier `BSlhDsa128.Refine.runRustVerify` with `b_slh_dsa_128.sets.B_SLH_DSA_128`.
- `BSlhDsa128.Refine.process_ok_iff` composes with the verifier refinement: `b_slh_dsa_128_program.process`
  returns `Ok ()` if and only if the instruction parses under SPEC "Solana program" and `BSlhDsa128.verify`
  accepts with `BSlhDsa128.Sets.B_SLH_DSA_128`.
- `BSlhDsa128.Refine.process_inline_ok_iff` and `BSlhDsa128.Refine.process_staged_ok_iff` specialize the
  equivalence to the inline form (zero accounts, `len(ctx) ∥ ctx ∥ pk ∥ msg ∥ sig`) and the staged form (one
  non-duplicated borrowable account carrying `sig`, exact header `len(ctx) ∥ ctx ∥ pk ∥ msg` with no trailing
  bytes). `BSlhDsa128.Refine.process_duplicated_rejects` and `BSlhDsa128.Refine.process_many_accounts_rejects`
  prove that duplicated accounts and two or more accounts always return `InvalidInstructionData`.

**Signer core (`sign/src`).** Charon and Aeneas translate twenty-four functions and `lanes::IV` from
unmodified `sign/src` into `BSlhDsa128/Extracted/Sign/{Types,Funs}.lean`, with external models in
`BSlhDsa128/Extracted/Sign/{TypesExternal,FunsExternal}.lean`. Total correctness of every translated
function is proved in `proofs/BSlhDsa128/Refine/SignLanes.lean` and `proofs/BSlhDsa128/Refine/Sign.lean`:

- **SHA-256 lanes and search padding (`sign/src/lanes.rs`).**
  `BSlhDsa128.Refine.lanes_state_new_spec`, `BSlhDsa128.Refine.lanes_state_update_spec`, and
  `BSlhDsa128.Refine.lanes_state_finish_spec` prove that the streaming SHA-256 state (`lanes::State`)
  computes `BSlhDsa128.Sha256.hash` of the concatenated chunks.
  `BSlhDsa128.Refine.lanes_state_search_spec` proves that `lanes::State::search` produces the exact
  one-block or two-block pre-padded search buffer whose evaluation on any 32-bit big-endian counter `ctr`
  equals `BSlhDsa128.Sha256.hash (absorbed ∥ be ctr 4)`.
  `BSlhDsa128.Refine.lanes_hash4_spec` proves that 4-lane hashing computes `BSlhDsa128.Sha256.hash` on all
  four lanes for messages up to 119 bytes. `BSlhDsa128.Refine.lanes_block44_spec` and
  `BSlhDsa128.Refine.lanes_step_spec` prove the single-block 44-byte SHA-256 step used in WOTS+C chains.
- **Shapes, addressing, and lane-rotation invariance (`sign/src/lib.rs`).**
  `BSlhDsa128.Refine.shape_levels_spec`, `BSlhDsa128.Refine.shape_s_spec`,
  `BSlhDsa128.Refine.shape_arity_spec`, and `BSlhDsa128.Refine.signer_shape_spec` prove the tree-shape
  formulas of SPEC "Trees". `BSlhDsa128.Refine.trunc_spec` and `BSlhDsa128.Refine.h4_spec` prove 16-byte
  truncation and 4-lane truncated hashing. `BSlhDsa128.Refine.lane_order_spec` proves that the rotated
  re-computation order used by the signer's fault checks (`rot = true`) permutes and unpermutes lanes back
  to `[g 0, g 1, g 2, g 3]`, matching `rot = false`.
  `BSlhDsa128.Refine.signer_public_key_spec`, `BSlhDsa128.Refine.signer_prefix_spec`,
  `BSlhDsa128.Refine.signer_pre_spec`, and `BSlhDsa128.Refine.signer_input_spec` prove public-key assembly
  and addressed hash-input layout against `BSlhDsa128.Adrs.encode`.
- **Randomiser, counter-search input, FORS secret, WOTS+C chain, and authentication path.**
  `BSlhDsa128.Refine.signer_randomizer_spec` proves that `b_slh_dsa_128_sign.Signer.randomizer` computes
  `BSlhDsa128.Security.specRandomiser` for every 16-byte `rand`, `outer`, message and context up to 255 bytes.
  `BSlhDsa128.Refine.signer_wots_search_spec` proves that `b_slh_dsa_128_sign.Signer.wots_search` builds the
  exact `BSlhDsa128.wotsDigestInput` search buffer.
  `BSlhDsa128.Refine.signer_fors_sk_spec` proves `b_slh_dsa_128_sign.Signer.fors_sk` against
  `BSlhDsa128.forsSecret`. `BSlhDsa128.Refine.signer_chain_spec` proves `b_slh_dsa_128_sign.Signer.chain`
  against `BSlhDsa128.wotsSecret` and `BSlhDsa128.chain` for every step count below 2^32 (about 4.3 billion).
  `BSlhDsa128.Refine.auth_spec` proves `b_slh_dsa_128_sign.auth` against `BSlhDsa128.authPath` for every
  valid mixed binary/quaternary tree shape.
- **Top-level `Signer::sign` and self-check integrity.**
  `BSlhDsa128.Refine.signer_sign_long_ctx_rejects`, `BSlhDsa128.Refine.signer_sign_hedged_rand_err`,
  `BSlhDsa128.Refine.signer_sign_some_spec`, and `BSlhDsa128.Refine.signer_sign_ok_implies_verify` cover
  `b_slh_dsa_128_sign.Signer.sign` universally over every `BSlhDsa128.HashModel` and every implementation
  of the external `getrandom` and `Signer::signature` environment (`b_slh_dsa_128_sign.SignEnv`). Contexts
  longer than 255 bytes always return `ContextTooLong`, entropy errors propagate as `RandomFailed`, and
  whenever `b_slh_dsa_128_sign.Signer.sign` returns `Ok sig`, the context is at most 255 bytes, the signer's
  parameter set is canonical, and `BSlhDsa128.verify` accepts `sig` under the signer's public key.

## Security bound

The game `BSlhDsa128.Security.sufCmaGameUniformPub` (`proofs/BSlhDsa128/Security/UniformOracle.lean`), for a set p:

1. SHA-256 is a random oracle. PK.seed is any 16 bytes and SK.seed is uniform. Each hash input of the key
   (binding, WOTS public keys, tree and FORS nodes, secret chain and FORS values) gets a uniform 32-byte
   output, each WOTS+C counter search runs from 0, and any other input gets a uniform output when first asked.
2. The adversary receives the public key and makes, adaptively, at most Q hash queries and q signing queries.
3. For a new (ctx, msg) the signer draws a uniform 16-byte R, tries message counters from 0 to `maxMsgCtr` − 1,
   and returns the signature that `BSlhDsa128.sign` computes on the game's oracle (`BSlhDsa128.Security.sign_mkHashModel`),
   or a refusal if no counter works or ctx exceeds 255 bytes. A repeated (ctx, msg) gets its first answer.
4. The adversary wins if `BSlhDsa128.verify`, on the same oracle, accepts its output (ctx*, msg*, sig*) and the
   signer never returned that triple.
5. If a WOTS+C search finds no counter below `maxWotsCtr`, the game ends and the adversary loses.

For every valid p, 16-byte PK.seed and adversary, `BSlhDsa128.Security.rom_suf_cma_security_uniform_pub`
bounds the win probability when `maxWotsCtr` and `maxMsgCtr` are each at most 2^32.

    Pr[win] ≤ (3Q + 2·hashCalls) / 2^128 + (Q + 1) · ε(q)

Here `hashCalls` counts the hash calls of an accepting verification. Draw a leaf and its FORS indices
uniformly and independently q times. For an independent uniform digest, the probability of the FORS+C
event, averaged over the q draws, is ε(q) (`BSlhDsa128.Security.epsBin`), as proved by
`BSlhDsa128.Security.fors_avg_binomial`. The bound uses the full signing allowance q even if requests repeat.
The three 2^−128 terms per query are a fresh R that meets an input the adversary already asked, a query
that hits a secret value, and a second preimage of an output of the key.

| Measure | B-SLH-DSA-128 |
| --- | --- |
| Signing queries q | up to 2^34 (about 17.2 billion) |
| Hash calls per accepted verification | 430 |
| Maximum ε(q) | 2^−130 |
| Bound | (13Q + 3441) / 2^130 |
| Theorem | `BSlhDsa128.Security.B_SLH_DSA_128_suf_cma_uniform_pub_tight` |
| Bound at Q = 2^64 queries | about 2^−62.3 |

The coefficient of Q is 13/2^130, about 2^−126.30. The bounds also include the constant terms shown
in the table. SPEC estimates that the best known attack needs about 2^127.8 queries. That estimate
counts one 2^−128 term per query.

The fixed-table game `BSlhDsa128.Security.sufCmaGame` fixes the oracle's public outputs in advance and programs the
signer's digests: its bound `BSlhDsa128.Security.rom_suf_cma_security` has the same form but is not a random-oracle bound.

**Completeness of the uniform game.** `BSlhDsa128.Security.sufCmaGameUniformPub_faithful_complete`
(`proofs/BSlhDsa128/Security/UniformCorrectness.lean`) applies to valid parameters, a 16-byte seed and
`maxWotsCtr ≤ 2^32`. With probability 1 in the full specification game `BSlhDsa128.Security.sufCmaGameUniformPubFull`,
whenever key generation succeeds there is a single total oracle agreeing with the key, all WOTS+C and
message counter searches and all lazy oracle answers. Every returned signature matches `BSlhDsa128.sign` and
is accepted by `BSlhDsa128.verify` on that oracle. For the production set the translated verifier also accepts
the reply when the signed message fits in a Rust slice (`msg.length ≤ Usize.max`).

With one signing query, at most 255 context bytes and no hash queries, a replay adversary receives
an accepted signature with strictly positive probability for the production set whenever
`1 ≤ maxWotsCtr, maxMsgCtr ≤ 2^32` (`BSlhDsa128.Security.replayAdv_uniformPub_verifies_eq`,
`BSlhDsa128.Security.B_SLH_DSA_128_replayAdv_uniformPub_verifies_pos`).
Replaying it wins with probability 0 (`BSlhDsa128.Security.replayAdv_uniformPub_loses`).

**Counter-search failure bounds.** `proofs/BSlhDsa128/Security/CounterBounds.lean` bounds the probability that any
WOTS+C or message-counter search fails below `2^32` (about 4.3 billion), from the exact per-trial success
probabilities:

- For every valid `p`, `BSlhDsa128.Security.prob_unifDigestVec_wots_exact` proves that one WOTS+C trial succeeds with
  probability `digitSumCount p.w p.l p.T / p.w^p.l`. Kernel evaluation (`BSlhDsa128.Security.digitSumCount_16_32_136`)
  gives `1,380,068,283,921,956,377,946,093,925,910,180 / 2^128` (at least `1/2^18`, about `2^−17.91`) for
  B-SLH-DSA-128 (`BSlhDsa128.Security.B_SLH_DSA_128_wots_trial_exact`). Over
  all keys at `maxWotsCtr = 2^32` (about 4.3 billion), the probability that any WOTS+C search fails is at most
  `1/2^16348` for B-SLH-DSA-128 (`2^35 + 2^22` keys, `BSlhDsa128.Security.B_SLH_DSA_128_wots_search_fail_le`).
- For every valid `p`, `BSlhDsa128.Security.prob_unifDigestVec_zeroOK` proves that one message-counter trial succeeds
  with probability `2^−z`. At `z = 19` and `maxMsgCtr = 2^32` (about 4.3 billion), one message-counter search
  fails with probability at most `1/2^8192` (`BSlhDsa128.Security.B_SLH_DSA_128_msg_ctr_one_fail_le`); across the whole game (single-pass refusal at `outer = 0`), a
  message-counter search fails with probability at most `Q/2^128 + 1/2^8158` for B-SLH-DSA-128 at `q ≤ 2^34`
  (about 17.2 billion, `BSlhDsa128.Security.B_SLH_DSA_128_msg_search_fail_le`).
- In the full specification game `BSlhDsa128.Security.sufCmaGameUniformPubFull`, the following bounds use the
  signing cap above and both search limits set to 2^32 (about 4.3 billion attempts per search).
  - A win or any failed search (`Pr[win ∨ anySearchFailed]`) has probability at most
    `(13Q + 3441)/2^130 + 1/2^8157` for B-SLH-DSA-128 (`BSlhDsa128.Security.B_SLH_DSA_128_suf_cma_uniform_pub_or_fail_tight`).
  - Explicit sum form (`Pr[win] + Pr[anySearchFailed]`): at most `(17Q + 3441)/2^130 + 1/2^8157` for B-SLH-DSA-128
    (`BSlhDsa128.Security.B_SLH_DSA_128_suf_cma_uniform_pub_add_any_fail`), and for WOTS+C search failure alone,
    `BSlhDsa128.Security.B_SLH_DSA_128_suf_cma_uniform_pub_add_wots_fail` (`+ 1/2^16348`).
- With both limits set to 2^32, one signing query, at most 255 context bytes and no hash queries,
  `BSlhDsa128.Security.B_SLH_DSA_128_replayAdv_uniformPub_verifies_ge`
  gives a probability of at least `1 − 1/2^8191` that `BSlhDsa128.verify` accepts the replay.

**Hedged signing (no cache for repeated messages).** `BSlhDsa128.Security.sufCmaGameUniformPubHedged`
(`proofs/BSlhDsa128/Security/Hedged.lean`) drops the cache of `sufCmaGameUniformPub`: every signing query
with at most 255 context bytes draws a fresh uniform 16-byte randomiser `R` and runs the message-counter
search, even when the same `(ctx, msg)` was signed before. For every valid `p`, 16-byte seed, search limits
at most `2^32` (about 4.3 billion) and adaptive adversary with `Q` hash queries and `q` signing queries,
`BSlhDsa128.Security.rom_suf_cma_security_uniform_pub_hedged` proves:

    Pr[win] ≤ (2Q + 2·hashCalls) / 2^128 + (2·q·Q + q·(q − 1)) / 2^129 + (Q + 1) · ε(q)

For B-SLH-DSA-128 at `q ≤ 2^34` (about 17.2 billion),
`BSlhDsa128.Security.B_SLH_DSA_128_suf_cma_uniform_pub_hedged_tight` gives:

    Pr[win] ≤ (9Q + 3441) / 2^130 + q·Q / 2^128 + q·(q − 1) / 2^129

Here `q·Q / 2^128` is the probability that a fresh `R` meets an earlier hash query and `q·(q − 1) / 2^129`
is the birthday bound on repeating an earlier `R`. At `q = 2^34` (about 17.2 billion) and `Q = 2^64` (about
18.4 billion billion), the extra term `q·Q / 2^128` is `2^−30` and `q·(q − 1) / 2^129` is below `2^−61`.
At `maxWotsCtr = maxMsgCtr = 2^32` (about 4.3 billion), `BSlhDsa128.Security.B_SLH_DSA_128_hedged_sign_twice_distinct_ge`
confirms that signing the same `(ctx, msg)` twice (with at most 255 context bytes) yields two distinct
randomisers and distinct signatures with probability at least `1 − 1/2^127`.

**Randomiser as SPEC defines it (HMAC-SHA-256).** `proofs/BSlhDsa128/Security/HmacRandomiser.lean` replaces
the ideal uniform `R` with the exact SPEC randomiser `BSlhDsa128.Security.specRandomiser`:

    R = Trunc16(HMAC-SHA-256(SK.prf, rand (16) ∥ outer (4) ∥ 0x00 ∥ len(ctx) (1) ∥ ctx ∥ M))

at `outer = 0`, where `SK.prf` is a fresh uniform 16-byte secret independent of `SK.seed` and the key
tables, and both the inner hash (`BSlhDsa128.Security.hmacInnerInput`) and outer hash
(`BSlhDsa128.Security.hmacOuterInput`) of HMAC-SHA-256 are queried on the game's single shared random oracle.
By kernel reduction (`BSlhDsa128.Security.specRandomiser_vector_check`), `BSlhDsa128.Security.specRandomiser`
with `BSlhDsa128.Sha256.hash` reproduces the 16-byte randomiser of `vectors/vectors.jsonl`.

Both SPEC modes are proved for every valid `p`, 16-byte seed, search limits at most `2^32` (about 4.3 billion)
and adaptive adversary with `Q` hash queries and `q` signing queries:

- **Deterministic mode** (`BSlhDsa128.Security.sufCmaGameUniformPubHmacDet`, `rand = PK.seed`, no artificial
  message cache; repeated `(ctx, msg)` queries settle identically through the oracle).
  `BSlhDsa128.Security.rom_suf_cma_security_uniform_pub_hmac_det` proves
  `Pr[win] ≤ (4Q + 2·hashCalls) / 2^128 + q·(q − 1) / 2^257 + (Q + 1) · ε(q)`.
  The general theorem `BSlhDsa128.Security.rom_suf_cma_security_uniform_pub_hmac_fixed` proves the same
  bound for any fixed 16-byte `rand` (including a stuck-constant random source).
  For B-SLH-DSA-128 at `q ≤ 2^34` (about 17.2 billion),
  `BSlhDsa128.Security.B_SLH_DSA_128_suf_cma_uniform_pub_hmac_det_tight` gives:

      Pr[win] ≤ (17Q + 3441) / 2^130 + q·(q − 1) / 2^257

  The extra `Q / 2^128` (`4Q / 2^130`) accounts for guessing `SK.prf` via an HMAC-keyed hash query and
  `q·(q − 1) / 2^257` is the birthday bound on inner 256-bit HMAC digests colliding.
- **Hedged mode** (`BSlhDsa128.Security.sufCmaGameUniformPubHmacHedged`, drawing fresh uniform 16-byte
  `rand` on every signing query). `BSlhDsa128.Security.rom_suf_cma_security_uniform_pub_hmac_hedged` proves
  `Pr[win] ≤ (3Q + 2·hashCalls) / 2^128 + (q·Q + q·(q − 1)) / 2^128 + q·(q − 1) / 2^257 + (Q + 1) · ε(q)`.
  For B-SLH-DSA-128 at `q ≤ 2^34` (about 17.2 billion),
  `BSlhDsa128.Security.B_SLH_DSA_128_suf_cma_uniform_pub_hmac_hedged_tight` gives:

      Pr[win] ≤ (13Q + 3441) / 2^130 + q·Q / 2^128 + q·(q − 1) / 2^128 + q·(q − 1) / 2^257

  Here `q·(q − 1) / 2^129` from repeating a fresh 16-byte `rand` combines with the `q·(q − 1) / 2^129`
  randomiser-collision term into `q·(q − 1) / 2^128`, alongside `Q / 2^128` for guessing `SK.prf` and
  `q·(q − 1) / 2^257` for inner-digest collisions.

For both modes at `maxWotsCtr = maxMsgCtr = 2^32` (about 4.3 billion), one signing query with at most 255
context bytes and no hash queries yields an accepted replay signature with probability at least
`1 − 1/2^8191` (`BSlhDsa128.Security.B_SLH_DSA_128_hmacDet_replay_verifies_ge`,
`BSlhDsa128.Security.B_SLH_DSA_128_hmacHedged_replay_verifies_ge`).

**Multi-user security (several keys).** `BSlhDsa128.Security.sufCmaGameMultiUser`
(`proofs/BSlhDsa128/Security/MultiUser.lean`) models `U` independent keys sharing one random oracle.
Each key draws an independent uniform 16-byte `PK.seed`, an independent uniform `SK.seed`, and runs WOTS+C
counter searches up to `maxWotsCtr`. An adaptive adversary receives all `U` public keys, makes at most `Q`
hash queries to the shared oracle and at most `qs u` signing queries to each user `u`, and wins by
outputting a fresh accepted forgery under any chosen target key `u*`.

When all `U` keys have pairwise distinct `PK.seed` and pairwise distinct derived `PK.seed′`
(`BSlhDsa128.Security.NoKeyCollision`), every user's hash inputs are disjoint from every other user's inputs.
A reduction using pre-sampled simulation tapes maps a forgery on any fixed target key `u*` directly to the
single-user uniform-oracle game with zero extra challenger queries (`BSlhDsa128.Security.prob_multi_winOnUser_le`).
Combining a union bound over all `U` keys with the key-collision bound `U·(U − 1) / 2^128`
(`BSlhDsa128.Security.prob_keyCollision_le`) proves, for every valid `p`, search limits at most `2^32`
(about 4.3 billion), and per-key signing cap `∀ u, qs u ≤ q`, that even in the stronger game
`BSlhDsa128.Security.sufCmaGameMultiUserOrCollision` where any key collision wins
(`BSlhDsa128.Security.rom_suf_cma_security_multi_user_or_collision`,
`BSlhDsa128.Security.rom_suf_cma_security_multi_user`):

    Pr[win] ≤ U · ((3Q + 2·hashCalls) / 2^128 + (Q + 1) · ε(q)) + U·(U − 1) / 2^128

For B-SLH-DSA-128 with `∀ u, qs u ≤ 2^34` (about 17.2 billion) signing queries per key,
`BSlhDsa128.Security.B_SLH_DSA_128_suf_cma_multi_user_tight` (and
`BSlhDsa128.Security.B_SLH_DSA_128_suf_cma_multi_user_or_collision_tight`) proves:

    Pr[win] ≤ U · (13Q + 3441) / 2^130 + U·(U − 1) / 2^128

At `U = 2^20` (about 1.05 million) keys and `Q = 2^64` (about 18.4 billion billion) hash queries, the bound
is about `2^−42.3`, with key-collision probability below `2^−88`. At `maxWotsCtr = 2^32` (about 4.3 billion),
the probability that any of the `U` keys fails WOTS+C search is at most `U / 2^16348`
(`BSlhDsa128.Security.B_SLH_DSA_128_multi_user_keygen_fail_le`). At `U = 1`, the multi-user game equals
`BSlhDsa128.Security.sufCmaGameUniformPub` averaged over uniform 16-byte `PK.seed`
(`BSlhDsa128.Security.sufCmaGameMultiUser_one_eq`); replaying a returned signature wins with probability 0
(`BSlhDsa128.Security.multiUser_replay_loses`), and at `U = 1` with both limits set to `2^32` (about 4.3 billion)
a single signing query yields an accepted replay with probability at least `1 − 1/2^8191`
(`BSlhDsa128.Security.B_SLH_DSA_128_multiUser_one_replay_verifies_ge`).

**From the Rust verifier to the bound.** `BSlhDsa128.Refine.sufCmaGameUniformPubRust` (`proofs/BSlhDsa128/Refine/Security.lean`)
is the same game as `BSlhDsa128.Security.sufCmaGameUniformPub`, except that its win check runs the translated Rust
verifier `b_slh_dsa_128.verify` with `b_slh_dsa_128.sets.B_SLH_DSA_128` on the game's
realised oracle. The gate pins the type of `BSlhDsa128.Refine.B_SLH_DSA_128_rust_suf_cma_uniform_pub_tight`. For a 16-byte seed and each search limit at most
2^32, it bounds the win probability for every adversary by (13Q + 3441)/2^130 for B-SLH-DSA-128 at
q ≤ 2^34 (about 17.2 billion).

The gate also pins `BSlhDsa128.Refine.sufCmaGameUniformPubRust_eq`. For a 16-byte seed and the production
set, the Rust and specification games have equal winning probabilities if the final output message fits
in a Rust slice for every public-key byte string and every branch of the answer tree, including unreachable
branches. This condition leaves signing queries unrestricted. For messages that fit,
`BSlhDsa128.Refine.runRustVerify_B_SLH_DSA_128` shows that the translated verifier
returns the specification's answer without panic.

## Specification theorems

For every hash function. A collision is two different inputs whose outputs agree on their first 16 bytes.

| SPEC area | Proved | Theorems |
| --- | --- | --- |
| Parameters | the sets of `sets.rs` are valid, with their sizes and hash calls; the size formula | `BSlhDsa128.Sets.checked`, `BSlhDsa128.Params.sigLen_eq` |
| Hash inputs | the 12-byte address is injective on valid parameters; different types never share an address; for a fixed seed and valid set, distinct in-domain (address, payload) pairs give distinct inputs; no input starts with an HMAC key block | `BSlhDsa128.Adrs.encode_injective_on_domain`, `BSlhDsa128.Adrs.encode_ne_of_type_ne`, `BSlhDsa128.Security.tweakInput_inDomain_inj`, `BSlhDsa128.tweakInput_ne_hmac` |
| Parameter binding | ENC is injective on valid sets; the binding input differs from every other input and determines PK.seed and the set; a key's signature accepted under another valid set yields a collision of the two binding inputs or a second preimage of PK.root (deterministic, no probability) | `BSlhDsa128.Params.enc_injective`, `BSlhDsa128.tweakInput_ne_bindInput`, `BSlhDsa128.bindInput_injective`, `BSlhDsa128.cross_set_forgery` |
| Signature layout | parsing and serialising are inverse at the right size; any other length is rejected with no hash call | `BSlhDsa128.parse_bytes`, `BSlhDsa128.parse_of_wellFormed`, `BSlhDsa128.verify_wrong_length` |
| Message digest | indices and zero bits are the digest bits of step 1; an accepted signature has its z bits at 0; the input determines its fields | `BSlhDsa128.forsIndex_eq_bits`, `BSlhDsa128.leafIndex_eq_bits`, `BSlhDsa128.verify_zero_bits`, `BSlhDsa128.msgInput_inj` |
| WOTS+C | two accepted digit vectors, one at most the other, are equal; a WOTS+C signature accepted under an honest key has the signed digits, or reveals an honest chain value below the published one, or contains a collision | `BSlhDsa128.digits_dominance`, `BSlhDsa128.chain_binding`, `BSlhDsa128.wots_forgery_signed`, `BSlhDsa128.wots_forgery_unused` |
| Trees and FORS | the signer's path climbs to the root for any arity schedule; two different well-formed openings at the same position of the same tree, with the same arity schedule and correctly sized paths, yield a collision if they reach the same node or folded top. So do two distinct well-formed FORS openings giving one P_0 for one digest and instance | `BSlhDsa128.climb_authPath`, `BSlhDsa128.climb_binding_pair`, `BSlhDsa128.climbTop_binding_pair`, `BSlhDsa128.forsMsg_binding` |
| Verification | an accepting verification makes exactly `hashCalls` hash calls | `BSlhDsa128.verify_hashCalls` |
| Signing | the specified signer's signature is accepted, given counters that its searches return | `BSlhDsa128.sign_complete_honest` |
| Forgery | a new accepted triple yields a same-address collision, a WOTS or FORS preimage, or the FORS+C event | `BSlhDsa128.Security.suf_cma_extraction` |

## Trusted, not proved

- Lean's kernel and the axioms `propext`, `Classical.choice` and `Quot.sound`; the replay runs compiled code.
- That `BSlhDsa128/Spec` says what SPEC says: a transcription, checked by reading and by the replay.
- That Charon 0.1.324 and Aeneas (nightly 2026-11-25) translate `verify/src`, `program/src`, and the
  twenty-four extracted functions (plus `lanes::IV`) of `sign/src` faithfully, and the prebuilt Aeneas
  library and Mathlib that `proofs/vendor` links to, which Lean imports without rechecking them.
- That the `sol_sha256` syscall (the `sha2` crate on a host) behaves as the hand-written model of `hash::sha256`
  and `hash::sha256_to` in `BSlhDsa128/Extracted/FunsExternal.lean`: SHA-256 of the parts, written at `out[o..o + 32]`.
- That Pinocchio's `lazy_program_entrypoint!` macro, `InstructionContext` and `AccountView` behave as the
  hand-written model in `BSlhDsa128/Extracted/Program/TypesExternal.lean` and
  `BSlhDsa128/Extracted/Program/FunsExternal.lean` (remaining account count, sequential account consumption,
  `instruction_data` access, and shared data borrow returning `AccountBorrowFailed` when unborrowable).
- The Rust compiler and the SBF code generation: the theorems are about the source as translated.
- The unextracted parts of the signer (`sign/src`), covered by its tests:
  - SHA-256 compression backends (`lanes::{compress, compress4, arm::compress4}`: `sha2::compress256` and
    `unsafe` AArch64 NEON SHA-2 intrinsics) and the `lanes` helpers blocked by iterator `zip` or
    region-abstraction joins (`lanes::{digest, put_value, hmac, Search::hash4, State::finish4, step4}`),
    modelled in `BSlhDsa128/Extracted/Sign/FunsExternal.lean` against `BSlhDsa128.Sha256.hash` and
    `BSlhDsa128.Security.specRandomiser`;
  - `zeroize` memory erasure on drop and `getrandom` OS randomness;
  - `rayon` parallel tree and counter routines (`grind`, `build`, `part`,
    `Signer::{new, fors, tree_part, first_counter, wots_leaves, fors_leaves, nodes4}`) and
    `Signer::signature` (early returns inside loops, unsupported by Aeneas). The self-check theorem
    `BSlhDsa128.Refine.signer_sign_ok_implies_verify` quantifies over every possible behaviour of
    `Signer::signature` and `getrandom`, so it does not trust them for verification soundness.

## Not proved

- SHA-256 as it is: the bound treats it as a random oracle, with no Merkle–Damgård or compression structure.
- Quantum adversaries (the random-oracle proof is classical).
- The number of hash calls the Rust verifier makes: tested with the vectors (feature `count`);
  `BSlhDsa128.Refine.verify_accept_hash_calls` counts those of the specification.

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
- To regenerate and compare all extracted files byte for byte, run `proofs/scripts/extract.sh --check`
  with clean `verify/`, `program/` and `sign/`, Charon `0.1.324` (commit `695be3d6292e988eedd8afcb7a709146a0ff4f01`),
  Aeneas `nightly-2026.11.25-fb44cb4` and Rust `nightly-2026-09-17`.

Run the full check:

    python3 proofs/scripts/check.py

It runs one Lean process at a time, compiles the Aeneas-dependent modules directly with `lean` against
`proofs/vendor/` so Lake never rebuilds or writes to the vendored libraries, takes 4 to 6 minutes, and
ends with:

    PASS 5 vectors, 10469 mutations rejected
    Audited 9300 declarations in 68 modules; 395 listed theorems depend on propext, Classical.choice, Quot.sound only.
    LEAN.md matches the run: its names exist, its theorems are in the lists, its counts are these.
    CHECK PASSED

The check compares the `BSlhDsa128/Extracted` header digests with the current `verify/`, `program/` and `sign/`
sources and compares `BSlhDsa128/Spec/Sets.lean` with the rendering of `verify/src/sets.rs`. It checks
this page's backticked names in the `BSlhDsa128`, `b_slh_dsa_128`, `b_slh_dsa_128_program` and
`b_slh_dsa_128_sign` namespaces and the five run totals shown above.

`BSlhDsa128/Security/Statements.lean` pins the 22 definitions and 45 theorem types restated there by definitional
equality. The Aeneas-dependent check in `scripts/Audit.lean.in` pins the two Rust security theorem types named
[above](#security-bound) (the `_tight` bound and the general game equality), the two Solana program theorem
types (`BSlhDsa128.Refine.process_refines_rust_verify` and `BSlhDsa128.Refine.process_ok_iff`), and five
signer core theorem types (`BSlhDsa128.Refine.signer_randomizer_spec`, `BSlhDsa128.Refine.signer_wots_search_spec`,
`BSlhDsa128.Refine.signer_fors_sk_spec`, `BSlhDsa128.Refine.signer_chain_spec`, and
`BSlhDsa128.Refine.signer_sign_ok_implies_verify`). Shared dependencies can change on both sides of a pin.
