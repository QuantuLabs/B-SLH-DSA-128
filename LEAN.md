# Lean proofs

This Lean 4 development checks B-SLH-DSA-128 against its [specification](docs/SPEC.md). It holds an
executable specification (`BSlhDsa128/Spec`), its theorems (`BSlhDsa128/Theorems`) and security bounds
(`BSlhDsa128/Security`). Charon and Aeneas translate the Rust verifier (`verify/src`), the Solana program
(`program/src`) and 24 functions of the Rust signer (`sign/src`) to Lean (`BSlhDsa128/Extracted`), and
refinement proofs relate them to the specification (`BSlhDsa128/Refine`, `BSlhDsa128/Loop`).

The hash function is a parameter (`BSlhDsa128.HashModel`). Every theorem holds for every hash function,
except the SHA-256 examples, the signer’s SHA-256 lemmas, which use the executable SHA-256
(`BSlhDsa128.Sha256.hash`), and the security bounds, which treat SHA-256 as a random oracle.

## What is machine-checked

| Area | Result | Details |
| --- | --- | --- |
| Specification | With an executable SHA-256, accepts the 5 vectors with their stated hash-call counts and rejects 10,469 mutations of them (a test, not a proof) | [Reproduce](#how-to-reproduce) |
| Structure | Distinct hash inputs, exact hash-call count, signer completeness, binding of chains, trees, FORS openings and parameters | [Table](#specification-theorems) |
| Rust verifier | Never panics and returns the specification’s answer on every input | [Refinement](#refinement) |
| Solana program | In a model of the Pinocchio runtime, never panics and accepts exactly the instructions that parse as SPEC says and verify | [Refinement](#refinement) |
| Rust signer | Returns a signature only if the specification accepts it; its translated helpers compute the specification’s values, around hand-written HMAC and SHA-256 models | [Refinement](#refinement) |
| Security | Forgery bounds in the classical random-oracle model, for the games described below | [Bounds](#security-bounds) |

The mutations flip a bit in each signature byte, change each parameter field by one, lengthen the message,
change the context or make it 256 bytes, change the first or last key byte, and shorten or lengthen the
signature. `proofs/scripts/check.py` rebuilds 69 modules with warnings as errors, rejects `sorry`, `axiom`,
`native_decide` and similar shortcuts, and audits 9404 declarations. The 430 listed theorems, including every
theorem cited here, depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Refinement

`BSlhDsa128.Refine.verify_refines` (`proofs/BSlhDsa128/Refine/Verify.lean`) covers `verify` and every function
it calls:

    theorem verify_refines [HashModel] (rp : b_slh_dsa_128.Params) (pk : Array U8 32#usize)
        (ctx msg sig : Slice U8) :
        b_slh_dsa_128.verify rp pk ctx msg sig ⦃ b =>
          b = (canonical rp && BSlhDsa128.verify (toSpec rp) (b_slh_dsa_128.toBytes pk.val)
            (b_slh_dsa_128.toBytes ctx.val) (b_slh_dsa_128.toBytes msg.val) (b_slh_dsa_128.toBytes sig.val)) ⦄

`x ⦃ b => P b ⦄` is total correctness in Aeneas: `x` returns some `b` with `P b`, with no panic, failed bounds
check, integer overflow or divergence. `BSlhDsa128.Refine.toSpec` is the set that `rp` encodes;
`BSlhDsa128.Refine.canonical` means at most two layers, and a zero second tree with one layer. With the constant
`sets::B_SLH_DSA_128`, `verify` returns exactly `BSlhDsa128.verify` with `BSlhDsa128.Sets.B_SLH_DSA_128`
(`BSlhDsa128.Refine.verify_refines_B_SLH_DSA_128`).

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

**Solana program.** In a hand-written model of the Pinocchio runtime, the translated entrypoint
`b_slh_dsa_128_program.process` (`proofs/BSlhDsa128/Refine/Program.lean`) terminates without panic for every
hash function, instruction and account list. `BSlhDsa128.Refine.process_ok_iff` proves that it returns `Ok ()`
exactly when `BSlhDsa128.Refine.parseProgramIx` accepts the instruction and `BSlhDsa128.verify` accepts with
`BSlhDsa128.Sets.B_SLH_DSA_128`. `BSlhDsa128.Refine.process_refines` gives the result in every case (`Custom 1`
when the instruction parses and verification fails), and `BSlhDsa128.Refine.process_refines_rust_verify`
states it against the translated Rust verifier. The parser follows the byte layouts of SPEC "Solana program":
`BSlhDsa128.Refine.process_inline_ok_iff` and `BSlhDsa128.Refine.process_staged_ok_iff` cover the inline form
(no account) and the staged form (one non-duplicated borrowable account holding the signature, and an exact
header); duplicated accounts and two or more accounts are rejected
(`BSlhDsa128.Refine.process_duplicated_rejects`, `BSlhDsa128.Refine.process_many_accounts_rejects`).

**Rust signer.** Charon and Aeneas translate 24 functions and `lanes::IV` of the unmodified signer;
`proofs/BSlhDsa128/Refine/SignLanes.lean` and `proofs/BSlhDsa128/Refine/Sign.lean` prove them under the
stated range, buffer and callback hypotheses.

| `sign/src` | Theorems | Result |
| --- | --- | --- |
| `lanes.rs` `State::{new, update, finish, search}`, `hash4`, `block44`, `step` | `BSlhDsa128.Refine.lanes_state_new_spec`, `BSlhDsa128.Refine.lanes_state_update_spec`, `BSlhDsa128.Refine.lanes_state_finish_spec`, `BSlhDsa128.Refine.lanes_state_search_spec`, `BSlhDsa128.Refine.lanes_hash4_spec`, `BSlhDsa128.Refine.lanes_block44_spec`, `BSlhDsa128.Refine.lanes_step_spec` | SHA-256 of the input; the counter-search buffer, evaluated by a hand-written model; `hash4` up to 119 bytes |
| `lib.rs` `Shape::{levels, s, arity}`, `Signer::shape`, `trunc`, `h4`, `lane_order` | `BSlhDsa128.Refine.shape_levels_spec`, `BSlhDsa128.Refine.shape_s_spec`, `BSlhDsa128.Refine.shape_arity_spec`, `BSlhDsa128.Refine.signer_shape_spec`, `BSlhDsa128.Refine.trunc_spec`, `BSlhDsa128.Refine.h4_spec`, `BSlhDsa128.Refine.lane_order_spec` | SPEC tree shapes and truncation; the rotated lane order of the fault checks gives the same lanes |
| `lib.rs` `Signer::{public_key, prefix, pre, input}` | `BSlhDsa128.Refine.signer_public_key_spec`, `BSlhDsa128.Refine.signer_prefix_spec`, `BSlhDsa128.Refine.signer_pre_spec`, `BSlhDsa128.Refine.signer_input_spec` | public key and addressed hash inputs |
| `lib.rs` `Signer::{randomizer, wots_search, fors_sk, chain}`, `auth` | `BSlhDsa128.Refine.signer_randomizer_spec`, `BSlhDsa128.Refine.signer_wots_search_spec`, `BSlhDsa128.Refine.signer_fors_sk_spec`, `BSlhDsa128.Refine.signer_chain_spec`, `BSlhDsa128.Refine.auth_spec` | randomiser input and truncation, WOTS+C search input, FORS secrets, chains below 2^32 steps, authentication-path assembly |
| `lib.rs` `Signer::sign` | `BSlhDsa128.Refine.signer_sign_long_ctx_rejects`, `BSlhDsa128.Refine.signer_sign_hedged_rand_err`, `BSlhDsa128.Refine.signer_sign_some_spec`, `BSlhDsa128.Refine.signer_sign_ok_implies_verify` | contexts over 255 bytes rejected; a random-source error returned as `RandomUnavailable`; a signature returned only if `BSlhDsa128.verify` accepts it under the signer’s public key |

`BSlhDsa128.Refine.signer_sign_ok_implies_verify` holds for every hash function and every behaviour of the
untranslated signing routine and random source (`b_slh_dsa_128_sign.SignEnv`), for a signer whose last tree
level holds a node: any normal return of `Ok sig` has a context of at most 255 bytes, canonical parameters and
a signature that the specification accepts under `pk_seed ∥ root`. It rests on the signer’s final self-check.
That signing terminates or succeeds, and that the constructor builds the right root, is not proved.
`BSlhDsa128.Refine.signer_randomizer_spec` checks the input layout and truncation around a hand-written HMAC
model, not the Rust HMAC code ([trusted](#trusted-not-proved)).

## Security bounds

Every game is classical: the adversary is an adaptive query tree. Q counts the adversary’s hash queries only;
key generation, signing and the final verification are not counted. q counts signing queries, refusals
included. In the HMAC games both HMAC hashes are asked of the same oracle.

The base game `BSlhDsa128.Security.sufCmaGameUniformPub` (`proofs/BSlhDsa128/Security/UniformOracle.lean`), for
a valid parameter set:

1. SHA-256 is a random oracle. PK.seed is any 16 bytes and SK.seed is uniform. The key’s hash inputs get
   uniform 32-byte outputs, and any other input gets a uniform output when first asked.
2. The adversary receives the public key and makes, adaptively, at most Q hash queries and q signing queries.
3. For a new (ctx, msg), the signer draws a uniform 16-byte R, runs one message-counter search and returns the
   signature that `BSlhDsa128.sign` computes on the game’s oracle (`BSlhDsa128.Security.sign_mkHashModel`), or a
   refusal. A repeated (ctx, msg) gets its first answer.
4. The adversary wins if `BSlhDsa128.verify` accepts a (ctx*, msg*, sig*) that the signer never returned. A
   failed WOTS+C counter search ends the game as a loss.

With each counter search limited to at most 2^32 attempts (about 4.3 billion),
`BSlhDsa128.Security.rom_suf_cma_security_uniform_pub` proves

    Pr[win] ≤ (3Q + 2·hashCalls) / 2^128 + (Q + 1) · ε(q)

`hashCalls` is the hash-call count of an accepting verification, and ε(q) is the probability of the FORS+C
event averaged over q signatures (`BSlhDsa128.Security.epsBin`, `BSlhDsa128.Security.fors_avg_binomial`). The
three 2^−128 terms per query bound a fresh R meeting an earlier query, a query hitting a secret value, and a
second preimage of a key output.

For B-SLH-DSA-128, with at most 2^34 signing queries per key (about 17.2 billion), ε(q) ≤ 2^−130:

| Game | Bound | Theorem |
| --- | --- | --- |
| Base game | (13Q + 3441) / 2^130 | `BSlhDsa128.Security.B_SLH_DSA_128_suf_cma_uniform_pub_tight` |
| Base game, win checked by the translated Rust verifier | (13Q + 3441) / 2^130 | `BSlhDsa128.Refine.B_SLH_DSA_128_rust_suf_cma_uniform_pub_tight` |
| Full game, win or any failed search (limits 2^32) | (13Q + 3441) / 2^130 + 1 / 2^8157 | `BSlhDsa128.Security.B_SLH_DSA_128_suf_cma_uniform_pub_or_fail_tight` |
| Fresh uniform R at every signing query, no cache | (9Q + 3441) / 2^130 + q·Q / 2^128 + q·(q − 1) / 2^129 | `BSlhDsa128.Security.B_SLH_DSA_128_suf_cma_uniform_pub_hedged_tight` |
| Fresh uniform R, each (ctx, msg) signed once | (13Q + 3441) / 2^130 | `BSlhDsa128.Security.B_SLH_DSA_128_suf_cma_uniform_pub_hedged_distinctSign_tight` |
| SPEC randomiser, deterministic | (17Q + 3441) / 2^130 + q·(q − 1) / 2^257 | `BSlhDsa128.Security.B_SLH_DSA_128_suf_cma_uniform_pub_hmac_det_tight` |
| SPEC randomiser, hedged | (13Q + 3441) / 2^130 + q·Q / 2^128 + q·(q − 1) / 2^128 + q·(q − 1) / 2^257 | `BSlhDsa128.Security.B_SLH_DSA_128_suf_cma_uniform_pub_hmac_hedged_tight` |
| SPEC randomiser, hedged, each (ctx, msg) signed once | (17Q + 3441) / 2^130 + q·(q − 1) / 2^257 | `BSlhDsa128.Security.B_SLH_DSA_128_suf_cma_uniform_pub_hmac_hedged_distinctSign_tight` |
| U keys with independent key tables, base signer | U · (13Q + 3441) / 2^130 + U·(U − 1) / 2^128 | `BSlhDsa128.Security.B_SLH_DSA_128_suf_cma_multi_user_tight` |

- The coefficient of Q in the base game is 13/2^130, about 2^−126.3. At Q = 2^64 the bound is about 2^−62.3.
- q·Q / 2^128 bounds a fresh R meeting an earlier adversary query when one message is signed again with a new
  R. At q = 2^34 and Q = 2^64 it is 2^−30, the largest term of the two unrestricted hedged rows.
- q·(q − 1) / 2^129 and q·(q − 1) / 2^128 bound repeated randomisers, Q / 2^128 inside 17Q bounds guessing
  SK.prf, and q·(q − 1) / 2^257 bounds colliding inner HMAC digests.
- U·(U − 1) / 2^128 bounds two keys sharing a seed. At U = 2^20 keys (about 1.05 million) and Q = 2^64, the
  U-key bound is about 2^−42.3.

**Full game.** In `BSlhDsa128.Security.sufCmaGameUniformPubFull`, every returned signature is the one
`BSlhDsa128.sign` computes and is accepted (`BSlhDsa128.Security.sufCmaGameUniformPub_faithful_complete`).

**SPEC randomiser.** `BSlhDsa128.Security.specRandomiser` computes
R = Trunc16(HMAC-SHA-256(SK.prf, rand ∥ outer ∥ 0x00 ∥ len(ctx) ∥ ctx ∥ M)), with SK.prf uniform and
independent of the key. With `BSlhDsa128.Sha256.hash` it reproduces the randomiser of `vectors/vectors.jsonl`
(`BSlhDsa128.Security.specRandomiser_vector_check`). The deterministic game
(`BSlhDsa128.Security.sufCmaGameUniformPubHmacDet`) uses rand = PK.seed, and
`BSlhDsa128.Security.rom_suf_cma_security_uniform_pub_hmac_fixed` gives the same bound for any fixed rand, such
as a stuck random source. The hedged game (`BSlhDsa128.Security.sufCmaGameUniformPubHmacHedged`) draws a fresh
16-byte rand at every query. Both games fix outer = 0 and refuse when that message-counter search fails, where
SPEC and the Rust signer move to the next outer.

**Signing each message once.** `BSlhDsa128.Security.Adv.DistinctSign` restricts the adaptive query tree so
that no (ctx, msg) pair is asked of the signer twice along any path
(`proofs/BSlhDsa128/Security/DistinctSign.lean`). For any adversary in this class, the no-cache game equals
the base game (`BSlhDsa128.Security.sufCmaGameUniformPubHedged_eq_uniformPub_of_distinctSign`), and the hedged
SPEC-randomiser game meets the deterministic-mode bound
(`BSlhDsa128.Security.rom_suf_cma_security_uniform_pub_hmac_hedged_distinctSign`), still with outer = 0 and
refusal on the first failed message-counter search.

**U keys.** `BSlhDsa128.Security.sufCmaGameMultiUser` draws U keys with independent uniform PK.seed and
SK.seed and samples each key’s hash outputs in its own table; during the attack these tables and a shared
lazy oracle answer the queries. The adversary sees every public key, makes Q shared hash queries and at most
2^34 signing queries per key, and wins with a new accepted signature under a key of its choice. Signing uses
the base game’s signer, not HMAC. When all seeds differ, a win on one key maps to the one-key game with no
extra query (`BSlhDsa128.Security.prob_multi_winOnUser_le`). Seed collisions cost U·(U − 1)/2^128
(`BSlhDsa128.Security.prob_keyCollision_le`), and the bound holds even when any collision counts as a win
(`BSlhDsa128.Security.sufCmaGameMultiUserOrCollision`). At U = 1 the game equals the base game averaged over
PK.seed (`BSlhDsa128.Security.sufCmaGameMultiUser_one_eq`). That this experiment matches ordinary key
generation on one shared oracle is not proved.

**Rust verifier.** `BSlhDsa128.Refine.sufCmaGameUniformPubRust_eq` shows that the base game whose win check
runs the translated Rust verifier has the same winning probability as the specification game, when every
message the adversary can output fits in a Rust slice.

**The games are not empty.** With both limits at 2^32, one signing query yields an accepted signature with
probability at least 1 − 1/2^8191 in the base game, the no-cache game, both SPEC-randomiser games and the
U-key game at U = 1 (`BSlhDsa128.Security.B_SLH_DSA_128_replayAdv_uniformPub_verifies_ge`,
`BSlhDsa128.Security.B_SLH_DSA_128_hedged_replay_verifies_ge`,
`BSlhDsa128.Security.B_SLH_DSA_128_hmacDet_replay_verifies_ge`,
`BSlhDsa128.Security.B_SLH_DSA_128_hmacHedged_replay_verifies_ge`,
`BSlhDsa128.Security.B_SLH_DSA_128_multiUser_one_replay_verifies_ge`), and replaying it wins with probability 0
(`BSlhDsa128.Security.replayAdv_uniformPub_loses`, `BSlhDsa128.Security.replayAdv_hedged_loses`,
`BSlhDsa128.Security.replayAdv_hmacHedged_loses`, `BSlhDsa128.Security.multiUser_replay_loses`). That
one-query adversary and an adversary asking q pairwise distinct messages satisfy
`BSlhDsa128.Security.Adv.DistinctSign` (`BSlhDsa128.Security.replayAdv_distinctSign`,
`BSlhDsa128.Security.distinctSignAdv_distinctSign`), while the two-query same-message adversary does not
(`BSlhDsa128.Security.not_signTwiceAdv_distinctSign`). In the no-cache game, signing one message twice gives
two different R and signature bytes with probability at least 1 − 1/2^127
(`BSlhDsa128.Security.B_SLH_DSA_128_hedged_sign_twice_distinct_ge`); that theorem does not state that both are
accepted.

**Counter searches.** With limits of 2^32 attempts, a WOTS+C search fails with probability at most 1/2^16348
over all keys (`BSlhDsa128.Security.B_SLH_DSA_128_wots_search_fail_le`), one message-counter search at most
1/2^8192 (`BSlhDsa128.Security.B_SLH_DSA_128_msg_ctr_one_fail_le`), and any message-counter search of the game
at most Q/2^128 + 1/2^8158 (`BSlhDsa128.Security.B_SLH_DSA_128_msg_search_fail_le`). The success probability of
one trial is exact (`BSlhDsa128.Security.prob_unifDigestVec_wots_exact`,
`BSlhDsa128.Security.B_SLH_DSA_128_wots_trial_exact`, `BSlhDsa128.Security.prob_unifDigestVec_zeroOK`).

The fixed-table game `BSlhDsa128.Security.sufCmaGame` fixes the oracle’s public outputs in advance; its bound
`BSlhDsa128.Security.rom_suf_cma_security` has the same form but is not a random-oracle bound.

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

- Lean’s kernel and the axioms `propext`, `Classical.choice` and `Quot.sound`; the replay runs compiled code.
- That `BSlhDsa128/Spec` says what SPEC says: a transcription, checked by reading and by the replay.
- That Charon 0.1.324 and Aeneas (nightly 2026-11-25) translate `verify/src`, `program/src` and the translated
  signer functions faithfully, and the prebuilt Aeneas library and Mathlib that `proofs/vendor` links to,
  which Lean imports without rechecking.
- That the `sol_sha256` syscall (the `sha2` crate on a host) behaves as the hand-written model of `hash::sha256`
  and `hash::sha256_to` in `BSlhDsa128/Extracted/FunsExternal.lean`.
- That Pinocchio’s entrypoint macro, `InstructionContext` and `AccountView` behave as the hand-written model in
  `BSlhDsa128/Extracted/Program/TypesExternal.lean` and `BSlhDsa128/Extracted/Program/FunsExternal.lean`, and
  that the runtime deserialises the program input correctly.
- That the signer’s hand-written models in `BSlhDsa128/Extracted/Sign/TypesExternal.lean` and
  `BSlhDsa128/Extracted/Sign/FunsExternal.lean` match the Rust code: `lanes::{compress, compress4, digest,
  put_value, hmac}` (with `sha2` and the AArch64 NEON code), the Rust library calls and `Zeroizing`. The HMAC
  model ignores the Rust length counter, which stays exact while 86 + |ctx| + |msg| < 2^61 bytes.
- The Rust compiler and the SBF code generation: the theorems are about the source as translated.

## Not proved

- SHA-256 as it is: the bounds treat it as a random oracle, with no Merkle–Damgård or compression structure.
- Quantum adversaries: the random-oracle proofs are classical.
- That the U-key experiment matches ordinary key generation on one shared oracle, and U-key bounds with the
  SPEC randomiser or with a fresh R at every query.
- The retry over outer of SPEC and the Rust signer: the games refuse after the first failed message-counter
  search.
- The rest of the signer, covered by its tests: key generation and its root, the signing routine
  `Signer::signature`, the parallel tree and counter routines, `lanes::{Search::hash4, State::finish4, step4}`,
  which have no model, erasure (`zeroize`) and the random source (`getrandom`); and that signing terminates and
  succeeds.
- The number of hash calls the Rust verifier makes: tested with the vectors (feature `count`);
  `BSlhDsa128.Refine.verify_accept_hash_calls` counts those of the specification.

## How to reproduce

Prerequisites: Lean 4.36.0 through `elan` and Python 3; the Aeneas backend `backends/lean` of release
`nightly-2026.11.25-fb44cb4` with its prebuilt archive for Apple Silicon macOS
(`backends/lean/.lake/lean-build-aeneas-arm64-apple-darwin24.6.0.tar.gz`); prebuilt Mathlib `v4.36.0` (revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) and the other dependencies pinned in Aeneas’s
`backends/lean/lake-manifest.json`. Link them into `proofs/vendor/` once; the script checks the digests and
revisions, and the proof build only reads through the links:

    bash proofs/scripts/link-aeneas.sh AENEAS_BACKEND LAKE_PACKAGES UNPACK_DIR

`proofs/scripts/extract.sh --check` regenerates every extracted file and compares it byte for byte. It needs
clean `verify/`, `program/` and `sign/`, Charon `0.1.324` (commit `695be3d6292e988eedd8afcb7a709146a0ff4f01`),
Aeneas `nightly-2026.11.25-fb44cb4` and Rust `nightly-2026-09-17`.

Run the full check, which takes 4 to 6 minutes with one Lean process at a time:

    python3 proofs/scripts/check.py

It ends with:

    PASS 5 vectors, 10469 mutations rejected
    Audited 9404 declarations in 69 modules; 430 listed theorems depend on propext, Classical.choice, Quot.sound only.
    LEAN.md matches the run: its names exist, its theorems are in the lists, its counts are these.
    CHECK PASSED

The check also compares the `BSlhDsa128/Extracted` digests with the current `verify/`, `program/` and `sign/`
sources, and `BSlhDsa128/Spec/Sets.lean` with `verify/src/sets.rs`. `BSlhDsa128/Security/Statements.lean` pins 26
definition equations and 58 theorem types by definitional equality. `scripts/Audit.lean.in` pins the Rust security
theorem types named above, the program theorems `BSlhDsa128.Refine.process_refines_rust_verify` and
`BSlhDsa128.Refine.process_ok_iff`, and the signer theorems `BSlhDsa128.Refine.signer_randomizer_spec`,
`BSlhDsa128.Refine.signer_wots_search_spec`, `BSlhDsa128.Refine.signer_fors_sk_spec`,
`BSlhDsa128.Refine.signer_chain_spec` and `BSlhDsa128.Refine.signer_sign_ok_implies_verify`.
