import Fv.Theorems.Binding
import Fv.Security.Rom
import Fv.Security.Concrete
import Fv.Security.Correctness
import Fv.Security.EagerLazy
import Fv.Security.UniformOracle
import Fv.Security.UniformCorrectness
import Fv.Security.CounterBounds

/-! # Pinned statements and definitions

Each theorem below restates, in full, either the exact definition of a core specification/game
object (`rfl` pins) or the exact type of a main theorem of `Fv/Theorems/Binding` and `Fv/Security`
(proved by that theorem alone), so a change to a pinned definition or statement makes this module fail
to build. Only what is restated here is pinned: an `rfl` pin unfolds one definition, so the definitions
it calls (for example `runAdvReal`, `runAdvRealMsgCtr`, `searchWotsCtr`, `isFreshForgery`, `verifyT`)
and theorems not listed here can change without failing it. -/

namespace Fv
namespace Security

open NNQ Dist Fv.Sets

/-! ## Pinned specification and game definitions -/

theorem pinned_enc_def (p : Params) :
    p.enc =
      be p.d 1 ++ be (p.heights.getD 0 0) 1 ++ be (p.heights.getD 1 0) 1 ++
      be (p.quats.getD 0 0) 1 ++ be (p.quats.getD 1 0) 1 ++
      be p.k 1 ++ be p.a 1 ++ be p.fq 1 ++ be p.z 1 ++ be p.lgw 1 ++ be p.l 1 ++ be p.T 2 :=
  rfl

theorem pinned_boundSeed_def [HashModel] (p : Params) (seed : Bytes) :
    boundSeed p seed = (th seed .params p.enc).val :=
  rfl

theorem pinned_ValidPubTable_def (p : Params) (Y_pub : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) :
    ValidPubTable p Y_pub wctr =
      (∀ j < p.d, ∀ g < 2 ^ (p.h - (p.heights.take j).sum),
        let P := honestPY p Y_pub j g
        (wctr j g P).length = 4 ∧ (digits p (Y_pub (.wotsDigest j g)).toList).isSome) :=
  rfl

theorem pinned_epsBin_def (q h a k z : Nat) :
    epsBin q h a k z =
      ofFrac (epsBinNum q (2 ^ h) (2 ^ a) k) ((2 ^ h) ^ q * (2 ^ a) ^ (k * q) * 2 ^ z)
        (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos h)) (Nat.pow_pos (Nat.two_pow_pos a)))
          (Nat.two_pow_pos z)) :=
  rfl

theorem pinned_epsTouchard_def (q h a k z : Nat) :
    epsTouchard q h a k z =
      ofFrac (touchardNum q (2 ^ h) k) (2 ^ (k * h + k * a + z)) (Nat.two_pow_pos _) :=
  rfl

theorem pinned_finishVerify_def (p : Params) (seed root : Bytes)
    (detLookup : Bytes → Option (Vector UInt8 32))
    (ctx msg sig : Bytes) (tbl : List (Bytes × Vector UInt8 32)) :
    finishVerify p seed root detLookup ctx msg sig tbl =
      (let pk := seed ++ root
       if verifyGuard p pk ctx sig then
         let s := parse p sig
         let seed' := ((totalLookup detLookup tbl (bindInput p seed)).getD defaultVec32).toList.take 16
         let u0 := msgInput seed' root s.r ctx msg s.ctr
         match totalLookup detLookup tbl u0 with
         | some _ =>
           .bind (evalVerify p pk ctx msg sig detLookup (p.hashCalls - 2) tbl) fun r =>
           .pure ⟨r.1, r.2.1, tbl, r.2.2⟩
         | none =>
           .bind unifDigestVec fun v0 =>
           let tbl1 := (u0, v0) :: tbl
           .bind (evalVerify p pk ctx msg sig detLookup (p.hashCalls - 2) tbl1) fun r =>
           .pure ⟨r.1, r.2.1, tbl1, r.2.2⟩
       else
         .pure ⟨false, tbl, tbl, []⟩) :=
  rfl

theorem pinned_realInner_def (p : Params) (seed skSeed : Bytes) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) {Q q : Nat} (A : Bytes → Adv Q q)
    (Ds : List (Vector UInt8 32)) :
    realInner p seed skSeed Y_pub Y_sec wctr A Ds =
      (let pk := seed ++ pkRootY p Y_pub
       .bind (runAdvReal p seed skSeed Y_pub Y_sec wctr (A pk) [] [] Ds [] [] false) fun st =>
       .bind (finishVerify p seed (pkRootY p Y_pub)
           (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
       .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) :=
  rfl

theorem pinned_sufCmaGame_def (p : Params) (seed : Bytes) (Y_pub : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (Q q : Nat) (A : Bytes → Adv Q q) :
    sufCmaGame p seed Y_pub wctr Q q A =
      (.bind (unifValidDigests p q) fun Ds =>
       .bind unifSecret fun skSeed =>
       .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
         realInner p seed skSeed Y_pub Y_sec wctr A Ds) :=
  rfl

theorem pinned_sufCmaGameRandBind_def (p : Params) (seed : Bytes) (Y_pub : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (Q q : Nat) (A : Bytes → Adv Q q) :
    sufCmaGameRandBind p seed Y_pub wctr Q q A =
      (.bind unifDigestVec fun vBind =>
         sufCmaGame p seed (setBindDigest Y_pub vBind) wctr Q q A) :=
  rfl

theorem pinned_sufCmaGameRealMsgCtr_def (p : Params) (seed : Bytes) (Y_pub : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (maxCtr Q q : Nat) (A : Bytes → Adv Q q) :
    sufCmaGameRealMsgCtr p seed Y_pub wctr maxCtr Q q A =
      sufCmaGameRealMsgCtrWithRej p seed Y_pub wctr [] maxCtr Q q A :=
  rfl

theorem pinned_sufCmaGameUniformPub_def (p : Params) (seed : Bytes)
    (maxWotsCtr maxMsgCtr Q q : Nat) (A : Bytes → Adv Q q) :
    sufCmaGameUniformPub p seed maxWotsCtr maxMsgCtr Q q A =
      (.bind (samplePubWithWotsCtr p maxWotsCtr) fun
         | none => .pure false
         | some (Y_pub, wctr, rejWots) =>
           sufCmaGameRealMsgCtrWithRej p seed Y_pub wctr rejWots maxMsgCtr Q q A) :=
  rfl

/-! ## Pinned security, binding, correctness, and uniform-oracle theorems -/

theorem pinned_suf_cma_extraction : ∀ [HashModel] {p : Params}, p.valid = true → ∀ {seed skSeed : Bytes},
    seed.length = 16 → ∀ (wctr : Nat → Nat → Bytes → Bytes) (qs : List SignRecord),
    TranscriptValid p seed skSeed wctr qs → ∀ {ctx msg sig : Bytes},
    verify p (seed ++ pkRoot p seed skSeed) ctx msg sig = true →
    (∀ e ∈ qs, (ctx, msg, sig) ≠ (e.ctx, e.msg, (e.sig p seed skSeed wctr).bytes)) →
    let log := (verifyT p (seed ++ pkRoot p seed skSeed) ctx msg sig).log
    TargetCollision p seed skSeed wctr log ∨ WotsPreimage p seed skSeed wctr qs log ∨
      ForsPreimage p seed skSeed qs log ∨ ForsSubsetHit p seed skSeed qs ctx msg sig :=
  @suf_cma_extraction

theorem pinned_euf_cma_extraction : ∀ [HashModel] {p : Params}, p.valid = true → ∀ {seed skSeed : Bytes},
    seed.length = 16 → ∀ (wctr : Nat → Nat → Bytes → Bytes) (qs : List SignRecord),
    TranscriptValid p seed skSeed wctr qs → ∀ {ctx msg sig : Bytes},
    verify p (seed ++ pkRoot p seed skSeed) ctx msg sig = true →
    (∀ e ∈ qs, (ctx, msg) ≠ (e.ctx, e.msg)) →
    let log := (verifyT p (seed ++ pkRoot p seed skSeed) ctx msg sig).log
    TargetCollision p seed skSeed wctr log ∨ WotsPreimage p seed skSeed wctr qs log ∨
      ForsPreimage p seed skSeed qs log ∨ ForsSubsetHit p seed skSeed qs ctx msg sig :=
  @euf_cma_extraction

theorem pinned_fors_avg_binomial : ∀ (p : Params) (q : Nat),
    ofFrac (sumTranscripts (2 ^ p.h) (2 ^ p.a) p.k q (fun tr => hitCount (2 ^ p.h) (2 ^ p.a) p.k (trOpened tr)))
        ((2 ^ p.h * (2 ^ p.a) ^ p.k) ^ q * 2 ^ (p.k * p.a + p.h + p.z))
        (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (Nat.two_pow_pos p.h) (Nat.pow_pos (Nat.two_pow_pos p.a))))
          (Nat.two_pow_pos _)) =
      epsBin q p.h p.a p.k p.z :=
  fors_avg_binomial

theorem pinned_fors_binomial_le_touchard : ∀ (q h a k z : Nat), epsBin q h a k z ≤ epsTouchard q h a k z :=
  fors_binomial_le_touchard

theorem pinned_rom_suf_cma_security : ∀ {p : Params}, p.Valid → ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}, ValidPubTable p Y_pub wctr →
    ∀ (Q q : Nat) (A : Bytes → Adv Q q), prob (sufCmaGame p seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) + ofNat (Q + 1) * epsBin q p.h p.a p.k p.z :=
  @rom_suf_cma_security

theorem pinned_rom_suf_cma_security_touchard : ∀ {p : Params}, p.Valid → ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}, ValidPubTable p Y_pub wctr →
    ∀ (Q q : Nat) (A : Bytes → Adv Q q), prob (sufCmaGame p seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
        ofNat (Q + 1) * epsTouchard q p.h p.a p.k p.z :=
  @rom_suf_cma_security_touchard

theorem pinned_rom_suf_cma_security_rand_bind : ∀ {p : Params}, p.Valid → ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}, ValidPubTable p Y_pub wctr →
    ∀ (Q q : Nat) (A : Bytes → Adv Q q), prob (sufCmaGameRandBind p seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) + ofNat (Q + 1) * epsBin q p.h p.a p.k p.z :=
  @rom_suf_cma_security_rand_bind

theorem pinned_B34_37C_suf_cma : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}, ValidPubTable B34_37C Y_pub wctr →
    ∀ {Q q : Nat}, q ≤ 2 ^ 34 → ∀ (A : Bytes → Adv Q q),
    prob (sufCmaGame B34_37C seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 861) (2 ^ 128) (Nat.two_pow_pos 128) :=
  @B34_37C_suf_cma

theorem pinned_B34_37C_suf_cma_tight : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}, ValidPubTable B34_37C Y_pub wctr →
    ∀ {Q q : Nat}, q ≤ 2 ^ 34 → ∀ (A : Bytes → Adv Q q),
    prob (sufCmaGame B34_37C seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (13 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) :=
  @B34_37C_suf_cma_tight

theorem pinned_B32_37_suf_cma : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}, ValidPubTable B32_37 Y_pub wctr →
    ∀ {Q q : Nat}, q ≤ 2 ^ 32 → ∀ (A : Bytes → Adv Q q),
    prob (sufCmaGame B32_37 seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 853) (2 ^ 128) (Nat.two_pow_pos 128) :=
  @B32_37_suf_cma

theorem pinned_B32_37_suf_cma_tight : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}, ValidPubTable B32_37 Y_pub wctr →
    ∀ {Q q : Nat}, q ≤ 2 ^ 32 → ∀ (A : Bytes → Adv Q q),
    prob (sufCmaGame B32_37 seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (13 * Q + 3409) (2 ^ 130) (Nat.two_pow_pos 130) :=
  @B32_37_suf_cma_tight

theorem pinned_boundSeed_sep : ∀ [HashModel] {p1 p2 : Params}, p1.valid = true → p2.valid = true →
    p1 ≠ p2 → ∀ (seed : Bytes),
    boundSeed p1 seed ≠ boundSeed p2 seed ∨ Collision (bindInput p1 seed) (bindInput p2 seed) :=
  @boundSeed_sep

theorem pinned_cross_set_forgery : ∀ [HashModel] {p1 p2 : Params}, p1.valid = true → p2.valid = true →
    p1 ≠ p2 → ∀ {seed skSeed ctx msg sig : Bytes}, seed.length = 16 →
    verify p2 (seed ++ pkRoot p1 seed skSeed) ctx msg sig = true →
    Collision (bindInput p1 seed) (bindInput p2 seed) ∨
    (boundSeed p1 seed ≠ boundSeed p2 seed ∧
      ∃ payload,
        let u := tweakInput (boundSeed p2 seed) (honestRootAdrs p2) payload
        (verifyT p2 (seed ++ pkRoot p1 seed skSeed) ctx msg sig).log.getLast? = some u ∧
        u ∈ (verifyT p2 (seed ++ pkRoot p1 seed skSeed) ctx msg sig).log ∧
        trunc u = pkRoot p1 seed skSeed ∧
        Collision u (honestRootInput p1 seed skSeed) ∧
        u.take 16 ≠ (honestRootInput p1 seed skSeed).take 16 ∧
        u ≠ bindInput p1 seed ∧
        ∀ (a : Adrs) (pl : Bytes), u ≠ tweakInput (boundSeed p1 seed) a pl) :=
  @cross_set_forgery

theorem pinned_sufCmaGame_faithful_complete : ∀ {p : Params}, p.Valid → ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}, ValidPubTable p Y_pub wctr →
    ∀ (Q q : Nat) (A : Bytes → Adv Q q),
    prob (sufCmaGameFull p seed Y_pub wctr Q q A)
      (fun r => GameFaithfulAndComplete p seed Y_pub wctr r.1 r.2.1 r.2.2.1 r.2.2.2) = 1 :=
  @sufCmaGame_faithful_complete

theorem pinned_replayAdv_verifies_in_game : ∀ {p : Params}, p.Valid → ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}, ValidPubTable p Y_pub wctr →
    ∀ {ctx msg : Bytes}, ctx.length ≤ 255 →
    prob (sufCmaGameFull p seed Y_pub wctr 0 1 (fun _ => replayAdv ctx msg))
      (fun r => r.2.2.2.ok = true ∧ isFreshForgery r.2.2.1.entries r.2.2.1.ctx r.2.2.1.msg r.2.2.1.sig = false) = 1 :=
  @replayAdv_verifies_in_game

theorem pinned_replayAdv_loses : ∀ {p : Params}, p.Valid → ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}, ValidPubTable p Y_pub wctr →
    ∀ (ctx msg : Bytes),
    prob (sufCmaGame p seed Y_pub wctr 0 1 (fun _ => replayAdv ctx msg)) (· = true) = 0 :=
  @replayAdv_loses

theorem pinned_eager_eq_lazy_oracle : ∀ {α : Type} {U : List Bytes}, U.Nodup → ∀ (T : QueryTree α),
    T.InUniverse U → ∀ (f : α → NNQ),
    expect (sampleOracle U) (fun H => f (runTreeEager H T)) = expect (runTreeLazy T []) f :=
  @eager_eq_lazy_oracle

theorem pinned_rom_suf_cma_security_real_msg_ctr : ∀ {p : Params}, p.Valid → ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}, ValidPubTable p Y_pub wctr →
    ∀ {maxCtr : Nat}, maxCtr ≤ 2 ^ 32 → ∀ (Q q : Nat) (A : Bytes → Adv Q q),
    prob (sufCmaGameRealMsgCtr p seed Y_pub wctr maxCtr Q q A) (· = true) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z :=
  @rom_suf_cma_security_real_msg_ctr

theorem pinned_rom_suf_cma_security_uniform_pub : ∀ {p : Params}, p.Valid → ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {maxWotsCtr maxMsgCtr : Nat}, maxWotsCtr ≤ 2 ^ 32 → maxMsgCtr ≤ 2 ^ 32 →
    ∀ (Q q : Nat) (A : Bytes → Adv Q q),
    prob (sufCmaGameUniformPub p seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z :=
  @rom_suf_cma_security_uniform_pub

theorem pinned_B34_37C_suf_cma_uniform_pub : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {maxWotsCtr maxMsgCtr Q q : Nat}, maxWotsCtr ≤ 2 ^ 32 → maxMsgCtr ≤ 2 ^ 32 →
    q ≤ 2 ^ 34 → ∀ (A : Bytes → Adv Q q),
    prob (sufCmaGameUniformPub B34_37C seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (4 * Q + 861) (2 ^ 128) (Nat.two_pow_pos 128) :=
  @B34_37C_suf_cma_uniform_pub

theorem pinned_B34_37C_suf_cma_uniform_pub_tight : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {maxWotsCtr maxMsgCtr Q q : Nat}, maxWotsCtr ≤ 2 ^ 32 → maxMsgCtr ≤ 2 ^ 32 →
    q ≤ 2 ^ 34 → ∀ (A : Bytes → Adv Q q),
    prob (sufCmaGameUniformPub B34_37C seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (13 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) :=
  @B34_37C_suf_cma_uniform_pub_tight

theorem pinned_B32_37_suf_cma_uniform_pub : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {maxWotsCtr maxMsgCtr Q q : Nat}, maxWotsCtr ≤ 2 ^ 32 → maxMsgCtr ≤ 2 ^ 32 →
    q ≤ 2 ^ 32 → ∀ (A : Bytes → Adv Q q),
    prob (sufCmaGameUniformPub B32_37 seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (4 * Q + 853) (2 ^ 128) (Nat.two_pow_pos 128) :=
  @B32_37_suf_cma_uniform_pub

theorem pinned_B32_37_suf_cma_uniform_pub_tight : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {maxWotsCtr maxMsgCtr Q q : Nat}, maxWotsCtr ≤ 2 ^ 32 → maxMsgCtr ≤ 2 ^ 32 →
    q ≤ 2 ^ 32 → ∀ (A : Bytes → Adv Q q),
    prob (sufCmaGameUniformPub B32_37 seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (13 * Q + 3409) (2 ^ 130) (Nat.two_pow_pos 130) :=
  @B32_37_suf_cma_uniform_pub_tight

theorem pinned_sufCmaGameUniformPub_faithful_complete : ∀ {p : Params}, p.Valid →
    ∀ {seed : Bytes}, seed.length = 16 → ∀ {maxWotsCtr : Nat}, maxWotsCtr ≤ 2 ^ 32 →
    ∀ (maxMsgCtr Q q : Nat) (A : Bytes → Adv Q q),
    prob (sufCmaGameUniformPubFull p seed maxWotsCtr maxMsgCtr Q q A)
      (fun
        | none => True
        | some (Y_pub, wctr, skSeed, Y_sec, st, vr) =>
          UniformGameFaithfulAndComplete p seed Y_pub wctr skSeed Y_sec st vr) = 1 :=
  @sufCmaGameUniformPub_faithful_complete

theorem pinned_replayAdv_uniformPub_loses : ∀ {p : Params}, p.Valid →
    ∀ {seed : Bytes}, seed.length = 16 → ∀ {maxWotsCtr : Nat}, maxWotsCtr ≤ 2 ^ 32 →
    ∀ (maxMsgCtr : Nat) (ctx msg : Bytes),
    prob (sufCmaGameUniformPub p seed maxWotsCtr maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
      (· = true) = 0 :=
  @replayAdv_uniformPub_loses

theorem pinned_B34_37C_replayAdv_uniformPub_verifies_pos : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {maxWotsCtr maxMsgCtr : Nat}, 1 ≤ maxWotsCtr → maxWotsCtr ≤ 2 ^ 32 →
    1 ≤ maxMsgCtr → maxMsgCtr ≤ 2 ^ 32 → ∀ {ctx msg : Bytes}, ctx.length ≤ 255 →
    (0 : NNQ) < prob (sufCmaGameUniformPubFull B34_37C seed maxWotsCtr maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
      (fun
        | none => False
        | some (_, _, _, _, st, vr) =>
          vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) :=
  @B34_37C_replayAdv_uniformPub_verifies_pos

theorem pinned_B32_37_replayAdv_uniformPub_verifies_pos : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {maxWotsCtr maxMsgCtr : Nat}, 1 ≤ maxWotsCtr → maxWotsCtr ≤ 2 ^ 32 →
    1 ≤ maxMsgCtr → maxMsgCtr ≤ 2 ^ 32 → ∀ {ctx msg : Bytes}, ctx.length ≤ 255 →
    (0 : NNQ) < prob (sufCmaGameUniformPubFull B32_37 seed maxWotsCtr maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
      (fun
        | none => False
        | some (_, _, _, _, st, vr) =>
          vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) :=
  @B32_37_replayAdv_uniformPub_verifies_pos

theorem pinned_B34_37C_wots_search_fail_le :
    prob (samplePubWithWotsCtr B34_37C (2 ^ 32)) (·.isNone = true) ≤
      ofFrac 1 (2 ^ 16348) (Nat.two_pow_pos 16348) :=
  B34_37C_wots_search_fail_le

theorem pinned_B32_37_wots_search_fail_le :
    prob (samplePubWithWotsCtr B32_37 (2 ^ 32)) (·.isNone = true) ≤
      ofFrac 1 (2 ^ 16350) (Nat.two_pow_pos 16350) :=
  B32_37_wots_search_fail_le

theorem pinned_B34_37C_suf_cma_uniform_pub_or_fail_tight : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {Q q : Nat}, q ≤ 2 ^ 34 → ∀ (A : Bytes → Adv Q q),
    prob (sufCmaGameUniformPubFull B34_37C seed (2 ^ 32) (2 ^ 32) Q q A)
        (fun r => uniformGameWins r ∨ anySearchFailed r) ≤
      ofFrac (13 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) +
      ofFrac 1 (2 ^ 8157) (Nat.two_pow_pos 8157) :=
  @B34_37C_suf_cma_uniform_pub_or_fail_tight

theorem pinned_B32_37_suf_cma_uniform_pub_or_fail_tight : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {Q q : Nat}, q ≤ 2 ^ 32 → ∀ (A : Bytes → Adv Q q),
    prob (sufCmaGameUniformPubFull B32_37 seed (2 ^ 32) (2 ^ 32) Q q A)
        (fun r => uniformGameWins r ∨ anySearchFailed r) ≤
      ofFrac (13 * Q + 3409) (2 ^ 130) (Nat.two_pow_pos 130) +
      ofFrac 1 (2 ^ 8159) (Nat.two_pow_pos 8159) :=
  @B32_37_suf_cma_uniform_pub_or_fail_tight

theorem pinned_B34_37C_suf_cma_uniform_pub_add_any_fail : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {Q q : Nat}, q ≤ 2 ^ 34 → ∀ (A : Bytes → Adv Q q),
    prob (sufCmaGameUniformPubFull B34_37C seed (2 ^ 32) (2 ^ 32) Q q A) uniformGameWins +
      prob (sufCmaGameUniformPubFull B34_37C seed (2 ^ 32) (2 ^ 32) Q q A) anySearchFailed ≤
      ofFrac (17 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) +
      ofFrac 1 (2 ^ 8157) (Nat.two_pow_pos 8157) :=
  @B34_37C_suf_cma_uniform_pub_add_any_fail

theorem pinned_B32_37_suf_cma_uniform_pub_add_any_fail : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {Q q : Nat}, q ≤ 2 ^ 32 → ∀ (A : Bytes → Adv Q q),
    prob (sufCmaGameUniformPubFull B32_37 seed (2 ^ 32) (2 ^ 32) Q q A) uniformGameWins +
      prob (sufCmaGameUniformPubFull B32_37 seed (2 ^ 32) (2 ^ 32) Q q A) anySearchFailed ≤
      ofFrac (17 * Q + 3409) (2 ^ 130) (Nat.two_pow_pos 130) +
      ofFrac 1 (2 ^ 8159) (Nat.two_pow_pos 8159) :=
  @B32_37_suf_cma_uniform_pub_add_any_fail

theorem pinned_B34_37C_replayAdv_uniformPub_verifies_ge : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {ctx msg : Bytes}, ctx.length ≤ 255 →
    (1 : NNQ) ≤
      prob (sufCmaGameUniformPubFull B34_37C seed (2 ^ 32) (2 ^ 32) 0 1 (fun _ => replayAdv ctx msg))
        (fun
          | none => False
          | some (_, _, _, _, st, vr) =>
            vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) +
      ofFrac 1 (2 ^ 8191) (Nat.two_pow_pos 8191) :=
  @B34_37C_replayAdv_uniformPub_verifies_ge

theorem pinned_B32_37_replayAdv_uniformPub_verifies_ge : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {ctx msg : Bytes}, ctx.length ≤ 255 →
    (1 : NNQ) ≤
      prob (sufCmaGameUniformPubFull B32_37 seed (2 ^ 32) (2 ^ 32) 0 1 (fun _ => replayAdv ctx msg))
        (fun
          | none => False
          | some (_, _, _, _, st, vr) =>
            vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) +
      ofFrac 1 (2 ^ 8191) (Nat.two_pow_pos 8191) :=
  @B32_37_replayAdv_uniformPub_verifies_ge

end Security
end Fv
