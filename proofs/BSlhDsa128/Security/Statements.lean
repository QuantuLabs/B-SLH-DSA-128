import BSlhDsa128.Theorems.Binding
import BSlhDsa128.Security.Rom
import BSlhDsa128.Security.Concrete
import BSlhDsa128.Security.Correctness
import BSlhDsa128.Security.EagerLazy
import BSlhDsa128.Security.UniformOracle
import BSlhDsa128.Security.UniformCorrectness
import BSlhDsa128.Security.CounterBounds
import BSlhDsa128.Security.Hedged
import BSlhDsa128.Security.HmacRandomiser
import BSlhDsa128.Security.DistinctSign
import BSlhDsa128.Security.MultiUser

/-! # Pinned statements and definitions

Each `rfl` pin checks definitional equality with the displayed expression. Each other pin restates
a theorem type and proves it with the named theorem alone. Dependencies named on both sides can
change together without breaking a pin. Only the definitions and statements restated here are
checked here. The Rust game statements are checked separately in `scripts/Audit.lean.in`. -/

namespace BSlhDsa128
namespace Security

open NNQ Dist BSlhDsa128.Sets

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

theorem pinned_sufCmaGameUniformPubHedged_def (p : Params) (seed : Bytes)
    (maxWotsCtr maxMsgCtr Q q : Nat) (A : Bytes → Adv Q q) :
    sufCmaGameUniformPubHedged p seed maxWotsCtr maxMsgCtr Q q A =
      (.bind (samplePubWithWotsCtr p maxWotsCtr) fun
         | none => .pure false
         | some (Y_pub, wctr, rejWots) =>
           sufCmaGameRealHedgedWithRej p seed Y_pub wctr rejWots maxMsgCtr Q q A) :=
  rfl

theorem pinned_hmacInnerInput_def (key msg : Bytes) :
    hmacInnerInput key msg = hmacBlock 0x36 key ++ msg :=
  rfl

theorem pinned_hmacOuterInput_def (key inner : Bytes) :
    hmacOuterInput key inner = hmacBlock 0x5c key ++ inner :=
  rfl

theorem pinned_randomiserMsg_def (rand : Bytes) (outer : Nat) (ctx msg : Bytes) :
    randomiserMsg rand outer ctx msg =
      rand ++ be outer 4 ++ [0, UInt8.ofNat ctx.length] ++ ctx ++ msg :=
  rfl

theorem pinned_sufCmaGameUniformPubHmacDet_def (p : Params) (seed : Bytes)
    (maxWotsCtr maxMsgCtr Q q : Nat) (A : Bytes → Adv Q q) :
    sufCmaGameUniformPubHmacDet p seed maxWotsCtr maxMsgCtr Q q A =
      (.bind (samplePubWithWotsCtr p maxWotsCtr) fun
         | none => .pure false
         | some (Y_pub, wctr, rejWots) =>
           sufCmaGameRealHmacFixedWithRej p seed seed Y_pub wctr rejWots maxMsgCtr Q q A) :=
  rfl

theorem pinned_sufCmaGameUniformPubHmacHedged_def (p : Params) (seed : Bytes)
    (maxWotsCtr maxMsgCtr Q q : Nat) (A : Bytes → Adv Q q) :
    sufCmaGameUniformPubHmacHedged p seed maxWotsCtr maxMsgCtr Q q A =
      (.bind (samplePubWithWotsCtr p maxWotsCtr) fun
         | none => .pure false
         | some (Y_pub, wctr, rejWots) =>
           sufCmaGameRealHmacHedgedWithRej p seed Y_pub wctr rejWots maxMsgCtr Q q A) :=
  rfl

theorem pinned_NoKeyCollision_def {U : Nat} (keys : Fin U → UserKey) :
    NoKeyCollision keys =
      ((∀ i j : Fin U, i ≠ j → (keys i).seed ≠ (keys j).seed) ∧
       (∀ i j : Fin U, i ≠ j → boundSeedY (keys i).Y_pub ≠ boundSeedY (keys j).Y_pub)) :=
  rfl

theorem pinned_noKeyCollisionBool_def {U : Nat} (keys : Fin U → UserKey) :
    noKeyCollisionBool keys =
      ((List.finRange U).all fun i =>
        (List.finRange U).all fun j =>
          (i == j) || ((keys i).seed != (keys j).seed && boundSeedY (keys i).Y_pub != boundSeedY (keys j).Y_pub)) :=
  rfl

theorem pinned_detMulti_def (p : Params) {U : Nat} (keys : Fin U → UserKey)
    (signeds : Fin U → List (Bytes × Vector UInt8 32)) (x : Bytes) :
    detMulti p keys signeds x =
      ((List.finRange U).findSome? fun i =>
        detReal p (keys i).seed (keys i).skSeed (keys i).Y_pub (keys i).Y_sec (keys i).wctr (signeds i) x) :=
  rfl

theorem pinned_sufCmaGameMultiUser_def (p : Params) (U maxWotsCtr maxMsgCtr Q : Nat)
    (qs : Fin U → Nat) (M : (Fin U → Bytes) → MultiAdv U Q qs) :
    sufCmaGameMultiUser p U maxWotsCtr maxMsgCtr Q qs M =
      (.bind (sampleUserKeys p maxWotsCtr U) fun
        | none => .pure false
        | some keys =>
          .bind (runAdvMulti p keys maxMsgCtr (M (fun i => (keys i).pk p))
              (fun _ => []) (fun _ => []) (fun i => (keys i).rejWots) []) fun st =>
          let u := st.targetUser
          .bind (finishVerify p (keys u).seed (pkRootY p (keys u).Y_pub)
              (detMulti p keys st.signeds) st.ctx st.msg st.sig st.tbl) fun vr =>
          .pure (vr.ok && isFreshForgery (st.entries u) st.ctx st.msg st.sig)) :=
  rfl

theorem pinned_sufCmaGameMultiUserOrCollision_def (p : Params) (U maxWotsCtr maxMsgCtr Q : Nat)
    (qs : Fin U → Nat) (M : (Fin U → Bytes) → MultiAdv U Q qs) :
    sufCmaGameMultiUserOrCollision p U maxWotsCtr maxMsgCtr Q qs M =
      (.bind (sampleUserKeys p maxWotsCtr U) fun
        | none => .pure false
        | some keys =>
          if noKeyCollisionBool keys then
            .bind (runAdvMulti p keys maxMsgCtr (M (fun i => (keys i).pk p))
                (fun _ => []) (fun _ => []) (fun i => (keys i).rejWots) []) fun st =>
            let u := st.targetUser
            .bind (finishVerify p (keys u).seed (pkRootY p (keys u).Y_pub)
                (detMulti p keys st.signeds) st.ctx st.msg st.sig st.tbl) fun vr =>
            .pure (vr.ok && isFreshForgery (st.entries u) st.ctx st.msg st.sig)
          else
            .pure true) :=
  rfl

theorem pinned_Adv_DistinctSign_output_def {Q q : Nat} (seen : List (Bytes × Bytes))
    (ctx msg sig : Bytes) :
    Adv.DistinctSign seen (.output ctx msg sig : Adv Q q) = True :=
  rfl

theorem pinned_Adv_DistinctSign_hashQuery_def {Q q : Nat} (seen : List (Bytes × Bytes))
    (u : Bytes) (k : Vector UInt8 32 → Adv Q q) :
    Adv.DistinctSign seen (.hashQuery u k) = (∀ v, (k v).DistinctSign seen) :=
  rfl

theorem pinned_Adv_DistinctSign_signQuery_def {Q q : Nat} (seen : List (Bytes × Bytes))
    (ctx msg : Bytes) (k : Option SigParts → Adv Q q) :
    Adv.DistinctSign seen (.signQuery ctx msg k) =
      ((ctx, msg) ∉ seen ∧ ∀ res, (k res).DistinctSign ((ctx, msg) :: seen)) :=
  rfl

theorem pinned_distinctSignAdv_def (ctx : Bytes) (q : Nat) :
    distinctSignAdv ctx q = distinctSignAdvFrom ctx ([], [], []) 0 q :=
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

theorem pinned_B_SLH_DSA_128_suf_cma : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}, ValidPubTable B_SLH_DSA_128 Y_pub wctr →
    ∀ {Q q : Nat}, q ≤ 2 ^ 34 → ∀ (A : Bytes → Adv Q q),
    prob (sufCmaGame B_SLH_DSA_128 seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 861) (2 ^ 128) (Nat.two_pow_pos 128) :=
  @B_SLH_DSA_128_suf_cma

theorem pinned_B_SLH_DSA_128_suf_cma_tight : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}, ValidPubTable B_SLH_DSA_128 Y_pub wctr →
    ∀ {Q q : Nat}, q ≤ 2 ^ 34 → ∀ (A : Bytes → Adv Q q),
    prob (sufCmaGame B_SLH_DSA_128 seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (13 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) :=
  @B_SLH_DSA_128_suf_cma_tight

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

theorem pinned_B_SLH_DSA_128_suf_cma_uniform_pub : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {maxWotsCtr maxMsgCtr Q q : Nat}, maxWotsCtr ≤ 2 ^ 32 → maxMsgCtr ≤ 2 ^ 32 →
    q ≤ 2 ^ 34 → ∀ (A : Bytes → Adv Q q),
    prob (sufCmaGameUniformPub B_SLH_DSA_128 seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (4 * Q + 861) (2 ^ 128) (Nat.two_pow_pos 128) :=
  @B_SLH_DSA_128_suf_cma_uniform_pub

theorem pinned_B_SLH_DSA_128_suf_cma_uniform_pub_tight : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {maxWotsCtr maxMsgCtr Q q : Nat}, maxWotsCtr ≤ 2 ^ 32 → maxMsgCtr ≤ 2 ^ 32 →
    q ≤ 2 ^ 34 → ∀ (A : Bytes → Adv Q q),
    prob (sufCmaGameUniformPub B_SLH_DSA_128 seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (13 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) :=
  @B_SLH_DSA_128_suf_cma_uniform_pub_tight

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

theorem pinned_B_SLH_DSA_128_replayAdv_uniformPub_verifies_pos : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {maxWotsCtr maxMsgCtr : Nat}, 1 ≤ maxWotsCtr → maxWotsCtr ≤ 2 ^ 32 →
    1 ≤ maxMsgCtr → maxMsgCtr ≤ 2 ^ 32 → ∀ {ctx msg : Bytes}, ctx.length ≤ 255 →
    (0 : NNQ) < prob (sufCmaGameUniformPubFull B_SLH_DSA_128 seed maxWotsCtr maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
      (fun
        | none => False
        | some (_, _, _, _, st, vr) =>
          vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) :=
  @B_SLH_DSA_128_replayAdv_uniformPub_verifies_pos

theorem pinned_B_SLH_DSA_128_wots_search_fail_le :
    prob (samplePubWithWotsCtr B_SLH_DSA_128 (2 ^ 32)) (·.isNone = true) ≤
      ofFrac 1 (2 ^ 16348) (Nat.two_pow_pos 16348) :=
  B_SLH_DSA_128_wots_search_fail_le

theorem pinned_B_SLH_DSA_128_suf_cma_uniform_pub_or_fail_tight : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {Q q : Nat}, q ≤ 2 ^ 34 → ∀ (A : Bytes → Adv Q q),
    prob (sufCmaGameUniformPubFull B_SLH_DSA_128 seed (2 ^ 32) (2 ^ 32) Q q A)
        (fun r => uniformGameWins r ∨ anySearchFailed r) ≤
      ofFrac (13 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) +
      ofFrac 1 (2 ^ 8157) (Nat.two_pow_pos 8157) :=
  @B_SLH_DSA_128_suf_cma_uniform_pub_or_fail_tight

theorem pinned_B_SLH_DSA_128_suf_cma_uniform_pub_add_any_fail : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {Q q : Nat}, q ≤ 2 ^ 34 → ∀ (A : Bytes → Adv Q q),
    prob (sufCmaGameUniformPubFull B_SLH_DSA_128 seed (2 ^ 32) (2 ^ 32) Q q A) uniformGameWins +
      prob (sufCmaGameUniformPubFull B_SLH_DSA_128 seed (2 ^ 32) (2 ^ 32) Q q A) anySearchFailed ≤
      ofFrac (17 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) +
      ofFrac 1 (2 ^ 8157) (Nat.two_pow_pos 8157) :=
  @B_SLH_DSA_128_suf_cma_uniform_pub_add_any_fail

theorem pinned_B_SLH_DSA_128_replayAdv_uniformPub_verifies_ge : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {ctx msg : Bytes}, ctx.length ≤ 255 →
    (1 : NNQ) ≤
      prob (sufCmaGameUniformPubFull B_SLH_DSA_128 seed (2 ^ 32) (2 ^ 32) 0 1 (fun _ => replayAdv ctx msg))
        (fun
          | none => False
          | some (_, _, _, _, st, vr) =>
            vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) +
      ofFrac 1 (2 ^ 8191) (Nat.two_pow_pos 8191) :=
  @B_SLH_DSA_128_replayAdv_uniformPub_verifies_ge

theorem pinned_rom_suf_cma_security_uniform_pub_hedged : ∀ {p : Params}, p.Valid →
    ∀ {seed : Bytes}, seed.length = 16 → ∀ {maxWotsCtr maxMsgCtr : Nat},
    maxWotsCtr ≤ 2 ^ 32 → maxMsgCtr ≤ 2 ^ 32 → ∀ (Q q : Nat) (A : Bytes → Adv Q q),
    prob (sufCmaGameUniformPubHedged p seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (2 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (2 * q * Q + q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z :=
  @rom_suf_cma_security_uniform_pub_hedged

theorem pinned_B_SLH_DSA_128_suf_cma_uniform_pub_hedged_tight : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {maxWotsCtr maxMsgCtr Q q : Nat}, maxWotsCtr ≤ 2 ^ 32 → maxMsgCtr ≤ 2 ^ 32 →
    q ≤ 2 ^ 34 → ∀ (A : Bytes → Adv Q q),
    prob (sufCmaGameUniformPubHedged B_SLH_DSA_128 seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (9 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) +
      ofFrac (q * Q) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) :=
  @B_SLH_DSA_128_suf_cma_uniform_pub_hedged_tight

theorem pinned_B_SLH_DSA_128_hedged_sign_twice_distinct_ge : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {ctx msg : Bytes}, ctx.length ≤ 255 →
    (1 : NNQ) ≤
      prob (sufCmaGameUniformPubHedgedFull B_SLH_DSA_128 seed (2 ^ 32) (2 ^ 32) 0 2
          (fun _ => signTwiceAdv ctx msg))
        (fun
          | none => False
          | some (_, _, _, _, st, _) =>
            ∃ e2 e1, st.entries = [e2, e1] ∧
              e1.record.ctx = ctx ∧ e1.record.msg = msg ∧
              e2.record.ctx = ctx ∧ e2.record.msg = msg ∧
              e1.record.r ≠ e2.record.r ∧ e1.parts.bytes ≠ e2.parts.bytes) +
      ofFrac 1 (2 ^ 127) (Nat.two_pow_pos 127) :=
  @B_SLH_DSA_128_hedged_sign_twice_distinct_ge

theorem pinned_specRandomiser_vector_check :
    @specRandomiser ⟨Sha256.hash⟩ (List.replicate 16 0x02) (List.replicate 16 0x03) 0
      [0x66, 0x76, 0x2d, 0x74, 0x65, 0x73, 0x74]
      ((List.range 32).map UInt8.ofNat) =
      [0x5c, 0x41, 0xcd, 0xff, 0xe7, 0x86, 0xaf, 0xa3, 0x4d, 0x73, 0xaa, 0x9f, 0x0d, 0x57, 0x9b, 0xec] :=
  specRandomiser_vector_check

theorem pinned_rom_suf_cma_security_uniform_pub_hmac_det : ∀ {p : Params}, p.Valid →
    ∀ {seed : Bytes}, seed.length = 16 → ∀ {maxWotsCtr maxMsgCtr : Nat},
    maxWotsCtr ≤ 2 ^ 32 → maxMsgCtr ≤ 2 ^ 32 → ∀ (Q q : Nat) (A : Bytes → Adv Q q),
    prob (sufCmaGameUniformPubHmacDet p seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (4 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z :=
  @rom_suf_cma_security_uniform_pub_hmac_det

theorem pinned_B_SLH_DSA_128_suf_cma_uniform_pub_hmac_det_tight : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {maxWotsCtr maxMsgCtr Q q : Nat}, maxWotsCtr ≤ 2 ^ 32 → maxMsgCtr ≤ 2 ^ 32 →
    q ≤ 2 ^ 34 → ∀ (A : Bytes → Adv Q q),
    prob (sufCmaGameUniformPubHmacDet B_SLH_DSA_128 seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (17 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) +
      ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) :=
  @B_SLH_DSA_128_suf_cma_uniform_pub_hmac_det_tight

theorem pinned_rom_suf_cma_security_uniform_pub_hmac_hedged : ∀ {p : Params}, p.Valid →
    ∀ {seed : Bytes}, seed.length = 16 → ∀ {maxWotsCtr maxMsgCtr : Nat},
    maxWotsCtr ≤ 2 ^ 32 → maxMsgCtr ≤ 2 ^ 32 → ∀ (Q q : Nat) (A : Bytes → Adv Q q),
    prob (sufCmaGameUniformPubHmacHedged p seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * Q + q * (q - 1)) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z :=
  @rom_suf_cma_security_uniform_pub_hmac_hedged

theorem pinned_B_SLH_DSA_128_suf_cma_uniform_pub_hmac_hedged_tight : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {maxWotsCtr maxMsgCtr Q q : Nat}, maxWotsCtr ≤ 2 ^ 32 → maxMsgCtr ≤ 2 ^ 32 →
    q ≤ 2 ^ 34 → ∀ (A : Bytes → Adv Q q),
    prob (sufCmaGameUniformPubHmacHedged B_SLH_DSA_128 seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (13 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) +
      ofFrac (q * Q) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) :=
  @B_SLH_DSA_128_suf_cma_uniform_pub_hmac_hedged_tight

theorem pinned_B_SLH_DSA_128_hmacDet_replay_verifies_ge : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {ctx msg : Bytes}, ctx.length ≤ 255 →
    (1 : NNQ) ≤
      prob (sufCmaGameUniformPubHmacDetFull B_SLH_DSA_128 seed (2 ^ 32) (2 ^ 32) 0 1 (fun _ => replayAdv ctx msg))
        (fun
          | none => False
          | some (_, _, _, _, _, st, vr) =>
            vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) +
      ofFrac 1 (2 ^ 8191) (Nat.two_pow_pos 8191) :=
  @B_SLH_DSA_128_hmacDet_replay_verifies_ge

theorem pinned_B_SLH_DSA_128_hmacHedged_replay_verifies_ge : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {ctx msg : Bytes}, ctx.length ≤ 255 →
    (1 : NNQ) ≤
      prob (sufCmaGameUniformPubHmacHedgedFull B_SLH_DSA_128 seed (2 ^ 32) (2 ^ 32) 0 1 (fun _ => replayAdv ctx msg))
        (fun
          | none => False
          | some (_, _, _, _, _, st, vr) =>
            vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) +
      ofFrac 1 (2 ^ 8191) (Nat.two_pow_pos 8191) :=
  @B_SLH_DSA_128_hmacHedged_replay_verifies_ge

theorem pinned_prob_keyCollision_le : ∀ (p : Params) (maxWotsCtr U : Nat),
    prob (sampleUserKeys p maxWotsCtr U) (fun | none => False | some keys => ¬ NoKeyCollision keys) ≤
      ofFrac (U * (U - 1)) (2 ^ 128) (Nat.two_pow_pos 128) :=
  prob_keyCollision_le

theorem pinned_rom_suf_cma_security_multi_user_or_collision : ∀ {p : Params}, p.Valid →
    ∀ (U : Nat) {maxWotsCtr maxMsgCtr : Nat}, maxWotsCtr ≤ 2 ^ 32 → maxMsgCtr ≤ 2 ^ 32 →
    ∀ (Q q : Nat) (qs : Fin U → Nat), (∀ u : Fin U, qs u ≤ q) →
    ∀ (M : (Fin U → Bytes) → MultiAdv U Q qs),
    prob (sufCmaGameMultiUserOrCollision p U maxWotsCtr maxMsgCtr Q qs M) (· = true) ≤
      ofNat U * (ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
        ofNat (Q + 1) * epsBin q p.h p.a p.k p.z) +
      ofFrac (U * (U - 1)) (2 ^ 128) (Nat.two_pow_pos 128) :=
  @rom_suf_cma_security_multi_user_or_collision

theorem pinned_rom_suf_cma_security_multi_user : ∀ {p : Params}, p.Valid →
    ∀ (U : Nat) {maxWotsCtr maxMsgCtr : Nat}, maxWotsCtr ≤ 2 ^ 32 → maxMsgCtr ≤ 2 ^ 32 →
    ∀ (Q q : Nat) (qs : Fin U → Nat), (∀ u : Fin U, qs u ≤ q) →
    ∀ (M : (Fin U → Bytes) → MultiAdv U Q qs),
    prob (sufCmaGameMultiUser p U maxWotsCtr maxMsgCtr Q qs M) (· = true) ≤
      ofNat U * (ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
        ofNat (Q + 1) * epsBin q p.h p.a p.k p.z) +
      ofFrac (U * (U - 1)) (2 ^ 128) (Nat.two_pow_pos 128) :=
  @rom_suf_cma_security_multi_user

theorem pinned_B_SLH_DSA_128_suf_cma_multi_user_or_collision_tight : ∀ (U : Nat)
    {maxWotsCtr maxMsgCtr : Nat}, maxWotsCtr ≤ 2 ^ 32 → maxMsgCtr ≤ 2 ^ 32 →
    ∀ (Q : Nat) (qs : Fin U → Nat), (∀ u : Fin U, qs u ≤ 2 ^ 34) →
    ∀ (M : (Fin U → Bytes) → MultiAdv U Q qs),
    prob (sufCmaGameMultiUserOrCollision B_SLH_DSA_128 U maxWotsCtr maxMsgCtr Q qs M) (· = true) ≤
      ofNat U * ofFrac (13 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) +
      ofFrac (U * (U - 1)) (2 ^ 128) (Nat.two_pow_pos 128) :=
  @B_SLH_DSA_128_suf_cma_multi_user_or_collision_tight

theorem pinned_B_SLH_DSA_128_suf_cma_multi_user_tight : ∀ (U : Nat)
    {maxWotsCtr maxMsgCtr : Nat}, maxWotsCtr ≤ 2 ^ 32 → maxMsgCtr ≤ 2 ^ 32 →
    ∀ (Q : Nat) (qs : Fin U → Nat), (∀ u : Fin U, qs u ≤ 2 ^ 34) →
    ∀ (M : (Fin U → Bytes) → MultiAdv U Q qs),
    prob (sufCmaGameMultiUser B_SLH_DSA_128 U maxWotsCtr maxMsgCtr Q qs M) (· = true) ≤
      ofNat U * ofFrac (13 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) +
      ofFrac (U * (U - 1)) (2 ^ 128) (Nat.two_pow_pos 128) :=
  @B_SLH_DSA_128_suf_cma_multi_user_tight

theorem pinned_B_SLH_DSA_128_multi_user_keygen_fail_le : ∀ (U : Nat),
    prob (sampleUserKeys B_SLH_DSA_128 (2 ^ 32) U) (·.isNone = true) ≤
      ofNat U * ofFrac 1 (2 ^ 16348) (Nat.two_pow_pos 16348) :=
  B_SLH_DSA_128_multi_user_keygen_fail_le

theorem pinned_sufCmaGameMultiUser_one_eq : ∀ (p : Params) (maxWotsCtr maxMsgCtr Q q : Nat)
    (A : Bytes → Adv Q q),
    prob (sufCmaGameMultiUser p 1 maxWotsCtr maxMsgCtr Q (fun _ => q)
        (fun pks => liftSingleAdv (A (pks 0)))) (· = true) =
      expect unifSecret fun seed =>
        prob (sufCmaGameUniformPub p seed maxWotsCtr maxMsgCtr Q q A) (· = true) :=
  sufCmaGameMultiUser_one_eq

theorem pinned_multiUser_replay_loses : ∀ {p : Params}, p.Valid → ∀ {U : Nat} (u : Fin U)
    (maxWotsCtr maxMsgCtr : Nat) (ctx msg : Bytes),
    prob (sufCmaGameMultiUser p U maxWotsCtr maxMsgCtr 0 (fun j => if j = u then 1 else 0)
        (fun _ => multiReplayAdv u ctx msg)) (· = true) = 0 :=
  @multiUser_replay_loses

theorem pinned_B_SLH_DSA_128_multiUser_one_replay_verifies_ge : ∀ (ctx msg : Bytes),
    ctx.length ≤ 255 →
    (1 : NNQ) ≤
      prob (.bind (sampleUserKeys B_SLH_DSA_128 (2 ^ 32) 1) fun
            | none => .pure false
            | some keys =>
              .bind (runAdvMulti B_SLH_DSA_128 keys (2 ^ 32) (multiReplayAdv (0 : Fin 1) ctx msg)
                  (fun _ => []) (fun _ => []) (fun i => (keys i).rejWots) []) fun st =>
              let u := st.targetUser
              .bind (finishVerify B_SLH_DSA_128 (keys u).seed (pkRootY B_SLH_DSA_128 (keys u).Y_pub)
                  (detMulti B_SLH_DSA_128 keys st.signeds) st.ctx st.msg st.sig st.tbl) fun vr =>
              .pure (vr.ok && !isFreshForgery (st.entries u) st.ctx st.msg st.sig)) (· = true) +
      ofFrac 1 (2 ^ 8191) (Nat.two_pow_pos 8191) :=
  B_SLH_DSA_128_multiUser_one_replay_verifies_ge

theorem pinned_replayAdv_distinctSign : ∀ (ctx msg : Bytes),
    (replayAdv ctx msg).DistinctSign [] :=
  replayAdv_distinctSign

theorem pinned_not_signTwiceAdv_distinctSign : ∀ (ctx msg : Bytes),
    ¬ (signTwiceAdv ctx msg).DistinctSign [] :=
  not_signTwiceAdv_distinctSign

theorem pinned_signListAdv_distinctSign : ∀ (out : Bytes × Bytes × Bytes)
    {reqs seen : List (Bytes × Bytes)},
    reqs.Nodup → (∀ x ∈ reqs, x ∉ seen) →
    (signListAdv out reqs).DistinctSign seen :=
  @signListAdv_distinctSign

theorem pinned_distinctSignAdv_distinctSign : ∀ (ctx : Bytes) (q : Nat),
    (distinctSignAdv ctx q).DistinctSign [] :=
  distinctSignAdv_distinctSign

theorem pinned_sufCmaGameUniformPubHedged_eq_uniformPub_of_distinctSign :
    ∀ (p : Params) (seed : Bytes) (maxWotsCtr maxMsgCtr Q q : Nat) (A : Bytes → Adv Q q),
    (∀ pk, (A pk).DistinctSign []) →
    prob (sufCmaGameUniformPubHedged p seed maxWotsCtr maxMsgCtr Q q A) (· = true) =
      prob (sufCmaGameUniformPub p seed maxWotsCtr maxMsgCtr Q q A) (· = true) :=
  sufCmaGameUniformPubHedged_eq_uniformPub_of_distinctSign

theorem pinned_rom_suf_cma_security_uniform_pub_hedged_distinctSign :
    ∀ {p : Params}, p.Valid → ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {maxWotsCtr maxMsgCtr : Nat}, maxWotsCtr ≤ 2 ^ 32 → maxMsgCtr ≤ 2 ^ 32 →
    ∀ (Q q : Nat) (A : Bytes → Adv Q q), (∀ pk, (A pk).DistinctSign []) →
    prob (sufCmaGameUniformPubHedged p seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z :=
  @rom_suf_cma_security_uniform_pub_hedged_distinctSign

theorem pinned_B_SLH_DSA_128_suf_cma_uniform_pub_hedged_distinctSign_tight :
    ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {maxWotsCtr maxMsgCtr Q q : Nat}, maxWotsCtr ≤ 2 ^ 32 → maxMsgCtr ≤ 2 ^ 32 →
    q ≤ 2 ^ 34 → ∀ (A : Bytes → Adv Q q), (∀ pk, (A pk).DistinctSign []) →
    prob (sufCmaGameUniformPubHedged B_SLH_DSA_128 seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (13 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) :=
  @B_SLH_DSA_128_suf_cma_uniform_pub_hedged_distinctSign_tight

theorem pinned_replayAdv_hedged_loses : ∀ {p : Params}, p.Valid →
    ∀ {seed : Bytes}, seed.length = 16 → ∀ {maxWotsCtr : Nat}, maxWotsCtr ≤ 2 ^ 32 →
    ∀ (maxMsgCtr : Nat) (ctx msg : Bytes),
    prob (sufCmaGameUniformPubHedged p seed maxWotsCtr maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
      (· = true) = 0 :=
  @replayAdv_hedged_loses

theorem pinned_B_SLH_DSA_128_hedged_replay_verifies_ge : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {ctx msg : Bytes}, ctx.length ≤ 255 →
    (1 : NNQ) ≤
      prob (sufCmaGameUniformPubHedgedFull B_SLH_DSA_128 seed (2 ^ 32) (2 ^ 32) 0 1
          (fun _ => replayAdv ctx msg))
        (fun
          | none => False
          | some (_, _, _, _, st, vr) =>
            vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) +
      ofFrac 1 (2 ^ 8191) (Nat.two_pow_pos 8191) :=
  @B_SLH_DSA_128_hedged_replay_verifies_ge

theorem pinned_sufCmaGameUniformPubHmacHedged_le_uniformPub_of_distinctSign :
    ∀ {p : Params}, p.Valid → ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {maxWotsCtr : Nat}, maxWotsCtr ≤ 2 ^ 32 →
    ∀ (maxMsgCtr Q q : Nat) (A : Bytes → Adv Q q), (∀ pk, (A pk).DistinctSign []) →
    prob (sufCmaGameUniformPubHmacHedged p seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      prob (sufCmaGameUniformPub p seed maxWotsCtr maxMsgCtr Q q A) (· = true) +
      ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) :=
  @sufCmaGameUniformPubHmacHedged_le_uniformPub_of_distinctSign

theorem pinned_rom_suf_cma_security_uniform_pub_hmac_hedged_distinctSign :
    ∀ {p : Params}, p.Valid → ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {maxWotsCtr maxMsgCtr : Nat}, maxWotsCtr ≤ 2 ^ 32 → maxMsgCtr ≤ 2 ^ 32 →
    ∀ (Q q : Nat) (A : Bytes → Adv Q q), (∀ pk, (A pk).DistinctSign []) →
    prob (sufCmaGameUniformPubHmacHedged p seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (4 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z :=
  @rom_suf_cma_security_uniform_pub_hmac_hedged_distinctSign

theorem pinned_B_SLH_DSA_128_suf_cma_uniform_pub_hmac_hedged_distinctSign_tight :
    ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {maxWotsCtr maxMsgCtr Q q : Nat}, maxWotsCtr ≤ 2 ^ 32 → maxMsgCtr ≤ 2 ^ 32 →
    q ≤ 2 ^ 34 → ∀ (A : Bytes → Adv Q q), (∀ pk, (A pk).DistinctSign []) →
    prob (sufCmaGameUniformPubHmacHedged B_SLH_DSA_128 seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (17 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) +
      ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) :=
  @B_SLH_DSA_128_suf_cma_uniform_pub_hmac_hedged_distinctSign_tight

theorem pinned_replayAdv_hmacHedged_loses : ∀ {p : Params}, p.Valid →
    ∀ {seed : Bytes}, seed.length = 16 → ∀ {maxWotsCtr : Nat}, maxWotsCtr ≤ 2 ^ 32 →
    ∀ (maxMsgCtr : Nat) (ctx msg : Bytes),
    prob (sufCmaGameUniformPubHmacHedged p seed maxWotsCtr maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
      (· = true) = 0 :=
  @replayAdv_hmacHedged_loses

end Security
end BSlhDsa128
