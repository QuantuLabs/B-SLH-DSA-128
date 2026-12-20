import BSlhDsa128.Security.HmacRandomiser

/-! # Hedged signing security when each `(ctx, msg)` is signed at most once

Defines the adaptive adversary class `Adv.DistinctSign` in which no `(ctx, msg)` pair is queried of
the signing oracle twice along any path of the query tree, proves that the ideal no-cache hedged
game equals the base cached game on this class, and proves that the SPEC HMAC-SHA-256 hedged game
achieves the deterministic-mode bound (without the `q·Q / 2^128` or randomness-repetition terms)
on this class. -/

namespace BSlhDsa128
namespace Security

open NNQ Dist BSlhDsa128.Sets

/-! ## Section 1: The `Adv.DistinctSign` adversary class and non-vacuity -/

/-- Predicate stating that along every execution path of `A`, no `(ctx, msg)` pair is queried
of the signing oracle twice, nor repeats any pair already in `seen`. -/
def Adv.DistinctSign : ∀ {Q q : Nat}, List (Bytes × Bytes) → Adv Q q → Prop
  | _, _, _, .output _ _ _ => True
  | _, _, seen, .hashQuery _ k => ∀ v, (k v).DistinctSign seen
  | _, _, seen, .signQuery ctx msg k =>
    (ctx, msg) ∉ seen ∧ ∀ res, (k res).DistinctSign ((ctx, msg) :: seen)

/-- Monotonicity of `Adv.DistinctSign` under shrinking `seen`. -/
theorem Adv.DistinctSign.mono : ∀ {Q q : Nat} {A : Adv Q q} {seen1 seen2 : List (Bytes × Bytes)},
    (∀ x ∈ seen1, x ∈ seen2) → A.DistinctSign seen2 → A.DistinctSign seen1
  | _, _, .output _ _ _, _, _, _, _ => trivial
  | _, _, .hashQuery _ _, _, _, hsub, h => fun v => Adv.DistinctSign.mono hsub (h v)
  | _, _, .signQuery ctx msg _, _, _, hsub, h =>
    ⟨fun hm => h.1 (hsub (ctx, msg) hm), fun res =>
      Adv.DistinctSign.mono (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hr
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hsub x hr)) (h.2 res)⟩

/-- The one-query replay adversary used by the existing non-vacuity theorems satisfies
`Adv.DistinctSign []`. -/
theorem replayAdv_distinctSign (ctx msg : Bytes) :
    (replayAdv ctx msg).DistinctSign [] := by
  refine ⟨by simp, fun res => ?_⟩
  cases res <;> trivial

/-- The two-query same-message adversary `signTwiceAdv` does not satisfy `Adv.DistinctSign []`. -/
theorem not_signTwiceAdv_distinctSign (ctx msg : Bytes) :
    ¬ (signTwiceAdv ctx msg).DistinctSign [] := by
  rintro ⟨_, hcont⟩
  exact (hcont none).1 (List.mem_cons_self ..)

/-- Adversary that asks the signing oracle for each `(ctx, msg)` in `reqs` in order and outputs
the last returned signature (or `out` if none was returned). -/
def signListAdv (out : Bytes × Bytes × Bytes) : (reqs : List (Bytes × Bytes)) → Adv 0 reqs.length
  | [] => .output out.1 out.2.1 out.2.2
  | (ctx, msg) :: rest =>
    .signQuery ctx msg fun
      | some parts => signListAdv (ctx, msg, parts.bytes) rest
      | none => signListAdv out rest

/-- Any list of pairwise distinct `(ctx, msg)` requests disjoint from `seen` gives an adversary
satisfying `Adv.DistinctSign seen`. -/
theorem signListAdv_distinctSign : ∀ (out : Bytes × Bytes × Bytes)
    {reqs seen : List (Bytes × Bytes)},
    reqs.Nodup → (∀ x ∈ reqs, x ∉ seen) →
    (signListAdv out reqs).DistinctSign seen
  | _, [], _, _, _ => trivial
  | out, (ctx, msg) :: rest, seen, hnd, hdisj => by
    rw [List.nodup_cons] at hnd
    refine ⟨hdisj (ctx, msg) (List.mem_cons_self ..), fun res => ?_⟩
    have hdisj' : ∀ x ∈ rest, x ∉ (ctx, msg) :: seen := fun x hx hmem => by
      rcases List.mem_cons.mp hmem with rfl | hseen
      · exact hnd.1 hx
      · exact hdisj x (List.mem_cons_of_mem _ hx) hseen
    cases res with
    | some parts => exact signListAdv_distinctSign (ctx, msg, parts.bytes) hnd.2 hdisj'
    | none => exact signListAdv_distinctSign out hnd.2 hdisj'

/-- Adversary making `q` signing queries on pairwise distinct messages
`List.replicate start 0, …, List.replicate (start + q − 1) 0` under context `ctx`. -/
def distinctSignAdvFrom (ctx : Bytes) (out : Bytes × Bytes × Bytes) : Nat → (q : Nat) → Adv 0 q
  | _, 0 => .output out.1 out.2.1 out.2.2
  | start, q + 1 =>
    .signQuery ctx (List.replicate start 0) fun
      | some parts => distinctSignAdvFrom ctx (ctx, List.replicate start 0, parts.bytes) (start + 1) q
      | none => distinctSignAdvFrom ctx out (start + 1) q

/-- Concrete adversary in `Adv 0 q` asking `q` pairwise distinct messages under context `ctx`. -/
def distinctSignAdv (ctx : Bytes) (q : Nat) : Adv 0 q :=
  distinctSignAdvFrom ctx ([], [], []) 0 q

private theorem distinctSignAdvFrom_distinctSign (ctx : Bytes) :
    ∀ (out : Bytes × Bytes × Bytes) (start q : Nat) (seen : List (Bytes × Bytes)),
      (∀ x ∈ seen, x.2.length < start) →
      (distinctSignAdvFrom ctx out start q).DistinctSign seen
  | _, _, 0, _, _ => trivial
  | out, start, q + 1, seen, hlt => by
    refine ⟨fun hmem => ?_, fun res => ?_⟩
    · have h := hlt (ctx, List.replicate start 0) hmem
      simp only [List.length_replicate] at h
      omega
    · have hlt' : ∀ x ∈ (ctx, List.replicate start 0) :: seen, x.2.length < start + 1 := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hr
        · simp only [List.length_replicate]; omega
        · exact Nat.lt_trans (hlt x hr) (Nat.lt_succ_self start)
      cases res with
      | some parts =>
        exact distinctSignAdvFrom_distinctSign ctx (ctx, List.replicate start 0, parts.bytes)
          (start + 1) q ((ctx, List.replicate start 0) :: seen) hlt'
      | none =>
        exact distinctSignAdvFrom_distinctSign ctx out (start + 1) q
          ((ctx, List.replicate start 0) :: seen) hlt'

/-- For every `ctx` and every `q`, `distinctSignAdv ctx q` asks `q` pairwise distinct messages and
satisfies `Adv.DistinctSign []`. -/
theorem distinctSignAdv_distinctSign (ctx : Bytes) (q : Nat) :
    (distinctSignAdv ctx q).DistinctSign [] :=
  distinctSignAdvFrom_distinctSign ctx ([], [], []) 0 q [] (by simp)

/-! ## Section 2: Ideal hedged game equals the base game for `Adv.DistinctSign` -/

private theorem lookupCache_eq_none_of_not_mem {cache : List (Bytes × Bytes × Option SigParts)}
    {seen : List (Bytes × Bytes)} {ctx msg : Bytes}
    (hsub : ∀ x ∈ cache, (x.1, x.2.1) ∈ seen) (hnot : (ctx, msg) ∉ seen) :
    lookupCache cache ctx msg = none := by
  unfold lookupCache
  cases hf : cache.find? (fun x => x.1 == ctx && x.2.1 == msg) with
  | none => rfl
  | some x =>
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    have hin := hsub x hmem
    rw [hpred.1, hpred.2] at hin
    exact absurd hin hnot

/-- For any adversary satisfying `Adv.DistinctSign seen`, `runAdvRealHedged` and `runAdvRealMsgCtr`
give the exact same expectation for any function `F` independent of `CtrGameState.cache`, provided
every cached `(ctx, msg)` already belongs to `seen`. -/
theorem runAdvRealHedged_expect_eq_msgCtr (p : Params) (seed skSeed : Bytes)
    (Y_pub Y_sec : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes) (maxCtr : Nat)
    (F : CtrGameState → NNQ)
    (hF : ∀ ctx msg sig entries c1 c2 remRs remDs signed tbl advQs badR,
      F ⟨ctx, msg, sig, entries, c1, remRs, remDs, signed, tbl, advQs, badR⟩ =
      F ⟨ctx, msg, sig, entries, c2, remRs, remDs, signed, tbl, advQs, badR⟩) :
    ∀ {Q q : Nat} (A : Adv Q q) (seen : List (Bytes × Bytes))
      (entries : List SignedEntry) (cache : List (Bytes × Bytes × Option SigParts))
      (signed tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes),
      A.DistinctSign seen →
      (∀ x ∈ cache, (x.1, x.2.1) ∈ seen) →
      expect (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr A entries signed tbl advQs) F =
      expect (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr A entries cache signed tbl advQs) F
  | _, _, .output ctx msg sig, _, entries, cache, signed, tbl, advQs, _, _ => by
    simp only [runAdvRealHedged, runAdvRealMsgCtr, expect_pure]
    exact hF ctx msg sig entries [] cache [] [] signed tbl advQs false
  | _, _, .hashQuery u k, seen, entries, cache, signed, tbl, advQs, hdist, hsub => by
    rw [runAdvRealHedged, runAdvRealMsgCtr]
    cases totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl u with
    | some v =>
      exact runAdvRealHedged_expect_eq_msgCtr p seed skSeed Y_pub Y_sec wctr maxCtr F hF
        (k v) seen entries cache signed tbl (u :: advQs) (hdist v) hsub
    | none =>
      rw [expect_bind, expect_bind]
      exact expect_congr unifDigestVec fun v =>
        runAdvRealHedged_expect_eq_msgCtr p seed skSeed Y_pub Y_sec wctr maxCtr F hF
          (k v) seen entries cache signed ((u, v) :: tbl) (u :: advQs) (hdist v) hsub
  | _, _, .signQuery ctx msg k, seen, entries, cache, signed, tbl, advQs, hdist, hsub => by
    have hnot : (ctx, msg) ∉ seen := hdist.1
    have hcont : ∀ res, (k res).DistinctSign ((ctx, msg) :: seen) := hdist.2
    rw [runAdvRealHedged, runAdvRealMsgCtr]
    dsimp only
    by_cases hctx : ctx.length ≤ 255
    · rw [ite_eq_left hctx, ite_eq_left hctx, lookupCache_eq_none_of_not_mem hsub hnot]
      dsimp only
      rw [expect_bind, expect_bind]
      refine expect_congr unifSecret fun r => ?_
      rw [expect_bind, expect_bind]
      refine expect_congr _ fun res => ?_
      have hsub_cons : ∀ (opt : Option SigParts),
          ∀ x ∈ (ctx, msg, opt) :: cache, (x.1, x.2.1) ∈ (ctx, msg) :: seen := fun opt x hx => by
        rcases List.mem_cons.mp hx with rfl | hr
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hsub x hr)
      cases res.1 with
      | some cv =>
        rcases cv with ⟨ctr, v⟩
        dsimp only
        let parts := signY p Y_pub Y_sec wctr r ctr v.toList
        let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
        exact runAdvRealHedged_expect_eq_msgCtr p seed skSeed Y_pub Y_sec wctr maxCtr F hF
          (k (some parts)) ((ctx, msg) :: seen) (entry :: entries) ((ctx, msg, some parts) :: cache)
          res.2 tbl advQs (hcont (some parts)) (hsub_cons (some parts))
      | none =>
        dsimp only
        exact runAdvRealHedged_expect_eq_msgCtr p seed skSeed Y_pub Y_sec wctr maxCtr F hF
          (k none) ((ctx, msg) :: seen) entries ((ctx, msg, none) :: cache)
          res.2 tbl advQs (hcont none) (hsub_cons none)
    · rw [ite_eq_right hctx, ite_eq_right hctx]
      exact runAdvRealHedged_expect_eq_msgCtr p seed skSeed Y_pub Y_sec wctr maxCtr F hF
        (k none) ((ctx, msg) :: seen) entries cache signed tbl advQs (hcont none)
        (fun x hx => List.mem_cons_of_mem _ (hsub x hx))

/-- Fixed-public-table equality between the ideal no-cache hedged game and the cached base game
whenever `A (seed ++ pkRootY p Y_pub)` never signs the same `(ctx, msg)` twice. -/
theorem sufCmaGameRealHedgedWithRej_eq_msgCtr_of_distinctSign (p : Params) (seed : Bytes)
    (Y_pub : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (rejWots : List (Bytes × Vector UInt8 32)) (maxCtr Q q : Nat) (A : Bytes → Adv Q q)
    (hdist : (A (seed ++ pkRootY p Y_pub)).DistinctSign []) :
    prob (sufCmaGameRealHedgedWithRej p seed Y_pub wctr rejWots maxCtr Q q A) (· = true) =
      prob (sufCmaGameRealMsgCtrWithRej p seed Y_pub wctr rejWots maxCtr Q q A) (· = true) := by
  unfold sufCmaGameRealHedgedWithRej sufCmaGameRealMsgCtrWithRej
  simp only [prob_bind]
  refine expect_congr unifSecret fun skSeed =>
    expect_congr (sampleMap (secDomainAdrs p)) fun Y_sec => ?_
  exact runAdvRealHedged_expect_eq_msgCtr p seed skSeed Y_pub Y_sec wctr maxCtr
    (fun st => prob (.bind (finishVerify p seed (pkRootY p Y_pub)
        (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
      .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
    (A (seed ++ pkRootY p Y_pub)) [] [] [] rejWots [] [] hdist (by simp)

/-- For any adversary that asks each `(ctx, msg)` of the signer at most once along every path, the
ideal no-cache hedged game `sufCmaGameUniformPubHedged` has the exact same winning probability as
the cached base game `sufCmaGameUniformPub`. -/
theorem sufCmaGameUniformPubHedged_eq_uniformPub_of_distinctSign (p : Params) (seed : Bytes)
    (maxWotsCtr maxMsgCtr Q q : Nat) (A : Bytes → Adv Q q)
    (hdist : ∀ pk, (A pk).DistinctSign []) :
    prob (sufCmaGameUniformPubHedged p seed maxWotsCtr maxMsgCtr Q q A) (· = true) =
      prob (sufCmaGameUniformPub p seed maxWotsCtr maxMsgCtr Q q A) (· = true) := by
  unfold sufCmaGameUniformPubHedged sufCmaGameUniformPub
  rw [prob_bind, prob_bind]
  refine expect_congr (samplePubWithWotsCtr p maxWotsCtr) fun opt => ?_
  cases opt with
  | none => rfl
  | some triple =>
    rcases triple with ⟨Y_pub, wctr, rejWots⟩
    exact sufCmaGameRealHedgedWithRej_eq_msgCtr_of_distinctSign p seed Y_pub wctr rejWots
      maxMsgCtr Q q A (hdist (seed ++ pkRootY p Y_pub))

/-- General uniform-oracle SUF-CMA bound for the ideal no-cache hedged game against adversaries
that never sign the same `(ctx, msg)` twice along any path. -/
theorem rom_suf_cma_security_uniform_pub_hedged_distinctSign {p : Params} (hv : p.Valid)
    {seed : Bytes} (hseed : seed.length = 16)
    {maxWotsCtr maxMsgCtr : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (Q q : Nat) (A : Bytes → Adv Q q) (hdist : ∀ pk, (A pk).DistinctSign []) :
    prob (sufCmaGameUniformPubHedged p seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z := by
  rw [sufCmaGameUniformPubHedged_eq_uniformPub_of_distinctSign p seed maxWotsCtr maxMsgCtr Q q A hdist]
  exact rom_suf_cma_security_uniform_pub hv hseed hmaxW hmaxM Q q A

/-- **`B_SLH_DSA_128` ideal no-cache hedged bound when each `(ctx, msg)` is signed at most once**
(`q ≤ 2^34`, `maxWotsCtr, maxMsgCtr ≤ 2^32`): `Pr[win] ≤ (13·Q + 3441) / 2^130`. -/
theorem B_SLH_DSA_128_suf_cma_uniform_pub_hedged_distinctSign_tight {seed : Bytes}
    (hseed : seed.length = 16) {maxWotsCtr maxMsgCtr Q q : Nat}
    (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (hq : q ≤ 2 ^ 34) (A : Bytes → Adv Q q) (hdist : ∀ pk, (A pk).DistinctSign []) :
    prob (sufCmaGameUniformPubHedged B_SLH_DSA_128 seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (13 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) := by
  rw [sufCmaGameUniformPubHedged_eq_uniformPub_of_distinctSign B_SLH_DSA_128 seed maxWotsCtr maxMsgCtr Q q A hdist]
  exact B_SLH_DSA_128_suf_cma_uniform_pub_tight hseed hmaxW hmaxM hq A

/-- One-query replay wins the ideal no-cache hedged game with probability `0`. -/
theorem replayAdv_hedged_loses {p : Params} (hv : p.Valid) {seed : Bytes} (hseed : seed.length = 16)
    {maxWotsCtr : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (maxMsgCtr : Nat) (ctx msg : Bytes) :
    prob (sufCmaGameUniformPubHedged p seed maxWotsCtr maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
      (· = true) = 0 := by
  rw [sufCmaGameUniformPubHedged_eq_uniformPub_of_distinctSign p seed maxWotsCtr maxMsgCtr 0 1
      (fun _ => replayAdv ctx msg) (fun _ => replayAdv_distinctSign ctx msg)]
  exact replayAdv_uniformPub_loses hv hseed hmaxW maxMsgCtr ctx msg

/-- Exact 1-query replay equivalence between `sufCmaGameUniformPubHedgedFull` and
`sufCmaGameUniformPubFull`. -/
theorem replayAdv_hedged_verifies_eq (p : Params) (seed : Bytes)
    (maxWotsCtr maxMsgCtr : Nat) (ctx msg : Bytes) :
    prob (sufCmaGameUniformPubHedgedFull p seed maxWotsCtr maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
      (fun
        | none => False
        | some (_, _, _, _, st, vr) =>
          vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) =
    prob (sufCmaGameUniformPubFull p seed maxWotsCtr maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
      (fun
        | none => False
        | some (_, _, _, _, st, vr) =>
          vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) := by
  unfold sufCmaGameUniformPubHedgedFull sufCmaGameUniformPubFull
  rw [prob_bind, prob_bind]
  refine expect_congr (samplePubWithWotsCtr p maxWotsCtr) fun opt => ?_
  cases opt with
  | none => rfl
  | some triple =>
    rcases triple with ⟨Y_pub, wctr, rejWots⟩
    unfold sufCmaGameRealHedgedWithRejFull sufCmaGameRealMsgCtrWithRejFull
    simp only [prob_bind, expect_bind]
    refine expect_congr unifSecret fun skSeed =>
      expect_congr (sampleMap (secDomainAdrs p)) fun Y_sec => ?_
    exact runAdvRealHedged_expect_eq_msgCtr p seed skSeed Y_pub Y_sec wctr maxMsgCtr
      (fun st => expect (finishVerify p seed (pkRootY p Y_pub)
          (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
        @ite NNQ (vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false)
          (Classical.propDecidable _) 1 0)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
      (replayAdv ctx msg) [] [] [] rejWots [] [] (replayAdv_distinctSign ctx msg) (by simp)

/-- Overwhelming replay acceptance (non-vacuity) in `sufCmaGameUniformPubHedgedFull` for
`B_SLH_DSA_128` at `maxWotsCtr = maxMsgCtr = 2^32` (`Pr[replay verifies] ≥ 1 − 1 / 2^8191`). -/
theorem B_SLH_DSA_128_hedged_replay_verifies_ge {seed : Bytes} (hseed : seed.length = 16)
    {ctx msg : Bytes} (hctx : ctx.length ≤ 255) :
    (1 : NNQ) ≤
      prob (sufCmaGameUniformPubHedgedFull B_SLH_DSA_128 seed (2 ^ 32) (2 ^ 32) 0 1
          (fun _ => replayAdv ctx msg))
        (fun
          | none => False
          | some (_, _, _, _, st, vr) =>
            vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) +
      ofFrac 1 (2 ^ 8191) (Nat.two_pow_pos 8191) := by
  rw [replayAdv_hedged_verifies_eq]
  exact B_SLH_DSA_128_replayAdv_uniformPub_verifies_ge hseed hctx

/-! ## Section 3: SPEC HMAC-SHA-256 hedged game for `Adv.DistinctSign` -/

private theorem ofFrac_le_ofFrac_ds {a b d : Nat} (hd : 0 < d) (h : a ≤ b) :
    ofFrac a d hd ≤ ofFrac b d hd := by
  rw [le_iff]; exact Nat.mul_le_mul_right d h

private theorem ofNat_mul_ofFrac_one_ds (a d : Nat) (hd : 0 < d) :
    ofNat a * ofFrac 1 d hd = ofFrac a d hd := by
  unfold ofNat
  rw [mul_ofFrac, NNQ.eq_iff, Nat.mul_one, Nat.one_mul]

/-- Invariant of the HMAC-SHA-256 hedged coupling on `Adv.DistinctSign`: tracks previously signed
`(ctx', msg')` pairs in `seen` instead of `rand'` values, so every new signing query's inner HMAC
input is guaranteed fresh regardless of `rand`. -/
private structure HmacHedgedDistinctInv (skPrf : Bytes) (seen : List (Bytes × Bytes))
    (usedIn : List (Vector UInt8 32))
    (signedH signedI tbl : List (Bytes × Vector UInt8 32)) : Prop where
  rel : SignedHmacRel skPrf signedH signedI
  noKeyTbl : ∀ kv ∈ tbl, ¬ isHmacKeyed skPrf kv.1
  signedKeys : ∀ kv ∈ signedH,
    ¬ isHmacKeyed skPrf kv.1 ∨
    (∃ rand' ctx' msg', (ctx', msg') ∈ seen ∧ rand'.length = 16 ∧ ctx'.length ≤ 255 ∧
      kv.1 = hmacInnerInput skPrf (randomiserMsg rand' 0 ctx' msg')) ∨
    (∃ v' ∈ usedIn, kv.1 = hmacOuterInput skPrf v'.toList)

/-- Single signing-query step lemma for `runAdvRealHmacHedged_coupled_distinctSign`. -/
private theorem hmacHedgedDistinct_sign_step {p : Params} {seed skSeed skPrf : Bytes}
    (hseed : seed.length = 16) (hskPrf : skPrf.length = 16)
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes} {maxCtr : Nat}
    {Q q : Nat} (ctx msg : Bytes) (hctx : ctx.length ≤ 255)
    (k : Option SigParts → Adv Q q) (entries : List SignedEntry)
    (seen : List (Bytes × Bytes)) (hnot : (ctx, msg) ∉ seen)
    (usedIn : List (Vector UInt8 32))
    (signedH signedI tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes)
    (hinv : HmacHedgedDistinctInv skPrf seen usedIn signedH signedI tbl)
    (hih : ∀ (res : Option SigParts) e' uI' sH' sI',
      HmacHedgedDistinctInv skPrf ((ctx, msg) :: seen) uI' sH' sI' tbl →
      winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k res) e' sH' tbl advQs ≤
      idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k res) e' sI' tbl advQs +
        ofFrac (2 * q * uI'.length + q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257)) :
    winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr
      (.signQuery ctx msg k) entries signedH tbl advQs ≤
    idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr
      (.signQuery ctx msg k) entries signedI tbl advQs +
      ofFrac (2 * (q + 1) * usedIn.length + (q + 1) * q) (2 ^ 257) (Nat.two_pow_pos 257) := by
  let BnextI := ofFrac (2 * q * (usedIn.length + 1) + q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257)
  let BcolI := ofFrac (2 * usedIn.length) (2 ^ 257) (Nat.two_pow_pos 257)
  let RHS := idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr
    (.signQuery ctx msg k) entries signedI tbl advQs
  have hRHS_eq : RHS =
      expect unifSecret fun r =>
      expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
        (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signedI) fun res =>
      match res.1 with
      | some (ctr, v) =>
        let parts := signY p Y_pub Y_sec wctr r ctr v.toList
        let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
        idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k (some parts))
          (entry :: entries) res.2 tbl advQs
      | none =>
        idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k none)
          entries res.2 tbl advQs := by
    unfold RHS idealProbHedged
    rw [runAdvRealHedged]; dsimp only; rw [ite_eq_left hctx]
    simp only [prob_bind, expect_bind]
    refine expect_congr unifSecret fun r => expect_congr _ fun res => ?_
    cases res.1 <;> rfl
  have hLHS_eq : winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr
        (.signQuery ctx msg k) entries signedH tbl advQs =
      expect unifSecret fun rand =>
      expect (evalHmacRandomiser (detReal p seed skSeed Y_pub Y_sec wctr) skPrf rand ctx msg signedH tbl) fun rRes =>
      expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) rRes.1 ctx msg
          (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr rRes.2) fun res =>
      match res.1 with
      | some (ctr, v) =>
        let parts := signY p Y_pub Y_sec wctr rRes.1 ctr v.toList
        let entry : SignedEntry := ⟨⟨ctx, msg, rRes.1, ctr⟩, parts, v⟩
        winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k (some parts))
          (entry :: entries) res.2 tbl advQs
      | none =>
        winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k none)
          entries res.2 tbl advQs := by
    unfold winProbHmacHedged
    rw [runAdvRealHmacHedged]; dsimp only; rw [ite_eq_left hctx]
    simp only [prob_bind, expect_bind]
    refine expect_congr unifSecret fun rand => expect_congr _ fun rRes => expect_congr _ fun res => ?_
    cases res.1 <;> rfl
  rw [hLHS_eq]
  have hrandStep : ∀ rand : Bytes, rand.length = 16 →
      expect (evalHmacRandomiser (detReal p seed skSeed Y_pub Y_sec wctr) skPrf rand ctx msg signedH tbl) (fun rRes =>
        expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) rRes.1 ctx msg
            (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr rRes.2) fun res =>
        match res.1 with
        | some (ctr, v) =>
          let parts := signY p Y_pub Y_sec wctr rRes.1 ctr v.toList
          let entry : SignedEntry := ⟨⟨ctx, msg, rRes.1, ctr⟩, parts, v⟩
          winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k (some parts))
            (entry :: entries) res.2 tbl advQs
        | none =>
          winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k none)
            entries res.2 tbl advQs) ≤
      RHS + (BcolI + BnextI) := fun rand hrand_len => by
    let uIn := hmacInnerInput skPrf (randomiserMsg rand 0 ctx msg)
    have hIn_none : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedH) tbl uIn = none := by
      have hhon : lookupHonest p seed skSeed Y_pub Y_sec wctr uIn = none :=
        lookupHonest_not_hmac hseed hskPrf (isHmacKeyed_inner hskPrf (randomiserMsg rand 0 ctx msg))
      have htbl : lookupAssoc tbl uIn = none :=
        lookupAssoc_eq_none_iff.mpr fun kv hkv heq =>
          hinv.noKeyTbl kv hkv (heq ▸ isHmacKeyed_inner hskPrf _)
      have hsig : lookupAssoc signedH uIn = none := by
        rw [lookupAssoc_eq_none_iff]
        intro kv hkv heq
        rcases hinv.signedKeys kv hkv with hnotK | ⟨rand', ctx', msg', hcm', hr'_len, hc', hin'⟩ | ⟨_, _, hout'⟩
        · exact hnotK (heq ▸ isHmacKeyed_inner hskPrf _)
        · have hm := hmacInnerInput_inj (hin'.symm.trans heq)
          obtain ⟨-, -, rfl, rfl⟩ := randomiserMsg_inj hr'_len hrand_len hc' hctx hm
          exact hnot hcm'
        · exact hmacInnerInput_ne_hmacOuterInput hskPrf hskPrf _ _ (heq.symm.trans hout')
      simp [totalLookup, detReal, hhon, hsig, htbl]
    rw [expect_evalHmacRandomiser_fresh hIn_none]
    dsimp only
    have hInStep : ∀ vIn : Vector UInt8 32,
        expect (queryOracleSigned (detReal p seed skSeed Y_pub Y_sec wctr) ((uIn, vIn) :: signedH) tbl
            (hmacOuterInput skPrf vIn.toList)) (fun resOut =>
          expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) (resOut.1.toList.take 16) ctx msg
              (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr resOut.2) fun res =>
          match res.1 with
          | some (ctr, v) =>
            let parts := signY p Y_pub Y_sec wctr (resOut.1.toList.take 16) ctr v.toList
            let entry : SignedEntry := ⟨⟨ctx, msg, resOut.1.toList.take 16, ctr⟩, parts, v⟩
            winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k (some parts))
              (entry :: entries) res.2 tbl advQs
          | none =>
            winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k none)
              entries res.2 tbl advQs) ≤
        @ite NNQ (vIn ∈ usedIn) (Classical.propDecidable _) 1 0 + (RHS + BnextI) := fun vIn => by
      by_cases hmem : vIn ∈ usedIn
      · rw [ite_eq_left hmem]
        have h1 : (1 : NNQ) ≤ 1 + (RHS + BnextI) := le_add_right 1 _
        rw [← expect_const _ (1 + (RHS + BnextI))]
        refine expect_le _ fun _ => ?_
        rw [← expect_const _ (1 + (RHS + BnextI))]
        refine expect_le _ fun res => ?_
        cases res.1 <;> exact le_trans (winProbHmacHedged_le_one ..) h1
      · rw [ite_eq_right hmem, zero_add]
        let signedH1 := (uIn, vIn) :: signedH
        let uOut := hmacOuterInput skPrf vIn.toList
        have hOut_none : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedH1) tbl uOut = none := by
          have hhon : lookupHonest p seed skSeed Y_pub Y_sec wctr uOut = none :=
            lookupHonest_not_hmac hseed hskPrf (isHmacKeyed_outer hskPrf vIn.toList)
          have htbl : lookupAssoc tbl uOut = none :=
            lookupAssoc_eq_none_iff.mpr fun kv hkv heq =>
              hinv.noKeyTbl kv hkv (heq ▸ isHmacKeyed_outer hskPrf _)
          have hsig : lookupAssoc signedH1 uOut = none := by
            rw [lookupAssoc_eq_none_iff]
            intro kv hkv heq
            rcases List.mem_cons.mp hkv with rfl | hr
            · exact hmacInnerInput_ne_hmacOuterInput hskPrf hskPrf _ _ heq
            · rcases hinv.signedKeys kv hr with hnotK | ⟨_, _, _, _, _, _, hin'⟩ | ⟨v', hv', hout'⟩
              · exact hnotK (heq ▸ isHmacKeyed_outer hskPrf _)
              · exact hmacInnerInput_ne_hmacOuterInput hskPrf hskPrf _ _ (hin'.symm.trans heq)
              · have hveq := hmacOuterInput_inj (hout'.symm.trans heq)
                exact hmem (vec32_eq_of_toList_eq_hmac hveq ▸ hv')
          simp [totalLookup, detReal, hhon, hsig, htbl]
        unfold queryOracleSigned; dsimp only; rw [hOut_none, expect_bind]
        have hV : ∀ vOut : Vector UInt8 32,
            expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) (vOut.toList.take 16) ctx msg
                (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr ((uOut, vOut) :: signedH1)) (fun res =>
              match res.1 with
              | some (ctr, v) =>
                let parts := signY p Y_pub Y_sec wctr (vOut.toList.take 16) ctr v.toList
                let entry : SignedEntry := ⟨⟨ctx, msg, vOut.toList.take 16, ctr⟩, parts, v⟩
                winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k (some parts))
                  (entry :: entries) res.2 tbl advQs
              | none =>
                winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k none)
                  entries res.2 tbl advQs) ≤
            expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) (vOut.toList.take 16) ctx msg
                (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signedI) (fun res =>
              (match res.1 with
              | some (ctr, v) =>
                let parts := signY p Y_pub Y_sec wctr (vOut.toList.take 16) ctr v.toList
                let entry : SignedEntry := ⟨⟨ctx, msg, vOut.toList.take 16, ctr⟩, parts, v⟩
                idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k (some parts))
                  (entry :: entries) res.2 tbl advQs
              | none =>
                idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k none)
                  entries res.2 tbl advQs) + BnextI) := fun vOut => by
          let signedH2 := (uOut, vOut) :: signedH1
          have hrel2 : SignedHmacRel skPrf signedH2 signedI :=
            signedHmacRel_cons_hmac (signedHmacRel_cons_hmac hinv.rel (isHmacKeyed_inner hskPrf _))
              (isHmacKeyed_outer hskPrf _)
          refine searchMsgCtr_coupled_hmac hskPrf maxCtr 0 signedH2 signedI hrel2 _ _
            fun optRes sH' sI' hrel' _ hmem' _ => ?_
          have hinv' : HmacHedgedDistinctInv skPrf ((ctx, msg) :: seen) (vIn :: usedIn) sH' sI' tbl :=
            ⟨hrel', hinv.noKeyTbl, fun kv hkv => by
              rcases hmem' kv hkv with h2 | hnotK
              · rcases List.mem_cons.mp h2 with rfl | h1
                · exact Or.inr (Or.inr ⟨vIn, List.mem_cons_self .., rfl⟩)
                · rcases List.mem_cons.mp h1 with rfl | h0
                  · exact Or.inr (Or.inl ⟨rand, ctx, msg, List.mem_cons_self .., hrand_len, hctx, rfl⟩)
                  · rcases hinv.signedKeys kv h0 with hn | ⟨r', c', m', hcm', hrl', hc', hu'⟩ | ⟨v', hv', hu'⟩
                    · exact Or.inl hn
                    · exact Or.inr (Or.inl ⟨r', c', m', List.mem_cons_of_mem _ hcm', hrl', hc', hu'⟩)
                    · exact Or.inr (Or.inr ⟨v', List.mem_cons_of_mem _ hv', hu'⟩)
              · exact Or.inl hnotK⟩
          cases optRes with
          | none =>
            dsimp only
            exact hih none entries (vIn :: usedIn) sH' sI' hinv'
          | some cv =>
            rcases cv with ⟨ctr, v⟩
            dsimp only
            let parts := signY p Y_pub Y_sec wctr (vOut.toList.take 16) ctr v.toList
            let entry : SignedEntry := ⟨⟨ctx, msg, vOut.toList.take 16, ctr⟩, parts, v⟩
            exact hih (some parts) (entry :: entries) (vIn :: usedIn) sH' sI' hinv'
        let body (r : Bytes) : NNQ :=
          expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
              (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signedI) (fun res =>
            (match res.1 with
            | some (ctr, v) =>
              let parts := signY p Y_pub Y_sec wctr r ctr v.toList
              let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
              idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k (some parts))
                (entry :: entries) res.2 tbl advQs
            | none =>
              idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k none)
                entries res.2 tbl advQs) + BnextI)
        calc expect unifDigestVec (fun vOut => expect (.pure (vOut, (uOut, vOut) :: signedH1)) _)
            = expect unifDigestVec (fun vOut =>
                expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) (vOut.toList.take 16) ctx msg
                    (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr ((uOut, vOut) :: signedH1)) _) :=
              expect_congr unifDigestVec fun _ => expect_pure ..
          _ ≤ expect unifDigestVec (fun vOut => body (vOut.toList.take 16)) :=
              expect_le unifDigestVec hV
          _ = expect unifSecret body :=
              expect_unifDigestVec_take16 body
          _ = RHS + BnextI := by
              rw [hRHS_eq]
              dsimp only [body]
              rw [expect_congr unifSecret (fun _ => by rw [expect_add, expect_const]),
                expect_add, expect_const]
    calc expect unifDigestVec _
        ≤ expect unifDigestVec (fun vIn =>
            @ite NNQ (vIn ∈ usedIn) (Classical.propDecidable _) 1 0 + (RHS + BnextI)) :=
          expect_le unifDigestVec hInStep
      _ = prob unifDigestVec (fun vIn => vIn ∈ usedIn) + (RHS + BnextI) := by
          rw [expect_add, expect_const]; rfl
      _ ≤ BcolI + (RHS + BnextI) :=
          add_le_add (prob_unifDigestVec_mem_le usedIn) (le_refl _)
      _ = RHS + (BcolI + BnextI) := by
          rw [← add_assoc, add_comm BcolI RHS, add_assoc]
  calc expect unifSecret _
      ≤ expect unifSecret (fun _ => RHS + (BcolI + BnextI)) := by
        unfold unifSecret; simp only [expect_bind, expect_pure]
        exact expect_le _ fun N => hrandStep (be N.val 16) (be_length N.val 16)
    _ = RHS + (BcolI + BnextI) := expect_const unifSecret _
    _ = RHS + ofFrac (2 * (q + 1) * usedIn.length + (q + 1) * q) (2 ^ 257) (Nat.two_pow_pos 257) := by
        dsimp only [BcolI, BnextI]
        rw [add_ofFrac_same, hmac_col_step_arith]

/-- Core coupling for hedged HMAC-SHA-256 mode against adversaries satisfying `Adv.DistinctSign`:
eliminates the `rand`-repetition term completely, leaving only the `2^−257` inner-digest collision
term plus `EvAdvHitsHmac`. -/
private theorem runAdvRealHmacHedged_coupled_distinctSign {p : Params} {seed skSeed skPrf : Bytes}
    (hseed : seed.length = 16) (hskPrf : skPrf.length = 16)
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes} (maxCtr : Nat) :
    ∀ {Q q : Nat} (A : Adv Q q) (entries : List SignedEntry)
      (seen : List (Bytes × Bytes)) (usedIn : List (Vector UInt8 32))
      (signedH signedI tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes),
      A.DistinctSign seen →
      HmacHedgedDistinctInv skPrf seen usedIn signedH signedI tbl →
      winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr A entries signedH tbl advQs ≤
      idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr A entries signedI tbl advQs +
        ofFrac (2 * q * usedIn.length + q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257)
  | _, _, .output ctx msg sig, entries, _, _, signedH, signedI, tbl, advQs, _, hinv => by
    unfold winProbHmacHedged idealProbHedged
    simp only [runAdvRealHmacHedged, runAdvRealHedged, prob_bind, expect_pure]
    rw [finishVerify_congr_hmac hseed hskPrf hinv.rel ctx msg sig]
    change prob (finishVerify p seed (pkRootY p Y_pub) (detReal p seed skSeed Y_pub Y_sec wctr signedI) ctx msg sig tbl) _ ≤
      prob (finishVerify p seed (pkRootY p Y_pub) (detReal p seed skSeed Y_pub Y_sec wctr signedI) ctx msg sig tbl) _ + _
    exact le_trans (prob_mono _ fun vr h => Or.inl ((Bool.and_eq_true ..).mp h)) (le_add_right _ _)
  | _, _, .hashQuery u k, entries, seen, usedIn, signedH, signedI, tbl, advQs, hdist, hinv => by
    by_cases hhmac : isHmacKeyed skPrf u
    · have hR1 : idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (.hashQuery u k)
          entries signedI tbl advQs = 1 := by
        unfold idealProbHedged
        have hadv1 : prob (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr (.hashQuery u k)
            entries signedI tbl advQs) (fun st => u ∈ st.advQs) = 1 := by
          rw [runAdvRealHedged]
          split
          · exact runAdvRealHedged_advQs_mono p seed skSeed Y_pub Y_sec wctr maxCtr u (k _) _ _ _ _
              (List.mem_cons_self ..)
          · rw [prob_bind, ← expect_const unifDigestVec 1]
            exact expect_congr unifDigestVec fun v =>
              runAdvRealHedged_advQs_mono p seed skSeed Y_pub Y_sec wctr maxCtr u (k v) _ _ _ _
                (List.mem_cons_self ..)
        have hge : prob (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr (.hashQuery u k)
            entries signedI tbl advQs) (fun st => u ∈ st.advQs) ≤
            prob (.bind (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr (.hashQuery u k)
                entries signedI tbl advQs) fun st =>
              .bind (finishVerify p seed (pkRootY p Y_pub)
                (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
              .pure (st, vr))
            (fun o => (o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = true) ∨
              EvAdvHitsHmac skPrf o.1) := by
          rw [prob_bind]; unfold prob
          refine expect_le _ fun st => ?_
          by_cases hm : u ∈ st.advQs
          · rw [ite_eq_left hm]
            have h1 : prob (.bind (finishVerify p seed (pkRootY p Y_pub)
                (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl)
                fun vr => .pure (st, vr))
              (fun o => (o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = true) ∨
                EvAdvHitsHmac skPrf o.1) = 1 := by
              rw [prob_bind_pure]; unfold prob
              exact (expect_congr _ fun _ => ite_eq_left (Or.inr ⟨u, hm, hhmac⟩)).trans (expect_const _ 1)
            unfold prob at h1; rw [h1]; exact le_refl 1
          · rw [ite_eq_right hm]; exact zero_le _
        rw [hadv1] at hge
        exact nnq_le_antisymm (prob_le_one _ _) hge
      rw [hR1]; exact le_trans (winProbHmacHedged_le_one ..) (le_add_right 1 _)
    · have hlu_eq := totalLookup_detReal_congr (p := p) (seed := seed) (skSeed := skSeed)
        (Y_pub := Y_pub) (Y_sec := Y_sec) (wctr := wctr) (tbl := tbl) hinv.rel hhmac
      unfold winProbHmacHedged idealProbHedged
      rw [runAdvRealHmacHedged, runAdvRealHedged, hlu_eq]
      cases totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedI) tbl u with
      | some v =>
        exact runAdvRealHmacHedged_coupled_distinctSign hseed hskPrf maxCtr (k v) entries seen usedIn
          signedH signedI tbl (u :: advQs) (hdist v) hinv
      | none =>
        simp only [prob_bind, expect_bind]
        have hpt : ∀ v : Vector UInt8 32,
            winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k v)
              entries signedH ((u, v) :: tbl) (u :: advQs) ≤
            idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k v)
              entries signedI ((u, v) :: tbl) (u :: advQs) +
            ofFrac (2 * _ * usedIn.length + _ * (_ - 1)) (2 ^ 257) (Nat.two_pow_pos 257) := fun v =>
          runAdvRealHmacHedged_coupled_distinctSign hseed hskPrf maxCtr (k v) entries seen usedIn
            signedH signedI ((u, v) :: tbl) (u :: advQs) (hdist v)
            ⟨hinv.rel, fun kv hkv => by
                rcases List.mem_cons.mp hkv with rfl | hr
                · exact hhmac
                · exact hinv.noKeyTbl kv hr,
              hinv.signedKeys⟩
        calc expect unifDigestVec _
            ≤ expect unifDigestVec (fun v =>
                idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k v)
                  entries signedI ((u, v) :: tbl) (u :: advQs) +
                ofFrac (2 * _ * usedIn.length + _ * (_ - 1)) (2 ^ 257) (Nat.two_pow_pos 257)) :=
              expect_le unifDigestVec fun v => hpt v
          _ = _ := by rw [expect_add, expect_const]; rfl
  | Q, q + 1, .signQuery ctx msg k, entries, seen, usedIn, signedH, signedI, tbl, advQs, hdist, hinv => by
    have hnot : (ctx, msg) ∉ seen := hdist.1
    have hcont : ∀ res, (k res).DistinctSign ((ctx, msg) :: seen) := hdist.2
    have hmonI : ofFrac (2 * q * usedIn.length + q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) ≤
        ofFrac (2 * (q + 1) * usedIn.length + (q + 1) * q) (2 ^ 257) (Nat.two_pow_pos 257) :=
      ofFrac_le_ofFrac_ds (Nat.two_pow_pos 257) (hmac_col_mono_arith q usedIn.length)
    rw [Nat.add_sub_cancel]
    by_cases hctx : ctx.length ≤ 255
    · exact hmacHedgedDistinct_sign_step hseed hskPrf ctx msg hctx k entries seen hnot usedIn
        signedH signedI tbl advQs hinv
        (fun res e' uI' sH' sI' hinv' =>
          runAdvRealHmacHedged_coupled_distinctSign hseed hskPrf maxCtr (k res) e'
            ((ctx, msg) :: seen) uI' sH' sI' tbl advQs (hcont res) hinv')
    · unfold winProbHmacHedged idealProbHedged
      rw [runAdvRealHmacHedged, runAdvRealHedged]; dsimp only
      rw [ite_eq_right hctx, ite_eq_right hctx]
      have hinv' : HmacHedgedDistinctInv skPrf ((ctx, msg) :: seen) usedIn signedH signedI tbl :=
        ⟨hinv.rel, hinv.noKeyTbl, fun kv hkv => by
          rcases hinv.signedKeys kv hkv with hn | ⟨r', c', m', hcm', hrl', hc', hu'⟩ | ⟨v', hv', hu'⟩
          · exact Or.inl hn
          · exact Or.inr (Or.inl ⟨r', c', m', List.mem_cons_of_mem _ hcm', hrl', hc', hu'⟩)
          · exact Or.inr (Or.inr ⟨v', hv', hu'⟩)⟩
      exact le_trans
        (runAdvRealHmacHedged_coupled_distinctSign hseed hskPrf maxCtr (k none) entries
          ((ctx, msg) :: seen) usedIn signedH signedI tbl advQs (hcont none) hinv')
        (add_le_add (le_refl _) hmonI)

/-- Black-box reduction from the hedged HMAC-SHA-256 randomiser game to the cached base game
`sufCmaGameRealMsgCtrWithRej` for adversaries that ask each `(ctx, msg)` at most once: extra loss
is `Q / 2^128 + q·(q − 1) / 2^257`, with no `rand`-repetition or `q·Q` term. -/
theorem sufCmaGameRealHmacHedgedWithRej_le_of_distinctSign {p : Params} {seed : Bytes}
    (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    {rejWots : List (Bytes × Vector UInt8 32)} (hrej : ValidRejWots p Y_pub wctr rejWots)
    (maxCtr Q q : Nat) (A : Bytes → Adv Q q)
    (hdist : (A (seed ++ pkRootY p Y_pub)).DistinctSign []) :
    prob (sufCmaGameRealHmacHedgedWithRej p seed Y_pub wctr rejWots maxCtr Q q A) (· = true) ≤
      prob (sufCmaGameRealMsgCtrWithRej p seed Y_pub wctr rejWots maxCtr Q q A) (· = true) +
      ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) := by
  rw [← sufCmaGameRealHedgedWithRej_eq_msgCtr_of_distinctSign p seed Y_pub wctr rejWots maxCtr Q q A hdist]
  unfold sufCmaGameRealHmacHedgedWithRej sufCmaGameRealHedgedWithRej
  have hL_swap :
      prob (.bind unifSecret fun skPrf =>
        .bind unifSecret fun skSeed =>
        .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
        .bind (runAdvRealHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr
            (A (seed ++ pkRootY p Y_pub)) [] rejWots [] []) fun st =>
        .bind (finishVerify p seed (pkRootY p Y_pub)
            (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
        .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) =
      expect unifSecret fun skSeed =>
      expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
      expect unifSecret fun skPrf =>
        winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr
          (A (seed ++ pkRootY p Y_pub)) [] rejWots [] [] := by
    have h1 : prob (.bind unifSecret fun skPrf =>
        .bind unifSecret fun skSeed =>
        .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
        .bind (runAdvRealHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr
            (A (seed ++ pkRootY p Y_pub)) [] rejWots [] []) fun st =>
        .bind (finishVerify p seed (pkRootY p Y_pub)
            (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
        .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) =
      expect unifSecret fun skPrf =>
      expect unifSecret fun skSeed =>
      expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
        winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr
          (A (seed ++ pkRootY p Y_pub)) [] rejWots [] [] := by
      simp only [prob_bind]; rfl
    rw [h1, expect_swap]
    exact expect_congr unifSecret fun skSeed => expect_swap ..
  rw [hL_swap]
  have hinner : ∀ skSeed Y_sec,
      expect unifSecret (fun skPrf =>
        winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr
          (A (seed ++ pkRootY p Y_pub)) [] rejWots [] []) ≤
      prob (.bind (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr
            (A (seed ++ pkRootY p Y_pub)) [] rejWots [] []) fun st =>
        .bind (finishVerify p seed (pkRootY p Y_pub)
            (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
        .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) +
      ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) := fun skSeed Y_sec => by
    let idealD := Dist.bind (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr
          (A (seed ++ pkRootY p Y_pub)) [] rejWots [] []) fun st =>
      .bind (finishVerify p seed (pkRootY p Y_pub)
          (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
      .pure (st, vr)
    have hpt : ∀ skPrf : Bytes, skPrf.length = 16 →
        winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr
          (A (seed ++ pkRootY p Y_pub)) [] rejWots [] [] ≤
        prob idealD (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = true) +
        prob idealD (fun o => EvAdvHitsHmac skPrf o.1) +
        ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) := fun skPrf hskPrf => by
      have hinv0 : HmacHedgedDistinctInv skPrf [] [] rejWots rejWots [] :=
        ⟨fun _ _ => rfl, by simp, fun kv hkv => Or.inl (by
          obtain ⟨⟨j, g, c, -, -, -, -, hu⟩, -⟩ := hrej.2 kv hkv
          rw [hu]; exact tweakInput_not_isHmacKeyed (boundSeedY_length Y_pub) hskPrf (.wotsDigest j g) _)⟩
      have hc := runAdvRealHmacHedged_coupled_distinctSign (p := p) (skSeed := skSeed) (Y_pub := Y_pub)
        (Y_sec := Y_sec) (wctr := wctr) hseed hskPrf maxCtr
        (A (seed ++ pkRootY p Y_pub)) [] [] [] rejWots rejWots [] [] hdist hinv0
      simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at hc
      exact le_trans hc (add_le_add (prob_or_le idealD _ _) (le_refl _))
    have hwin_eq : prob idealD (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = true) =
        prob (.bind (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr
              (A (seed ++ pkRootY p Y_pub)) [] rejWots [] []) fun st =>
          .bind (finishVerify p seed (pkRootY p Y_pub)
              (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
          .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) := by
      simp only [idealD, prob_bind, prob_pure]
      refine expect_congr _ fun st => expect_congr _ fun vr => ?_
      by_cases h : vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = true
      · rw [ite_eq_left h, ite_eq_left (by simp [h.1, h.2])]
      · rw [ite_eq_right h, ite_eq_right (by rw [Bool.and_eq_true]; exact h)]
    have hkey_le : expect unifSecret (fun skPrf => prob idealD (fun o => EvAdvHitsHmac skPrf o.1)) ≤
        ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) := by
      have hsw : expect unifSecret (fun skPrf => prob idealD (fun o => EvAdvHitsHmac skPrf o.1)) =
          expect idealD (fun o => prob unifSecret (fun skPrf => EvAdvHitsHmac skPrf o.1)) := by
        unfold prob; exact expect_swap unifSecret idealD _
      rw [hsw]
      have hlen1 : prob idealD (fun o => o.1.advQs.length ≤ Q) = 1 := by
        have h1 := runAdvRealHedged_advQs_len_le p seed skSeed Y_pub Y_sec wctr maxCtr
          (A (seed ++ pkRootY p Y_pub)) [] rejWots [] []
        simp only [List.length_nil, Nat.zero_add] at h1
        have hge : prob (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr
              (A (seed ++ pkRootY p Y_pub)) [] rejWots [] []) (fun st => st.advQs.length ≤ Q) ≤
            prob idealD (fun o => o.1.advQs.length ≤ Q) := by
          unfold idealD; rw [prob_bind]; unfold prob
          refine expect_le _ fun st => ?_
          by_cases hq : st.advQs.length ≤ Q
          · rw [ite_eq_left hq]
            have hfin1 : prob (.bind (finishVerify p seed (pkRootY p Y_pub)
                (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl)
                fun vr => .pure (st, vr)) (fun o => o.1.advQs.length ≤ Q) = 1 := by
              rw [prob_bind_pure]; unfold prob
              exact (expect_congr _ fun _ => ite_eq_left hq).trans (expect_const _ 1)
            unfold prob at hfin1; rw [hfin1]; exact le_refl 1
          · rw [ite_eq_right hq]; exact zero_le _
        rw [h1] at hge
        exact nnq_le_antisymm (prob_le_one _ _) hge
      refine expect_le_of_prob_one hlen1 (fun _ => prob_le_one _ _) fun o ho => ?_
      have hub := prob_exists_list_le unifSecret o.1.advQs (fun u skPrf => isHmacKeyed skPrf u)
        (ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) (fun u _ => prob_unifSecret_isHmacKeyed_le u)
      refine le_trans hub ?_
      rw [ofNat_mul_ofFrac_one_ds]
      exact ofFrac_le_ofFrac_ds (Nat.two_pow_pos 128) ho
    calc expect unifSecret _
        ≤ expect unifSecret (fun skPrf =>
            prob idealD (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = true) +
            prob idealD (fun o => EvAdvHitsHmac skPrf o.1) +
            ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257)) := by
          unfold unifSecret; simp only [expect_bind, expect_pure]
          exact expect_le _ fun N => hpt (be N.val 16) (be_length N.val 16)
      _ = prob idealD (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = true) +
            expect unifSecret (fun skPrf => prob idealD (fun o => EvAdvHitsHmac skPrf o.1)) +
            ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) := by
          simp only [expect_add, expect_const]
      _ ≤ _ := by
          rw [hwin_eq]
          exact add_le_add (add_le_add (le_refl _) hkey_le) (le_refl _)
  calc expect unifSecret (fun skSeed => expect (sampleMap (secDomainAdrs p)) fun Y_sec => _)
      ≤ expect unifSecret (fun skSeed => expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
          prob (.bind (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr
                (A (seed ++ pkRootY p Y_pub)) [] rejWots [] []) fun st =>
            .bind (finishVerify p seed (pkRootY p Y_pub)
                (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
            .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) +
          ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) +
          ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257)) :=
        expect_le unifSecret fun skSeed => expect_le (sampleMap (secDomainAdrs p)) fun Y_sec => hinner skSeed Y_sec
    _ = _ := by simp only [expect_add, expect_const, prob_bind]

/-- Black-box uniform-oracle reduction from `sufCmaGameUniformPubHmacHedged` to the base game
`sufCmaGameUniformPub` for adversaries that ask each `(ctx, msg)` at most once along every path. -/
theorem sufCmaGameUniformPubHmacHedged_le_uniformPub_of_distinctSign {p : Params} (hv : p.Valid)
    {seed : Bytes} (hseed : seed.length = 16)
    {maxWotsCtr : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (maxMsgCtr Q q : Nat)
    (A : Bytes → Adv Q q) (hdist : ∀ pk, (A pk).DistinctSign []) :
    prob (sufCmaGameUniformPubHmacHedged p seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      prob (sufCmaGameUniformPub p seed maxWotsCtr maxMsgCtr Q q A) (· = true) +
      ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) := by
  let B := ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257)
  let V : Option ((Adrs → Vector UInt8 32) × (Nat → Nat → Bytes → Bytes) × List (Bytes × Vector UInt8 32)) → Prop := fun
    | none => True
    | some (Y_pub, wctr, rejWots) => ValidPubTable p Y_pub wctr ∧ ValidRejWots p Y_pub wctr rejWots
  have hn0 : prob (samplePubWithWotsCtr p maxWotsCtr) (fun opt => ¬ V opt) = 0 :=
    prob_not_eq_zero (prob_samplePubWithWotsCtr_valid hv hmaxW)
  unfold sufCmaGameUniformPubHmacHedged sufCmaGameUniformPub
  rw [prob_bind, prob_bind, add_assoc]
  have hpt : ∀ opt,
      prob (match opt with
        | none => .pure false
        | some (Y_pub, wctr, rejWots) =>
          sufCmaGameRealHmacHedgedWithRej p seed Y_pub wctr rejWots maxMsgCtr Q q A) (· = true) ≤
      prob (match opt with
        | none => .pure false
        | some (Y_pub, wctr, rejWots) =>
          sufCmaGameRealMsgCtrWithRej p seed Y_pub wctr rejWots maxMsgCtr Q q A) (· = true) + B +
        @ite NNQ (¬ V opt) (Classical.propDecidable _) 1 0 := fun opt => by
    by_cases hvopt : V opt
    · rw [ite_eq_right (fun hn : ¬ V opt => hn hvopt), add_zero]
      cases opt with
      | none => exact le_add_right _ B
      | some triple =>
        rcases triple with ⟨Y_pub, wctr, rejWots⟩
        rw [← add_assoc]
        exact sufCmaGameRealHmacHedgedWithRej_le_of_distinctSign hseed hvopt.2 maxMsgCtr Q q A
          (hdist (seed ++ pkRootY p Y_pub))
    · rw [ite_eq_left hvopt]
      have h1 : (1 : NNQ) ≤
          prob (match opt with
            | none => .pure false
            | some (Y_pub, wctr, rejWots) =>
              sufCmaGameRealMsgCtrWithRej p seed Y_pub wctr rejWots maxMsgCtr Q q A) (· = true) + B + 1 := by
        have := add_le_add (zero_le (prob (match opt with
          | none => .pure false
          | some (Y_pub, wctr, rejWots) =>
            sufCmaGameRealMsgCtrWithRej p seed Y_pub wctr rejWots maxMsgCtr Q q A) (· = true) + B)) (le_refl (1 : NNQ))
        rwa [zero_add] at this
      exact le_trans (prob_le_one _ _) h1
  calc expect (samplePubWithWotsCtr p maxWotsCtr) _
      ≤ expect (samplePubWithWotsCtr p maxWotsCtr) (fun opt =>
          prob (match opt with
            | none => .pure false
            | some (Y_pub, wctr, rejWots) =>
              sufCmaGameRealMsgCtrWithRej p seed Y_pub wctr rejWots maxMsgCtr Q q A) (· = true) + B +
          @ite NNQ (¬ V opt) (Classical.propDecidable _) 1 0) :=
        expect_le _ hpt
    _ = expect (samplePubWithWotsCtr p maxWotsCtr) (fun opt =>
          prob (match opt with
            | none => .pure false
            | some (Y_pub, wctr, rejWots) =>
              sufCmaGameRealMsgCtrWithRej p seed Y_pub wctr rejWots maxMsgCtr Q q A) (· = true)) + B +
          prob (samplePubWithWotsCtr p maxWotsCtr) (fun opt => ¬ V opt) := by
        simp only [expect_add, expect_const]; rfl
    _ = _ := by rw [hn0, add_zero]; rfl

/-- **General uniform-oracle SUF-CMA bound with SPEC hedged HMAC-SHA-256 randomiser when each
`(ctx, msg)` is signed at most once**: matches the deterministic-mode bound
`(4·Q + 2·p.hashCalls) / 2^128 + q·(q − 1) / 2^257 + (Q + 1) · epsBin q p.h p.a p.k p.z`, with no
`q·Q / 2^128` or randomness-repetition term. -/
theorem rom_suf_cma_security_uniform_pub_hmac_hedged_distinctSign {p : Params} (hv : p.Valid)
    {seed : Bytes} (hseed : seed.length = 16)
    {maxWotsCtr maxMsgCtr : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (Q q : Nat) (A : Bytes → Adv Q q) (hdist : ∀ pk, (A pk).DistinctSign []) :
    prob (sufCmaGameUniformPubHmacHedged p seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (4 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z := by
  have h1 := sufCmaGameUniformPubHmacHedged_le_uniformPub_of_distinctSign hv hseed hmaxW maxMsgCtr Q q A hdist
  have h2 := rom_suf_cma_security_uniform_pub hv hseed hmaxW hmaxM Q q A
  refine le_trans h1 (le_trans (add_le_add (add_le_add h2 (le_refl _)) (le_refl _)) ?_)
  have hrearr : ∀ a b c d : NNQ, a + b + c + d = (a + c) + d + b := fun a b c d => by
    simp only [add_assoc]
    congr 1
    rw [add_comm b (c + d), add_assoc c d b]
  rw [hrearr, add_ofFrac_same]
  have hnum : 3 * Q + 2 * p.hashCalls + Q = 4 * Q + 2 * p.hashCalls := by omega
  rw [hnum]; exact le_refl _

/-- One-query replay wins the SPEC hedged HMAC-SHA-256 game with probability `0`. -/
theorem replayAdv_hmacHedged_loses {p : Params} (hv : p.Valid) {seed : Bytes} (hseed : seed.length = 16)
    {maxWotsCtr : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (maxMsgCtr : Nat) (ctx msg : Bytes) :
    prob (sufCmaGameUniformPubHmacHedged p seed maxWotsCtr maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
      (· = true) = 0 := by
  have hle := sufCmaGameUniformPubHmacHedged_le_uniformPub_of_distinctSign hv hseed hmaxW maxMsgCtr 0 1
    (fun _ => replayAdv ctx msg) (fun _ => replayAdv_distinctSign ctx msg)
  rw [replayAdv_uniformPub_loses hv hseed hmaxW maxMsgCtr ctx msg] at hle
  have hzero : ∀ (d : Nat) (hd : 0 < d), ofFrac 0 d hd = 0 := fun d hd => by
    change ofFrac 0 d hd = ofFrac 0 1 (by decide)
    rw [NNQ.eq_iff, Nat.zero_mul, Nat.zero_mul]
  have hz1 : ofFrac 0 (2 ^ 128) (Nat.two_pow_pos 128) = 0 := hzero _ _
  have hz2 : ofFrac (1 * (1 - 1)) (2 ^ 257) (Nat.two_pow_pos 257) = 0 := hzero _ _
  rw [hz1, hz2, add_zero, add_zero] at hle
  exact nnq_le_antisymm hle (zero_le _)

/-- **`B_SLH_DSA_128` hedged HMAC-SHA-256 randomiser bound when each `(ctx, msg)` is signed at
most once** (`q ≤ 2^34`, `maxWotsCtr, maxMsgCtr ≤ 2^32`):
`Pr[win] ≤ (17·Q + 3441) / 2^130 + q·(q − 1) / 2^257`. -/
theorem B_SLH_DSA_128_suf_cma_uniform_pub_hmac_hedged_distinctSign_tight {seed : Bytes}
    (hseed : seed.length = 16) {maxWotsCtr maxMsgCtr Q q : Nat}
    (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (hq : q ≤ 2 ^ 34) (A : Bytes → Adv Q q) (hdist : ∀ pk, (A pk).DistinctSign []) :
    prob (sufCmaGameUniformPubHmacHedged B_SLH_DSA_128 seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (17 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) +
      ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) := by
  have hv : B_SLH_DSA_128.Valid := (Params.valid_iff B_SLH_DSA_128).mp (by decide)
  refine le_trans (rom_suf_cma_security_uniform_pub_hmac_hedged_distinctSign hv hseed hmaxW hmaxM Q q A hdist) ?_
  have hcap := B_SLH_DSA_128_fors_cap hq
  refine le_trans (add_le_add (le_refl _) (mul_le_mul_left _ hcap)) ?_
  have hc : B_SLH_DSA_128.hashCalls = 430 := by decide
  rw [hc]
  have hleft : ofFrac (4 * Q + 2 * 430) (2 ^ 128) (Nat.two_pow_pos 128) =
      ofFrac (16 * Q + 3440) (2 ^ 130) (Nat.two_pow_pos 130) := by
    rw [ofFrac_scale_pow2_hmac (k := 2) (b := 130) (by decide)]
    have hnum : 2 ^ 2 * (4 * Q + 2 * 430) = 16 * Q + 3440 := by omega
    rw [hnum]
  have hmul : ofNat (Q + 1) * ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) =
      ofFrac (Q + 1) (2 ^ 130) (Nat.two_pow_pos 130) := by
    change ofFrac (Q + 1) 1 (by decide) * ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) = _
    rw [mul_ofFrac, NNQ.eq_iff]; simp
  rw [hleft, hmul]
  have hrearr : ∀ a b c : NNQ, a + b + c = (a + c) + b := fun a b c => by
    rw [add_assoc, add_comm b c, ← add_assoc]
  rw [hrearr, add_ofFrac_same]
  have hnum : 16 * Q + 3440 + (Q + 1) = 17 * Q + 3441 := by omega
  rw [hnum]; exact le_refl _

end Security
end BSlhDsa128
