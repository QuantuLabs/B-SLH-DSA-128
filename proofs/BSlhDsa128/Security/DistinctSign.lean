import BSlhDsa128.Security.HmacRandomiser

/-! # Hedged signing security when each `(ctx, msg)` is signed at most once

Defines the adaptive adversary class `Adv.DistinctSign` in which no `(ctx, msg)` pair is queried of
the signing oracle twice along any path of the query tree, proves that the ideal no-cache hedged
game equals the base cached game on this class, and establishes non-vacuity. -/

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

end Security
end BSlhDsa128
