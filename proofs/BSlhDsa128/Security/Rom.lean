import BSlhDsa128.Security.HonestY

/-! # Strong unforgeability (SUF-CMA) of B-SLH-DSA-128 in a fixed-table game

Formalizes an adaptive SUF-CMA adversary `Adv Q q` making at most `Q` hash oracle queries and at most
`q` deterministic signing queries against B-SLH-DSA-128 (`BSlhDsa128.verify`, `BSlhDsa128.sign`, `BSlhDsa128.pkRoot`) in the game
`sufCmaGame`. Its oracle is not a random oracle at the honest public inputs (`PK.seed′`, WOTS public keys,
tree and FORS nodes, WOTS+C digests, hence `PK.root`): there its values are a table `Y_pub` fixed before
the adversary, and the bounds hold for every `Y_pub` with `ValidPubTable`. Its values at the secret inputs
are uniform, and every other input is sampled lazily. The signer programs pre-sampled digests with the
zero bits at counter 0. The random-oracle statement, with uniform public values and the real counter
searches, is `rom_suf_cma_security_uniform_pub` (`BSlhDsa128.Security.UniformOracle`).

Main results:
- `rom_suf_cma_security`:
  `prob (sufCmaGame p seed Y_pub wctr Q q A) (· = true) ≤`
  `  ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) _ + ofNat (Q + 1) * epsBin q p.h p.a p.k p.z`
- `rom_suf_cma_security_touchard`:
  `prob (sufCmaGame p seed Y_pub wctr Q q A) (· = true) ≤`
  `  ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) _ + ofNat (Q + 1) * epsTouchard q p.h p.a p.k p.z`

Each of the four events is bounded directly in pure Lean 4 core:
1. `BadR` (a fresh signing randomizer `R_s` hits a prior adversary hash query on that `(ctx, msg)`):
   `≤ Q / 2^128` via a potential function over remaining unsigned hash queries (`BSlhDsa128.msgInput_inj`);
2. `BadSecret` (Identical-Until-Bad coupling between the real game and the decoupled ideal game,
   subsuming both `WotsPreimage` and `ForsPreimage`): `≤ (Q + p.hashCalls) / 2^128` via
   `sampleMap_split`, `expect_swap`, and `prob_hidden_hit_le`;
3. `TargetCollision` (Event (a) of `BSlhDsa128.Security.suf_cma_extraction`): `≤ (Q + p.hashCalls) / 2^128`
   via `tweakInput_inDomain_inj` and `prob_unifDigestVec_trunc_le`;
4. `ForsSubsetHit` (Event (d) of `BSlhDsa128.Security.suf_cma_extraction`): `≤ (Q + 1) * epsBin q p.h p.a p.k p.z`
   via `prob_unifDigestVec_digestHit` and `expect_unifValidDigests_fixedProb`. -/

namespace BSlhDsa128
namespace Security

open NNQ Dist

/-! ## Association-list, `find?`, and lazy verification helpers -/

theorem lookupAssoc_cons_eq (u : Bytes) (v : Vector UInt8 32) (xs : List (Bytes × Vector UInt8 32)) :
    lookupAssoc ((u, v) :: xs) u = some v := by
  simp [lookupAssoc]

theorem lookupAssoc_cons_ne {u u' : Bytes} (hne : u' ≠ u) (v : Vector UInt8 32)
    (xs : List (Bytes × Vector UInt8 32)) :
    lookupAssoc ((u', v) :: xs) u = lookupAssoc xs u := by
  simp [lookupAssoc, beq_false_of_ne hne]

theorem lookupAssoc_eq_some_mem {xs : List (Bytes × Vector UInt8 32)} {u : Bytes} {v : Vector UInt8 32}
    (h : lookupAssoc xs u = some v) : (u, v) ∈ xs := by
  unfold lookupAssoc at h
  cases hf : xs.find? (fun kv => kv.1 == u) with
  | none => rw [hf] at h; cases h
  | some kv =>
    rw [hf] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [beq_iff_eq] at hpred
    cases kv with
    | mk k w =>
      simp only [Option.some.injEq] at h
      subst h hpred
      exact hmem

theorem lookupAssoc_eq_none_iff {xs : List (Bytes × Vector UInt8 32)} {u : Bytes} :
    lookupAssoc xs u = none ↔ ∀ kv ∈ xs, kv.1 ≠ u := by
  unfold lookupAssoc
  cases hf : xs.find? (fun kv => kv.1 == u) with
  | none =>
    simp only [true_iff]
    intro kv hmem heq
    have h1 := List.find?_eq_none.mp hf kv hmem
    simp [heq] at h1
  | some kv =>
    simp only [Option.some_ne_none, false_iff]
    intro hall
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [beq_iff_eq] at hpred
    exact hall kv hmem hpred

theorem lookupAssoc_append_left {xs ys : List (Bytes × Vector UInt8 32)} {u : Bytes}
    {v : Vector UInt8 32} (h : lookupAssoc xs u = some v) :
    lookupAssoc (xs ++ ys) u = some v := by
  unfold lookupAssoc at h ⊢
  cases hf : xs.find? (fun kv => kv.1 == u) with
  | none => rw [hf] at h; cases h
  | some kv =>
    rw [hf] at h
    rw [List.find?_append, hf]
    simpa using h

theorem lookupAssoc_append_right {xs ys : List (Bytes × Vector UInt8 32)} {u : Bytes}
    (h : lookupAssoc xs u = none) :
    lookupAssoc (xs ++ ys) u = lookupAssoc ys u := by
  unfold lookupAssoc at h ⊢
  cases hf : xs.find? (fun kv => kv.1 == u) with
  | none =>
    rw [List.find?_append, hf]
    rfl
  | some kv => rw [hf] at h; cases h

theorem lookupAssoc_of_nodup_mem {xs : List (Bytes × Vector UInt8 32)}
    (hnd : (xs.map Prod.fst).Nodup) {u : Bytes} {v : Vector UInt8 32} (hmem : (u, v) ∈ xs) :
    lookupAssoc xs u = some v := by
  induction xs with
  | nil => simp at hmem
  | cons kv xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact lookupAssoc_cons_eq u v xs
    · have hne : kv.1 ≠ u := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hrest)
      rw [lookupAssoc_cons_ne hne kv.2 xs]
      exact ih hnd.2 hrest

private theorem nodup_map_of_inj {α β : Type} {f : α → β} {xs : List α}
    (hnd : xs.Nodup) (hinj : ∀ a b, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.nodup_cons, List.map_cons] at hnd ⊢
    refine ⟨fun hmem => ?_, ih hnd.2⟩
    rw [List.mem_map] at hmem
    obtain ⟨y, hy, heq⟩ := hmem
    exact hnd.1 (hinj y x heq ▸ hy)

/-- Combined optional lookup: deterministic pre-table `detLookup` followed by lazy table `tbl`. -/
def totalLookup (detLookup : Bytes → Option (Vector UInt8 32))
    (tbl : List (Bytes × Vector UInt8 32)) (u : Bytes) : Option (Vector UInt8 32) :=
  match detLookup u with
  | some v => some v
  | none => lookupAssoc tbl u

/-- Total `HashModel` extending `totalLookup detLookup tbl` with `defaultVec32`. -/
abbrev tmpHashModel (detLookup : Bytes → Option (Vector UInt8 32))
    (tbl : List (Bytes × Vector UInt8 32)) : HashModel :=
  ⟨fun u => (totalLookup detLookup tbl u).getD defaultVec32⟩

private theorem find?_eq_some_first {α : Type} {xs : List α} {P : α → Bool} {u : α}
    (hf : xs.find? P = some u) :
    ∃ idx < xs.length, xs[idx]? = some u ∧ P u = true ∧
      ∀ i < idx, ∀ w, xs[i]? = some w → P w = false := by
  induction xs with
  | nil => simp at hf
  | cons x xs ih =>
    simp only [List.find?_cons] at hf
    cases hpx : P x with
    | true =>
      simp only [hpx, Option.some.injEq] at hf
      subst hf
      exact ⟨0, Nat.zero_lt_succ _, rfl, hpx, fun _ hi => absurd hi (by omega)⟩
    | false =>
      simp only [hpx] at hf
      obtain ⟨idx, hlen, hget, hpu, hprev⟩ := ih hf
      refine ⟨idx + 1, Nat.succ_lt_succ hlen, hget, hpu, fun i hi w hw => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hw
        subst hw; exact hpx
      | succ i =>
        exact hprev i (Nat.lt_of_succ_lt_succ hi) w hw

private theorem find?_eq_some_of_prefix {α : Type} {ys : List α} {P : α → Bool} {u : α} :
    ∀ {idx : Nat}, ys[idx]? = some u → P u = true →
      (∀ i < idx, ∀ w, ys[i]? = some w → P w = false) →
      ys.find? P = some u := by
  induction ys with
  | nil => intro idx hget; simp at hget
  | cons y ys ih =>
    intro idx hget hpu hprev
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp [hpu]
    | succ idx =>
      have hpy : P y = false := hprev 0 (Nat.zero_lt_succ idx) y rfl
      simp only [List.find?_cons, hpy]
      exact ih hget hpu fun i hi w hw => hprev (i + 1) (Nat.succ_lt_succ hi) w hw

/-- Lazy random-oracle evaluation of `BSlhDsa128.verifyT`, making at most `fuel` fresh `unifDigestVec` draws
for unqueried inputs in `(verifyT ...).log`. -/
def evalVerify (p : Params) (pk ctx msg sig : Bytes)
    (detLookup : Bytes → Option (Vector UInt8 32)) :
    Nat → List (Bytes × Vector UInt8 32) →
    Dist (Bool × List (Bytes × Vector UInt8 32) × List Bytes)
  | 0, tbl =>
    let res := @verifyT (tmpHashModel detLookup tbl) p pk ctx msg sig
    .pure (res.val, tbl, res.log)
  | fuel + 1, tbl =>
    let res := @verifyT (tmpHashModel detLookup tbl) p pk ctx msg sig
    match res.log.find? (fun u => (totalLookup detLookup tbl u).isNone) with
    | none => .pure (res.val, tbl, res.log)
    | some u =>
      .bind unifDigestVec fun v =>
      evalVerify p pk ctx msg sig detLookup fuel ((u, v) :: tbl)

/-- Validity guard of `BSlhDsa128.verifyT`. -/
def verifyGuard (p : Params) (pk ctx sig : Bytes) : Bool :=
  p.valid && pk.length == 32 && ctx.length ≤ 255 && sig.length == p.sigLen

/-- Outcome of the verification phase (`finishVerify`). -/
structure VerifyOutcome where
  ok : Bool
  tblFinal : List (Bytes × Vector UInt8 32)
  tblPre : List (Bytes × Vector UInt8 32)
  logV : List Bytes

/-- Complete verification phase: checks `verifyGuard`, reads the step-0 derived seed
`PK.seed′ = Trunc16(H(PK.seed ∥ ADRS(9) ∥ ENC))`, lazily evaluates the Type-6 message digest
input `u0` once (recording `tblPre`, which holds at most `Q + 1` fresh draws), and then runs
`evalVerify` with fuel `p.hashCalls − 2`. -/
def finishVerify (p : Params) (seed root : Bytes)
    (detLookup : Bytes → Option (Vector UInt8 32))
    (ctx msg sig : Bytes) (tbl : List (Bytes × Vector UInt8 32)) : Dist VerifyOutcome :=
  let pk := seed ++ root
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
    .pure ⟨false, tbl, tbl, []⟩

theorem hashCalls_ge_two {p : Params} (hv : p.Valid) : 2 ≤ p.hashCalls := by
  have hne : p.trees ≠ [] := fun e => by
    have := hv.d_pos; rw [← hv.trees_length, e] at this; simp at this
  have hE := layersCalls_eq p p.trees hne hv.trees_ok
  rw [hv.trees_length] at hE
  simp only [Params.hashCalls]
  have := hv.d_pos
  omega

theorem hashCalls_pos {p : Params} (hv : p.Valid) : 1 ≤ p.hashCalls :=
  Nat.le_trans (by decide) (hashCalls_ge_two hv)

theorem verifyT_log_head0 {p : Params} {seed root ctx msg sig : Bytes}
    (hs : seed.length = 16)
    (hg : verifyGuard p (seed ++ root) ctx sig = true) (H : HashModel) :
    (@verifyT H p (seed ++ root) ctx msg sig).log[0]? = some (bindInput p seed) := by
  simp only [verifyGuard, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨hval, hpk⟩, hctx⟩, hsig⟩ := hg
  have hcond : p.valid = true ∧ (seed ++ root).length = 32 ∧ ctx.length ≤ 255 ∧ sig.length = p.sigLen :=
    ⟨hval, hpk, hctx, hsig⟩
  unfold verifyT
  rw [ite_eq_left hcond, List.take_left' hs, List.drop_left' hs]
  simp only [Traced.log_bind, boundSeedT_val, boundSeedT_log, hash_log]
  split <;> simp

theorem verifyT_log_head1 {p : Params} {seed root ctx msg sig : Bytes}
    (hs : seed.length = 16)
    (hg : verifyGuard p (seed ++ root) ctx sig = true) (H : HashModel) :
    (@verifyT H p (seed ++ root) ctx msg sig).log[1]? =
      some (msgInput (@boundSeed H p seed) root (parse p sig).r ctx msg (parse p sig).ctr) := by
  simp only [verifyGuard, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨hval, hpk⟩, hctx⟩, hsig⟩ := hg
  have hcond : p.valid = true ∧ (seed ++ root).length = 32 ∧ ctx.length ≤ 255 ∧ sig.length = p.sigLen :=
    ⟨hval, hpk, hctx, hsig⟩
  unfold verifyT
  rw [ite_eq_left hcond, List.take_left' hs, List.drop_left' hs]
  simp only [Traced.log_bind, boundSeedT_val, boundSeedT_log, hash_log]
  split <;> simp

theorem nnq_le_antisymm {a b : NNQ} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  refine Quotient.inductionOn₂ a b (fun x y h1 h2 => ?_) h1 h2
  have h1' : x.num * y.den ≤ y.num * x.den := h1.val
  have h2' : y.num * x.den ≤ x.num * y.den := h2.val
  apply Quotient.sound
  change x.num * y.den = y.num * x.den
  omega

theorem prob_eq_one_imp {α : Type} {d : Dist α} {P Q : α → Prop}
    (hP : prob d P = 1) (himp : ∀ a, P a → Q a) : prob d Q = 1 :=
  nnq_le_antisymm (prob_le_one d Q) (hP ▸ prob_mono d himp)

theorem prob_not_eq_zero {α : Type} {d : Dist α} {P : α → Prop}
    (hP : prob d P = 1) : prob d (fun a => ¬ P a) = 0 := by
  have hadd : prob d P + prob d (fun a => ¬ P a) = 1 := by
    calc prob d P + prob d (fun a => ¬ P a)
        = expect d (fun a => @ite NNQ (P a) (Classical.propDecidable _) 1 0 +
            @ite NNQ (¬ P a) (Classical.propDecidable _) 1 0) := (expect_add d _ _).symm
      _ = expect d (fun _ => 1) := expect_congr d fun a => by
            by_cases hp : P a
            · rw [ite_eq_left hp, ite_eq_right (fun h : ¬ P a => h hp), add_zero]
            · rw [ite_eq_right hp, ite_eq_left hp, zero_add]
      _ = 1 := expect_const d 1
  rw [hP] at hadd
  refine Quotient.inductionOn (prob d fun a => ¬ P a) (fun x hadd => ?_) hadd
  change ofFrac (1 * x.den + x.num * 1) (1 * x.den) _ = ofFrac 1 1 _ at hadd
  rw [eq_iff] at hadd
  change ofFrac x.num x.den x.den_pos = ofFrac 0 1 (by decide)
  rw [eq_iff]
  omega

theorem prob_and_of_prob_one {α : Type} {d : Dist α} {P Q : α → Prop}
    (hP : prob d P = 1) : prob d Q = prob d (fun a => P a ∧ Q a) := by
  have h1 : prob d (fun a => P a ∧ Q a) ≤ prob d Q := prob_mono d fun _ h => h.2
  have h2 : prob d Q ≤ prob d (fun a => P a ∧ Q a) := by
    have hnot : prob d (fun a => ¬ P a) = 0 := prob_not_eq_zero hP
    have hsub : prob d Q ≤ prob d (fun a => (P a ∧ Q a) ∨ ¬ P a) :=
      prob_mono d fun a hq => by
        by_cases hp : P a
        · exact Or.inl ⟨hp, hq⟩
        · exact Or.inr hp
    calc prob d Q
        ≤ prob d (fun a => (P a ∧ Q a) ∨ ¬ P a) := hsub
      _ ≤ prob d (fun a => P a ∧ Q a) + prob d (fun a => ¬ P a) := prob_or_le d _ _
      _ = prob d (fun a => P a ∧ Q a) := by rw [hnot, add_zero]
  exact nnq_le_antisymm h2 h1

/-- Soundness invariant of `evalVerify`. -/
theorem evalVerify_invariant (p : Params) (pk ctx msg sig : Bytes)
    (detLookup : Bytes → Option (Vector UInt8 32)) :
    ∀ (fuel n : Nat) (tbl : List (Bytes × Vector UInt8 32)),
      p.hashCalls ≤ n + fuel →
      (∀ i < n, ∀ u, (@verifyT (tmpHashModel detLookup tbl) p pk ctx msg sig).log[i]? = some u →
        (totalLookup detLookup tbl u).isSome = true) →
      ∀ (P : Bool × List (Bytes × Vector UInt8 32) × List Bytes → Prop),
        (∀ ok tblF logV,
          (∀ u ∈ logV, (totalLookup detLookup tblF u).isSome = true) →
          (∀ u v, totalLookup detLookup tbl u = some v → totalLookup detLookup tblF u = some v) →
          (∀ kv ∈ tblF, kv ∈ tbl ∨ (kv.1 ∈ logV ∧ (detLookup kv.1).isNone = true)) →
          tblF.length ≤ tbl.length + fuel →
          @verifyT (tmpHashModel detLookup tblF) p pk ctx msg sig = ⟨ok, logV⟩ →
          P (ok, tblF, logV)) →
        prob (evalVerify p pk ctx msg sig detLookup fuel tbl) P = 1
  | 0, n, tbl, hle, hpref, P, hP => by
    simp only [evalVerify, prob_pure]
    have hres_len := @verifyT_log_length_le (tmpHashModel detLookup tbl) p pk ctx msg sig
    have hall : ∀ u ∈ (@verifyT (tmpHashModel detLookup tbl) p pk ctx msg sig).log,
        (totalLookup detLookup tbl u).isSome = true := by
      intro u hu
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hu
      exact hpref i (by omega) u (by rw [List.getElem?_eq_getElem hi, hget])
    have hp := hP _ _ _ hall (fun _ _ h => h) (fun _ h => Or.inl h) (Nat.le_refl _) rfl
    exact ite_eq_left hp
  | fuel + 1, n, tbl, hle, hpref, P, hP => by
    simp only [evalVerify]
    cases hf : (@verifyT (tmpHashModel detLookup tbl) p pk ctx msg sig).log.find?
        (fun u => (totalLookup detLookup tbl u).isNone) with
    | none =>
      simp only [prob_pure]
      have hall : ∀ u ∈ (@verifyT (tmpHashModel detLookup tbl) p pk ctx msg sig).log,
          (totalLookup detLookup tbl u).isSome = true := by
        intro u hu
        have h1 := List.find?_eq_none.mp hf u hu
        cases ht : totalLookup detLookup tbl u with
        | none => simp [ht] at h1
        | some _ => rfl
      have hp := hP _ _ _ hall (fun _ _ h => h) (fun _ h => Or.inl h) (by omega) rfl
      exact ite_eq_left hp
    | some u0 =>
      obtain ⟨idx0, hidx_lt, hget0, hnone0, hprev0⟩ := find?_eq_some_first hf
      have hnone0' : totalLookup detLookup tbl u0 = none := by
        cases ht : totalLookup detLookup tbl u0 with
        | none => rfl | some _ => simp [ht] at hnone0
      have hdet0 : detLookup u0 = none := by
        unfold totalLookup at hnone0'
        cases hd : detLookup u0 with
        | none => rfl | some _ => rw [hd] at hnone0'; cases hnone0'
      have hn_le : n ≤ idx0 := by
        by_cases hlt : idx0 < n
        · have hs := hpref idx0 hlt u0 hget0; rw [hnone0'] at hs; simp at hs
        · omega
      simp only [prob_bind]
      rw [← expect_const unifDigestVec 1]
      refine expect_congr unifDigestVec fun v => ?_
      have hext1 : ∀ u w, totalLookup detLookup tbl u = some w →
          totalLookup detLookup ((u0, v) :: tbl) u = some w := by
        intro u w hu
        unfold totalLookup at hu ⊢
        cases hd : detLookup u with
        | some x => rw [hd] at hu; exact hu
        | none =>
          rw [hd] at hu
          have hne : u0 ≠ u := fun heq => by
            subst heq; unfold totalLookup at hnone0'; rw [hdet0, hu] at hnone0'; cases hnone0'
          rw [lookupAssoc_cons_ne hne v tbl]; exact hu
      have htake_eq : (@verifyT (tmpHashModel detLookup tbl) p pk ctx msg sig).log.take (idx0 + 1) =
          (@verifyT (tmpHashModel detLookup ((u0, v) :: tbl)) p pk ctx msg sig).log.take (idx0 + 1) := by
        have hstep := (verifyT_deterministicTrace p pk ctx msg sig).step
          (tmpHashModel detLookup tbl) (tmpHashModel detLookup ((u0, v) :: tbl)) idx0 (by
            intro i hi w hw
            have his := hprev0 i hi w hw
            cases htw : totalLookup detLookup tbl w with
            | none => simp [htw] at his
            | some val =>
              change (totalLookup detLookup tbl w).getD defaultVec32 =
                (totalLookup detLookup ((u0, v) :: tbl) w).getD defaultVec32
              rw [htw, hext1 w val htw])
        rwa [ite_eq_right (by omega)] at hstep
      have hpref' : ∀ i < idx0 + 1, ∀ w,
          (@verifyT (tmpHashModel detLookup ((u0, v) :: tbl)) p pk ctx msg sig).log[i]? = some w →
          (totalLookup detLookup ((u0, v) :: tbl) w).isSome = true := by
        intro i hi w hw
        have hw_take : ((@verifyT (tmpHashModel detLookup ((u0, v) :: tbl)) p pk ctx msg sig).log.take (idx0 + 1))[i]? = some w := by
          rw [List.getElem?_take_of_lt hi, hw]
        rw [← htake_eq, List.getElem?_take_of_lt hi] at hw_take
        by_cases heq : i = idx0
        · subst heq
          rw [hget0, Option.some.injEq] at hw_take
          subst hw_take
          simp [totalLookup, hdet0, lookupAssoc_cons_eq]
        · have his := hprev0 i (by omega) w hw_take
          cases htw : totalLookup detLookup tbl w with
          | none => simp [htw] at his
          | some val => rw [hext1 w val htw]; rfl
      exact evalVerify_invariant p pk ctx msg sig detLookup fuel (idx0 + 1) ((u0, v) :: tbl)
        (by omega) hpref' P (fun ok tblF logV hall hext hmem hlen hvT => by
          refine hP ok tblF logV hall (fun u w hu => hext u w (hext1 u w hu)) ?_
            (by simp only [List.length_cons] at hlen; omega) hvT
          intro kv hkv
          rcases hmem kv hkv with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | hrest
            · right
              have htakeF : (@verifyT (tmpHashModel detLookup ((u0, v) :: tbl)) p pk ctx msg sig).log.take (idx0 + 1) =
                  logV.take (idx0 + 1) := by
                have hstep := (verifyT_deterministicTrace p pk ctx msg sig).step
                  (tmpHashModel detLookup ((u0, v) :: tbl)) (tmpHashModel detLookup tblF) (idx0 + 1) (by
                    intro i hi w hw
                    have his := hpref' i hi w hw
                    cases htw : totalLookup detLookup ((u0, v) :: tbl) w with
                    | none => simp [htw] at his
                    | some val =>
                      change (totalLookup detLookup ((u0, v) :: tbl) w).getD defaultVec32 =
                        (totalLookup detLookup tblF w).getD defaultVec32
                      rw [htw, hext w val htw])
                by_cases hlen' : (@verifyT (tmpHashModel detLookup ((u0, v) :: tbl)) p pk ctx msg sig).log.length ≤ idx0 + 1
                · rw [ite_eq_left hlen'] at hstep
                  rw [hvT] at hstep
                  rw [congrArg Traced.log hstep]
                · rw [ite_eq_right hlen', hvT] at hstep
                  have hl := congrArg (List.take (idx0 + 1)) hstep
                  simpa [List.take_take, Nat.min_eq_left (Nat.le_succ _)] using hl
              have hu0_in : (logV.take (idx0 + 1))[idx0]? = some u0 := by
                rw [← htakeF, ← htake_eq, List.getElem?_take_of_lt (Nat.lt_succ_self idx0), hget0]
              have hu0_log : logV[idx0]? = some u0 := by
                rwa [List.getElem?_take_of_lt (Nat.lt_succ_self idx0)] at hu0_in
              exact ⟨List.mem_of_getElem? hu0_log, by simp [hdet0]⟩
            · exact Or.inl hrest
          · exact Or.inr h2)

/-- Public soundness theorem for `evalVerify`: with probability 1, lazy verification finishes
with a table `tblF` extending `tbl` that answers every hash input in `logV`, and the returned
boolean and trace `(ok, logV)` equal `@BSlhDsa128.verifyT (tmpHashModel detLookup tblF) p pk ctx msg sig`
(and therefore equal `BSlhDsa128.verifyT` under every `HashModel` extending `totalLookup detLookup tblF`). -/
theorem evalVerify_sound (p : Params) (pk ctx msg sig : Bytes)
    (detLookup : Bytes → Option (Vector UInt8 32))
    (fuel n : Nat) (tbl : List (Bytes × Vector UInt8 32))
    (hle : p.hashCalls ≤ n + fuel)
    (hpref : ∀ i < n, ∀ u,
      (@verifyT (tmpHashModel detLookup tbl) p pk ctx msg sig).log[i]? = some u →
      (totalLookup detLookup tbl u).isSome = true) :
    prob (evalVerify p pk ctx msg sig detLookup fuel tbl)
      (fun r =>
        (∀ u ∈ r.2.2, (totalLookup detLookup r.2.1 u).isSome = true) ∧
        (∀ u v, totalLookup detLookup tbl u = some v → totalLookup detLookup r.2.1 u = some v) ∧
        @verifyT (tmpHashModel detLookup r.2.1) p pk ctx msg sig = ⟨r.1, r.2.2⟩) = 1 :=
  evalVerify_invariant p pk ctx msg sig detLookup fuel n tbl hle hpref _
    fun _ _ _ hall hext _ _ hvT => ⟨hall, hext, hvT⟩

/-! ## Adaptive SUF-CMA adversary, real game, and decoupled ideal game -/

/-- Adaptive SUF-CMA adversary making at most `Q` hash oracle queries and at most `q` signing
queries, returning `(ctx*, msg*, sig*)`. -/
inductive Adv : Nat → Nat → Type where
  | output {Q q : Nat} (ctx msg sig : Bytes) : Adv Q q
  | hashQuery {Q q : Nat} (u : Bytes) (k : Vector UInt8 32 → Adv Q q) : Adv (Q + 1) q
  | signQuery {Q q : Nat} (ctx msg : Bytes) (k : Option SigParts → Adv Q q) : Adv Q (q + 1)

/-- One signing entry recorded by the signing oracle (record, returned signature parts, digest). -/
structure SignedEntry where
  record : SignRecord
  parts : SigParts
  digest : Vector UInt8 32

/-- Execution state threaded through adversary interaction. -/
structure GameState where
  ctx : Bytes
  msg : Bytes
  sig : Bytes
  entries : List SignedEntry
  signed : List (Bytes × Vector UInt8 32)
  remDs : List (Vector UInt8 32)
  tbl : List (Bytes × Vector UInt8 32)
  advQs : List Bytes
  badR : Bool

/-- Deterministic signing cache lookup on `(ctx, msg)`. -/
def lookupEntry (entries : List SignedEntry) (ctx msg : Bytes) : Option SignedEntry :=
  entries.find? (fun e => e.record.ctx == ctx && e.record.msg == msg)

/-- Lookup `u` among exposed honest key-determined inputs (depends ONLY on `(Y_pub, Y_exp, Ds)`). -/
def lookupExposed (p : Params) (seed : Bytes) (Y_pub Y_exp : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (Ds : List (Vector UInt8 32)) (u : Bytes) :
    Option (Vector UInt8 32) :=
  match ((keyDomainAdrs p).filter (isExposedAdrs p Y_pub Ds)).find?
      (fun a => decide (u = honestInputY p seed [] Y_pub Y_exp wctr a)) with
  | some a => some (combineY Y_pub Y_exp a)
  | none => none

/-- Deterministic pre-table lookup for the real game (`lookupHonest` then `signed`). -/
def detReal (p : Params) (seed skSeed : Bytes) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (signed : List (Bytes × Vector UInt8 32)) (x : Bytes) :
    Option (Vector UInt8 32) :=
  match lookupHonest p seed skSeed Y_pub Y_sec wctr x with
  | some v => some v
  | none => lookupAssoc signed x

/-- Deterministic pre-table lookup for the decoupled ideal game (`lookupExposed` then `signed`). -/
def detIdeal (p : Params) (seed : Bytes) (Y_pub Y_exp : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (Ds : List (Vector UInt8 32))
    (signed : List (Bytes × Vector UInt8 32)) (x : Bytes) : Option (Vector UInt8 32) :=
  match lookupExposed p seed Y_pub Y_exp wctr Ds x with
  | some v => some v
  | none => lookupAssoc signed x

/-- Real execution of adversary `A` in the fixed-table game: answers hash queries with `lookupHonest`
(the tables `Y_pub` and `Y_sec`), `signed`, and lazily sampled `tbl`; answers deterministic signing
queries with fresh uniform `R_s` and the next valid signing digest from `remDs` (if `R_s` collides with
an earlier hash query, it keeps the value in `tbl` and refuses when that value lacks the zero bits). -/
def runAdvReal (p : Params) (seed skSeed : Bytes) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) :
    ∀ {Q q : Nat}, Adv Q q →
      List SignedEntry → List (Bytes × Vector UInt8 32) → List (Vector UInt8 32) →
      List (Bytes × Vector UInt8 32) → List Bytes → Bool → Dist GameState
  | _, _, .output ctx msg sig, entries, signed, remDs, tbl, advQs, badR =>
    .pure ⟨ctx, msg, sig, entries, signed, remDs, tbl, advQs, badR⟩
  | _, _, .hashQuery u k, entries, signed, remDs, tbl, advQs, badR =>
    match totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl u with
    | some v => runAdvReal p seed skSeed Y_pub Y_sec wctr (k v) entries signed remDs tbl (u :: advQs) badR
    | none =>
      .bind unifDigestVec fun v =>
      runAdvReal p seed skSeed Y_pub Y_sec wctr (k v) entries signed remDs ((u, v) :: tbl) (u :: advQs) badR
  | _, _, .signQuery ctx msg k, entries, signed, remDs, tbl, advQs, badR =>
    if ctx.length ≤ 255 then
      match lookupEntry entries ctx msg with
      | some e =>
        runAdvReal p seed skSeed Y_pub Y_sec wctr (k (some e.parts)) entries signed remDs tbl advQs badR
      | none =>
        match remDs with
        | [] => runAdvReal p seed skSeed Y_pub Y_sec wctr (k none) entries signed [] tbl advQs badR
        | d :: rest =>
          .bind unifSecret fun r =>
          let ctr := be 0 4
          let u := msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg ctr
          match lookupAssoc tbl u with
          | some v =>
            if zeroOK p v.toList then
              let parts := signY p Y_pub Y_sec wctr r ctr v.toList
              let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
              runAdvReal p seed skSeed Y_pub Y_sec wctr (k (some parts))
                (entry :: entries) signed rest tbl advQs true
            else
              runAdvReal p seed skSeed Y_pub Y_sec wctr (k none) entries signed rest tbl advQs true
          | none =>
            let parts := signY p Y_pub Y_sec wctr r ctr d.toList
            let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, d⟩
            runAdvReal p seed skSeed Y_pub Y_sec wctr (k (some parts))
              (entry :: entries) ((u, d) :: signed) rest tbl advQs badR
    else
      runAdvReal p seed skSeed Y_pub Y_sec wctr (k none) entries signed remDs tbl advQs badR

/-- Decoupled ideal execution of adversary `A`: depends ONLY on `(Y_pub, Y_exp, Ds)` (never reads
`skSeed` or `Y_hid`). -/
def runAdvIdeal (p : Params) (seed : Bytes) (Y_pub Y_exp : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (Ds : List (Vector UInt8 32)) :
    ∀ {Q q : Nat}, Adv Q q →
      List SignedEntry → List (Bytes × Vector UInt8 32) → List (Vector UInt8 32) →
      List (Bytes × Vector UInt8 32) → List Bytes → Bool → Dist GameState
  | _, _, .output ctx msg sig, entries, signed, remDs, tbl, advQs, badR =>
    .pure ⟨ctx, msg, sig, entries, signed, remDs, tbl, advQs, badR⟩
  | _, _, .hashQuery u k, entries, signed, remDs, tbl, advQs, badR =>
    match totalLookup (detIdeal p seed Y_pub Y_exp wctr Ds signed) tbl u with
    | some v => runAdvIdeal p seed Y_pub Y_exp wctr Ds (k v) entries signed remDs tbl (u :: advQs) badR
    | none =>
      .bind unifDigestVec fun v =>
      runAdvIdeal p seed Y_pub Y_exp wctr Ds (k v) entries signed remDs ((u, v) :: tbl) (u :: advQs) badR
  | _, _, .signQuery ctx msg k, entries, signed, remDs, tbl, advQs, badR =>
    if ctx.length ≤ 255 then
      match lookupEntry entries ctx msg with
      | some e =>
        runAdvIdeal p seed Y_pub Y_exp wctr Ds (k (some e.parts)) entries signed remDs tbl advQs badR
      | none =>
        match remDs with
        | [] => runAdvIdeal p seed Y_pub Y_exp wctr Ds (k none) entries signed [] tbl advQs badR
        | d :: rest =>
          .bind unifSecret fun r =>
          let ctr := be 0 4
          let u := msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg ctr
          match lookupAssoc tbl u with
          | some _ =>
            runAdvIdeal p seed Y_pub Y_exp wctr Ds (k none) entries signed rest tbl advQs true
          | none =>
            let parts := signY p Y_pub Y_exp wctr r ctr d.toList
            let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, d⟩
            runAdvIdeal p seed Y_pub Y_exp wctr Ds (k (some parts))
              (entry :: entries) ((u, d) :: signed) rest tbl advQs badR
    else
      runAdvIdeal p seed Y_pub Y_exp wctr Ds (k none) entries signed remDs tbl advQs badR

/-- Whether `(ctx, msg, sig)` is fresh with respect to all signing answers returned to `A`. -/
def isFreshForgery (entries : List SignedEntry) (ctx msg sig : Bytes) : Bool :=
  entries.all fun e => !(ctx == e.record.ctx && msg == e.record.msg && sig == e.parts.bytes)

/-- Inner real SUF-CMA game for fixed `(Ds, skSeed, Y_sec)`. -/
def realInner (p : Params) (seed skSeed : Bytes) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) {Q q : Nat} (A : Bytes → Adv Q q)
    (Ds : List (Vector UInt8 32)) : Dist Bool :=
  let pk := seed ++ pkRootY p Y_pub
  .bind (runAdvReal p seed skSeed Y_pub Y_sec wctr (A pk) [] [] Ds [] [] false) fun st =>
  .bind (finishVerify p seed (pkRootY p Y_pub)
      (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
  .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)

/-- The fixed-table SUF-CMA game: the oracle's values at the honest public inputs are the table `Y_pub`,
a parameter fixed before the adversary. The game samples `q` signing digests `Ds` with the zero bits
(programmed at counter 0), the 16-byte secret seed `skSeed`, and uniform values `Y_sec` at all secret
addresses, answers every other input lazily with uniform values, runs the adaptive adversary `A pk`,
verifies its forgery with the same oracle, and returns `true` iff `BSlhDsa128.verify` accepts and
`(ctx*, msg*, sig*)` was never returned by the signer. -/
def sufCmaGame (p : Params) (seed : Bytes) (Y_pub : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (Q q : Nat) (A : Bytes → Adv Q q) : Dist Bool :=
  .bind (unifValidDigests p q) fun Ds =>
  .bind unifSecret fun skSeed =>
  .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
    realInner p seed skSeed Y_pub Y_sec wctr A Ds

/-- Full outcome of the decoupled ideal game (never depends on `skSeed` or `Y_hid`). -/
structure IdealOutcome where
  st : GameState
  vr : VerifyOutcome

/-- Inner decoupled ideal game for fixed `(Ds, Y_exp)` (independent of `(skSeed, Y_hid)`). -/
def idealInner (p : Params) (seed : Bytes) (Y_pub Y_exp : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) {Q q : Nat} (A : Bytes → Adv Q q)
    (Ds : List (Vector UInt8 32)) : Dist IdealOutcome :=
  let pk := seed ++ pkRootY p Y_pub
  .bind (runAdvIdeal p seed Y_pub Y_exp wctr Ds (A pk) [] [] Ds [] [] false) fun st =>
  .bind (finishVerify p seed (pkRootY p Y_pub)
      (detIdeal p seed Y_pub Y_exp wctr Ds st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
  .pure ⟨st, vr⟩

/-! ## Four concrete bad events on `IdealOutcome` -/

/-- Hidden key-determined input predicate: `u` equals `honestInputY` for some unexposed address `a`. -/
def IsHiddenInput (p : Params) (seed skSeed : Bytes) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (Ds : List (Vector UInt8 32)) (u : Bytes) : Prop :=
  ∃ a, IsKeyDomain p a ∧ isExposedAdrs p Y_pub Ds a = false ∧
    u = honestInputY p seed skSeed Y_pub Y_sec wctr a

/-- Event 1 (`BadR`): a signing randomizer collided with an earlier adversary hash query. -/
def EvBadR (o : IdealOutcome) : Prop := o.st.badR = true

/-- Event 2 (`BadSecret`): some query made by `A` or `verifyT` hits an unexposed key input. -/
def EvBadSec (p : Params) (seed skSeed : Bytes) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (Ds : List (Vector UInt8 32)) (o : IdealOutcome) : Prop :=
  ∃ u ∈ o.st.advQs ++ o.vr.logV, IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds u

/-- Whether a fresh table entry `(u, v)` hits a `Trunc16` target collision against `combineY Y_pub Y_sec a`
under the derived seed `PK.seed′ = boundSeedY Y_pub`. -/
def HitsTargetCol (p : Params) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (u : Bytes) (v : Vector UInt8 32) : Prop :=
  ∃ a payload, IsKeyDomain p a ∧ a ≠ .params ∧ u = tweakInput (boundSeedY Y_pub) a payload ∧
    v.toList.take 16 = (combineY Y_pub Y_sec a).toList.take 16

/-- Event 3 (`TargetCollision`): some fresh entry in `tblFinal` hits a `Trunc16` collision against
its unique key-determined target. -/
def EvTargetCol (p : Params) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (o : IdealOutcome) : Prop :=
  ∃ kv ∈ o.vr.tblFinal, HitsTargetCol p Y_pub Y_sec kv.1 kv.2

/-- Event 4 (`ForsSubsetHit`): some fresh entry in `tblPre` (`≤ Q + 1` draws) satisfies `digestHit`. -/
def EvForsHit (p : Params) (Ds : List (Vector UInt8 32)) (o : IdealOutcome) : Prop :=
  ∃ kv ∈ o.vr.tblPre, digestHit p (trOpened (Ds.map (digestToPair p))) kv.2.toList = true

/-! ## Agreement between `lookupHonest` and `lookupExposed` outside hidden inputs -/

theorem lookupExposed_eq_some_iff {p : Params} (hv : p.Valid) {seed : Bytes}
    (hseed : seed.length = 16)
    {Y_pub Y_exp : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    {Ds : List (Vector UInt8 32)} {u : Bytes} {v : Vector UInt8 32} :
    lookupExposed p seed Y_pub Y_exp wctr Ds u = some v ↔
      ∃ a, IsKeyDomain p a ∧ isExposedAdrs p Y_pub Ds a = true ∧
        u = honestInputY p seed [] Y_pub Y_exp wctr a ∧ v = combineY Y_pub Y_exp a := by
  unfold lookupExposed
  cases hf : ((keyDomainAdrs p).filter (isExposedAdrs p Y_pub Ds)).find?
      (fun a => decide (u = honestInputY p seed [] Y_pub Y_exp wctr a)) with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨a, hdom, hexp, hu, -⟩
      have hmem : a ∈ (keyDomainAdrs p).filter (isExposedAdrs p Y_pub Ds) := by
        rw [List.mem_filter, mem_keyDomainAdrs]; exact ⟨hdom, hexp⟩
      have h1 := List.find?_eq_none.mp hf a hmem
      simp [hu] at h1
  | some a0 =>
    have hmem0 := List.mem_of_find?_eq_some hf
    rw [List.mem_filter, mem_keyDomainAdrs] at hmem0
    have hpred0 := List.find?_some hf
    simp only [decide_eq_true_eq] at hpred0
    simp only [Option.some.injEq]
    constructor
    · intro hv0
      exact ⟨a0, hmem0.1, hmem0.2, hpred0, hv0.symm⟩
    · rintro ⟨a, hdom, -, hu, rfl⟩
      have heq : honestInputY p seed [] Y_pub Y_exp wctr a0 =
          honestInputY p seed [] Y_pub Y_exp wctr a := hpred0.symm.trans hu
      have ha := honestInputY_inj hv hseed hmem0.1.1 hdom.1 heq
      subst ha
      rfl

theorem lookupHonest_eq_lookupExposed {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16)
    {Y_pub Y_exp Y_hid : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable p Y_pub wctr) {Ds : List (Vector UInt8 32)} {u : Bytes}
    (hnot : ¬ IsHiddenInput p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds u) :
    lookupHonest p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr u =
      lookupExposed p seed Y_pub Y_exp wctr Ds u := by
  cases hL : lookupHonest p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr u with
  | some v =>
    obtain ⟨a, hdom, hu, rfl⟩ := (lookupHonest_eq_some_iff hv hseed).mp hL
    cases hexp : isExposedAdrs p Y_pub Ds a with
    | false => exact absurd ⟨a, hdom, hexp, hu⟩ hnot
    | true =>
      obtain ⟨hin, hcomb⟩ := exposed_depends_on_exp hv hpub hdom hexp
      symm
      rw [lookupExposed_eq_some_iff hv hseed]
      exact ⟨a, hdom, hexp, by rw [hu, hin], hcomb⟩
  | none =>
    cases hR : lookupExposed p seed Y_pub Y_exp wctr Ds u with
    | none => rfl
    | some v =>
      obtain ⟨a, hdom, hexp, hu, rfl⟩ := (lookupExposed_eq_some_iff hv hseed).mp hR
      obtain ⟨hin, -⟩ := exposed_depends_on_exp (seed := seed) (skSeed := skSeed) (Y_hid := Y_hid) hv hpub hdom hexp
      have hnone := lookupHonest_eq_none_iff.mp hL a hdom
      exact absurd (hu.trans hin.symm) hnone

theorem detReal_eq_detIdeal {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16)
    {Y_pub Y_exp Y_hid : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable p Y_pub wctr) {Ds : List (Vector UInt8 32)}
    (signed : List (Bytes × Vector UInt8 32)) {u : Bytes}
    (hnot : ¬ IsHiddenInput p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds u) :
    detReal p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr signed u =
      detIdeal p seed Y_pub Y_exp wctr Ds signed u := by
  simp only [detReal, detIdeal, lookupHonest_eq_lookupExposed hv hseed hpub hnot]

theorem detIdeal_bindInput {p : Params} (hv : p.Valid) {seed : Bytes}
    (hseed : seed.length = 16) {Y_pub Y_exp : Adrs → Vector UInt8 32}
    {wctr : Nat → Nat → Bytes → Bytes} {Ds : List (Vector UInt8 32)}
    (signed : List (Bytes × Vector UInt8 32)) :
    detIdeal p seed Y_pub Y_exp wctr Ds signed (bindInput p seed) = some (Y_pub .params) := by
  have hle : lookupExposed p seed Y_pub Y_exp wctr Ds (bindInput p seed) = some (Y_pub .params) := by
    rw [lookupExposed_eq_some_iff hv hseed]
    exact ⟨.params, ⟨trivial, fun h => by cases h⟩, rfl, rfl, rfl⟩
  simp [detIdeal, hle]

theorem detReal_bindInput {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16) {Y_pub Y_sec : Adrs → Vector UInt8 32}
    {wctr : Nat → Nat → Bytes → Bytes} (signed : List (Bytes × Vector UInt8 32)) :
    detReal p seed skSeed Y_pub Y_sec wctr signed (bindInput p seed) = some (Y_pub .params) := by
  have hdom : IsKeyDomain p .params := ⟨trivial, fun h => by cases h⟩
  have hlh : lookupHonest p seed skSeed Y_pub Y_sec wctr (bindInput p seed) = some (Y_pub .params) :=
    lookupHonest_honestInputY hv hseed hdom
  simp [detReal, hlh]

theorem boundSeed_tmpHashModel_detIdeal {p : Params} (hv : p.Valid) {seed : Bytes}
    (hseed : seed.length = 16) {Y_pub Y_exp : Adrs → Vector UInt8 32}
    {wctr : Nat → Nat → Bytes → Bytes} {Ds : List (Vector UInt8 32)}
    (signed tbl : List (Bytes × Vector UInt8 32)) :
    @boundSeed (tmpHashModel (detIdeal p seed Y_pub Y_exp wctr Ds signed) tbl) p seed =
      boundSeedY Y_pub := by
  simp only [boundSeed, boundSeedT, th, hash, Traced.val_bind, Traced.val_pure]
  change ((totalLookup (detIdeal p seed Y_pub Y_exp wctr Ds signed) tbl (bindInput p seed)).getD defaultVec32).toList.take 16 = _
  simp [totalLookup, detIdeal_bindInput hv hseed signed, boundSeedY, truncY]

/-! ## Monotonicity invariants of `runAdvIdeal` -/

private theorem runAdvIdeal_badR_true (p : Params) (seed : Bytes)
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (Ds : List (Vector UInt8 32)) :
    ∀ {Q q : Nat} (A : Adv Q q) entries signed remDs tbl advQs,
      prob (runAdvIdeal p seed Y_pub Y_exp wctr Ds A entries signed remDs tbl advQs true)
        (fun st => st.badR = true) = 1
  | _, _, .output .., _, _, _, _, _ => by simp [runAdvIdeal, prob_pure]
  | _, _, .hashQuery u k, entries, signed, remDs, tbl, advQs => by
    simp only [runAdvIdeal]
    split
    · exact runAdvIdeal_badR_true p seed Y_pub Y_exp wctr Ds (k _) ..
    · simp only [prob_bind]
      rw [← expect_const unifDigestVec 1]
      exact expect_congr unifDigestVec fun v =>
        runAdvIdeal_badR_true p seed Y_pub Y_exp wctr Ds (k v) ..
  | _, _, .signQuery ctx msg k, entries, signed, remDs, tbl, advQs => by
    unfold runAdvIdeal; dsimp only
    split
    · split
      · exact runAdvIdeal_badR_true p seed Y_pub Y_exp wctr Ds (k _) ..
      · cases remDs with
        | nil => exact runAdvIdeal_badR_true p seed Y_pub Y_exp wctr Ds (k none) ..
        | cons d rest =>
          simp only [prob_bind]
          rw [← expect_const unifSecret 1]
          refine expect_congr unifSecret fun r => ?_
          split <;> exact runAdvIdeal_badR_true p seed Y_pub Y_exp wctr Ds (k _) ..
    · exact runAdvIdeal_badR_true p seed Y_pub Y_exp wctr Ds (k none) ..

private theorem runAdvIdeal_advQs_mono (p : Params) (seed : Bytes)
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (Ds : List (Vector UInt8 32)) (u0 : Bytes) :
    ∀ {Q q : Nat} (A : Adv Q q) entries signed remDs tbl advQs badR,
      u0 ∈ advQs →
      prob (runAdvIdeal p seed Y_pub Y_exp wctr Ds A entries signed remDs tbl advQs badR)
        (fun st => u0 ∈ st.advQs) = 1
  | _, _, .output .., _, _, _, _, _, _, hmem => by
    simp [runAdvIdeal, prob_pure, ite_eq_left hmem]
  | _, _, .hashQuery u k, entries, signed, remDs, tbl, advQs, badR, hmem => by
    simp only [runAdvIdeal]
    split
    · exact runAdvIdeal_advQs_mono p seed Y_pub Y_exp wctr Ds u0 (k _) _ _ _ _ _ _
        (List.mem_cons_of_mem u hmem)
    · simp only [prob_bind]
      rw [← expect_const unifDigestVec 1]
      exact expect_congr unifDigestVec fun v =>
        runAdvIdeal_advQs_mono p seed Y_pub Y_exp wctr Ds u0 (k v) _ _ _ _ _ _
          (List.mem_cons_of_mem u hmem)
  | _, _, .signQuery ctx msg k, entries, signed, remDs, tbl, advQs, badR, hmem => by
    unfold runAdvIdeal; dsimp only
    split
    · split
      · exact runAdvIdeal_advQs_mono p seed Y_pub Y_exp wctr Ds u0 (k _) _ _ _ _ _ _ hmem
      · cases remDs with
        | nil => exact runAdvIdeal_advQs_mono p seed Y_pub Y_exp wctr Ds u0 (k none) _ _ _ _ _ _ hmem
        | cons d rest =>
          simp only [prob_bind]
          rw [← expect_const unifSecret 1]
          refine expect_congr unifSecret fun r => ?_
          split <;> exact runAdvIdeal_advQs_mono p seed Y_pub Y_exp wctr Ds u0 (k _) _ _ _ _ _ _ hmem
    · exact runAdvIdeal_advQs_mono p seed Y_pub Y_exp wctr Ds u0 (k none) _ _ _ _ _ _ hmem

/-- Structural invariant of `runAdvIdeal` (holding with probability 1). -/
def IdealStateInv (p : Params) (_seed : Bytes) (Y_pub Y_exp : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (Ds : List (Vector UInt8 32)) (Q : Nat)
    (st : GameState) : Prop :=
  st.advQs.length ≤ Q ∧
  (st.badR = false →
    (st.entries.map (·.digest)).reverse ++ st.remDs = Ds ∧
    (st.entries.map fun e => (e.record.ctx, e.record.msg)).Nodup ∧
    st.signed = st.entries.map (fun e =>
      (msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) e.record.r e.record.ctx e.record.msg e.record.ctr, e.digest)) ∧
    ∀ e ∈ st.entries,
      e.record.ctx.length ≤ 255 ∧ e.record.r.length = 16 ∧ e.record.ctr.length = 4 ∧
      e.parts = signY p Y_pub Y_exp wctr e.record.r e.record.ctr e.digest.toList)

private theorem runAdvIdeal_inv (p : Params) (seed : Bytes)
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (Ds : List (Vector UInt8 32)) :
    ∀ {Q q : Nat} (A : Adv Q q) (entries : List SignedEntry)
      (signed : List (Bytes × Vector UInt8 32)) (remDs : List (Vector UInt8 32))
      (tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes) (badR : Bool),
      (badR = false →
        (entries.map (·.digest)).reverse ++ remDs = Ds ∧
        (entries.map fun e => (e.record.ctx, e.record.msg)).Nodup ∧
        signed = entries.map (fun e =>
          (msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) e.record.r e.record.ctx e.record.msg e.record.ctr, e.digest)) ∧
        ∀ e ∈ entries,
          e.record.ctx.length ≤ 255 ∧ e.record.r.length = 16 ∧ e.record.ctr.length = 4 ∧
          e.parts = signY p Y_pub Y_exp wctr e.record.r e.record.ctr e.digest.toList) →
      prob (runAdvIdeal p seed Y_pub Y_exp wctr Ds A entries signed remDs tbl advQs badR)
        (fun st => IdealStateInv p seed Y_pub Y_exp wctr Ds (advQs.length + Q) st) = 1
  | Q, _, .output ctx msg sig, entries, signed, remDs, tbl, advQs, badR, hinv => by
    simp only [runAdvIdeal, prob_pure]
    have hp : IdealStateInv p seed Y_pub Y_exp wctr Ds (advQs.length + Q)
        ⟨ctx, msg, sig, entries, signed, remDs, tbl, advQs, badR⟩ :=
      ⟨Nat.le_add_right advQs.length Q, hinv⟩
    exact ite_eq_left hp
  | Q + 1, _, .hashQuery u k, entries, signed, remDs, tbl, advQs, badR, hinv => by
    have hlen_eq : (u :: advQs).length + Q = advQs.length + (Q + 1) := by simp; omega
    simp only [runAdvIdeal]
    split
    · rw [← hlen_eq]
      exact runAdvIdeal_inv p seed Y_pub Y_exp wctr Ds (k _) entries signed remDs tbl (u :: advQs) badR hinv
    · simp only [prob_bind]
      rw [← expect_const unifDigestVec 1]
      refine expect_congr unifDigestVec fun v => ?_
      rw [← hlen_eq]
      exact runAdvIdeal_inv p seed Y_pub Y_exp wctr Ds (k v) entries signed remDs ((u, v) :: tbl) (u :: advQs) badR hinv
  | Q, q + 1, .signQuery ctx msg k, entries, signed, remDs, tbl, advQs, badR, hinv => by
    unfold runAdvIdeal; dsimp only
    split
    · rename_i hctx
      cases hl : lookupEntry entries ctx msg with
      | some e =>
        exact runAdvIdeal_inv p seed Y_pub Y_exp wctr Ds (k (some e.parts)) entries signed remDs tbl advQs badR hinv
      | none =>
        cases remDs with
        | nil =>
          exact runAdvIdeal_inv p seed Y_pub Y_exp wctr Ds (k none) entries signed [] tbl advQs badR hinv
        | cons d rest =>
          simp only [prob_bind]
          unfold unifSecret
          rw [expect_bind]
          rw [← expect_const (.unif (2 ^ 128) (Nat.two_pow_pos 128)) 1]
          refine expect_congr _ fun N => ?_
          rw [expect_pure]
          split
          · exact runAdvIdeal_inv p seed Y_pub Y_exp wctr Ds (k none) entries signed rest tbl advQs true (fun h => by cases h)
          · refine runAdvIdeal_inv p seed Y_pub Y_exp wctr Ds (k _) _ _ rest tbl advQs badR fun hb => ?_
            obtain ⟨hrev, hnd, hsig, hall⟩ := hinv hb
            refine ⟨?_, ?_, ?_, ?_⟩
            · simpa [List.append_assoc] using hrev
            · simp only [List.map_cons, List.nodup_cons]
              refine ⟨fun hmem => ?_, hnd⟩
              rw [List.mem_map] at hmem
              obtain ⟨e', he', heq⟩ := hmem
              simp only [Prod.mk.injEq] at heq
              have hnone := List.find?_eq_none.mp hl e' he'
              simp [heq.1, heq.2] at hnone
            · simp [hsig]
            · intro e he
              rcases List.mem_cons.mp he with rfl | hrest
              · exact ⟨hctx, be_length N.val 16, be_length 0 4, rfl⟩
              · exact hall e hrest
    · exact runAdvIdeal_inv p seed Y_pub Y_exp wctr Ds (k none) entries signed remDs tbl advQs badR hinv

/-! ## Step 1: Coupling `realInner` to `idealInner` until `EvBadR ∨ EvBadSec` -/

theorem evalVerify_coupled {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16)
    {Y_pub Y_exp Y_hid : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable p Y_pub wctr) {Ds : List (Vector UInt8 32)}
    (signed : List (Bytes × Vector UInt8 32)) (ctx msg sig : Bytes)
    (entries : List SignedEntry)
    (hsigned_nh : ∀ kv ∈ signed, ¬ IsHiddenInput p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds kv.1) :
    ∀ (fuel n : Nat) (tbl : List (Bytes × Vector UInt8 32)),
      p.hashCalls ≤ n + fuel →
      (∀ i < n, ∀ u, (@verifyT (tmpHashModel (detIdeal p seed Y_pub Y_exp wctr Ds signed) tbl) p (seed ++ pkRootY p Y_pub) ctx msg sig).log[i]? = some u →
        (totalLookup (detIdeal p seed Y_pub Y_exp wctr Ds signed) tbl u).isSome = true) →
      (∀ kv ∈ tbl, ¬ IsHiddenInput p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds kv.1) →
      prob (evalVerify p (seed ++ pkRootY p Y_pub) ctx msg sig
              (detReal p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr signed) fuel tbl)
        (fun r => r.1 = true ∧ isFreshForgery entries ctx msg sig = true) ≤
      prob (evalVerify p (seed ++ pkRootY p Y_pub) ctx msg sig
              (detIdeal p seed Y_pub Y_exp wctr Ds signed) fuel tbl)
        (fun r => (r.1 = true ∧ isFreshForgery entries ctx msg sig = true) ∨
          ∃ u ∈ r.2.2, IsHiddenInput p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds u)
  | 0, _, tbl, _, _, _ => by
    let Y_sec := mergeSec p Y_pub Ds Y_exp Y_hid
    let pk := seed ++ pkRootY p Y_pub
    let detR := detReal p seed skSeed Y_pub Y_sec wctr signed
    let detI := detIdeal p seed Y_pub Y_exp wctr Ds signed
    simp only [evalVerify, prob_pure]
    by_cases hhid : ∃ u ∈ (@verifyT (tmpHashModel detI tbl) p pk ctx msg sig).log,
        IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds u
    · rw [ite_eq_left (Or.inr hhid)]
      by_cases hL : (@verifyT (tmpHashModel detR tbl) p pk ctx msg sig).val = true ∧
          isFreshForgery entries ctx msg sig = true
      · rw [ite_eq_left hL]; exact le_refl 1
      · rw [ite_eq_right hL]; exact zero_le 1
    · have hagree : ∀ u ∈ (@verifyT (tmpHashModel detI tbl) p pk ctx msg sig).log,
          (tmpHashModel detI tbl).sha256 u = (tmpHashModel detR tbl).sha256 u := by
        intro u hu
        have hnh : ¬ IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds u := fun h => hhid ⟨u, hu, h⟩
        change (totalLookup detI tbl u).getD defaultVec32 = (totalLookup detR tbl u).getD defaultVec32
        unfold totalLookup; dsimp only [detR, detI, Y_sec]; rw [detReal_eq_detIdeal hv hseed hpub signed hnh]
      have heq := (verifyT_deterministicTrace p pk ctx msg sig).eq_of_agree hagree
      rw [heq]
      by_cases hL : (@verifyT (tmpHashModel detR tbl) p pk ctx msg sig).val = true ∧
          isFreshForgery entries ctx msg sig = true
      · rw [ite_eq_left hL, ite_eq_left (Or.inl hL)]; exact le_refl 1
      · rw [ite_eq_right hL]; exact zero_le _
  | fuel + 1, n, tbl, hle, hpref, htbl_nh => by
    let Y_sec := mergeSec p Y_pub Ds Y_exp Y_hid
    let pk := seed ++ pkRootY p Y_pub
    let detR := detReal p seed skSeed Y_pub Y_sec wctr signed
    let detI := detIdeal p seed Y_pub Y_exp wctr Ds signed
    have hdet_eq : ∀ u, ¬ IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds u →
        totalLookup detI tbl u = totalLookup detR tbl u := fun u hnh => by
      unfold totalLookup; dsimp only [detR, detI, Y_sec]; rw [detReal_eq_detIdeal hv hseed hpub signed hnh]
    cases hfI : (@verifyT (tmpHashModel detI tbl) p pk ctx msg sig).log.find?
        (fun u => (totalLookup detI tbl u).isNone) with
    | none =>
      by_cases hhid : ∃ u ∈ (@verifyT (tmpHashModel detI tbl) p pk ctx msg sig).log,
          IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds u
      · have hR1 : prob (evalVerify p pk ctx msg sig detI (fuel + 1) tbl)
            (fun r => (r.1 = true ∧ isFreshForgery entries ctx msg sig = true) ∨
              ∃ u ∈ r.2.2, IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds u) = 1 := by
          simp only [evalVerify, hfI, prob_pure]
          exact ite_eq_left (Or.inr hhid)
        rw [hR1]; exact prob_le_one _ _
      · have hagree : ∀ u ∈ (@verifyT (tmpHashModel detI tbl) p pk ctx msg sig).log,
            (tmpHashModel detI tbl).sha256 u = (tmpHashModel detR tbl).sha256 u := by
          intro u hu
          have hnh : ¬ IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds u := fun h => hhid ⟨u, hu, h⟩
          change (totalLookup detI tbl u).getD defaultVec32 = (totalLookup detR tbl u).getD defaultVec32
          rw [hdet_eq u hnh]
        have heq := (verifyT_deterministicTrace p pk ctx msg sig).eq_of_agree hagree
        have hfR : (@verifyT (tmpHashModel detR tbl) p pk ctx msg sig).log.find?
            (fun u => (totalLookup detR tbl u).isNone) = none := by
          rw [← heq, List.find?_eq_none]
          intro u hu
          have hnh : ¬ IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds u := fun h => hhid ⟨u, hu, h⟩
          rw [← hdet_eq u hnh]
          exact List.find?_eq_none.mp hfI u hu
        rw [evalVerify, evalVerify]
        dsimp only [detR, detI, pk, Y_sec] at hfR hfI heq ⊢
        rw [hfR, hfI, prob_pure, prob_pure, heq]
        by_cases hL : (@verifyT (tmpHashModel detR tbl) p pk ctx msg sig).val = true ∧
            isFreshForgery entries ctx msg sig = true
        · dsimp only [detR, pk, Y_sec] at hL
          rw [ite_eq_left hL, ite_eq_left (Or.inl hL)]; exact le_refl 1
        · dsimp only [detR, pk, Y_sec] at hL
          rw [ite_eq_right hL]; exact zero_le _
    | some u0 =>
      obtain ⟨idx0, hidx_lt, hget0, hnone0, hprev0⟩ := find?_eq_some_first hfI
      have hnone0' : totalLookup detI tbl u0 = none := by
        cases ht : totalLookup detI tbl u0 with
        | none => rfl | some _ => simp [ht] at hnone0
      have hdetI0 : detI u0 = none := by
        unfold totalLookup at hnone0'
        cases hd : detI u0 with
        | none => rfl | some _ => rw [hd] at hnone0'; cases hnone0'
      have hn_le : n ≤ idx0 := by
        by_cases hlt : idx0 < n
        · have hs := hpref idx0 hlt u0 hget0; rw [hnone0'] at hs; simp at hs
        · omega
      by_cases hhid0 : IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds u0
      · have hR1 := evalVerify_invariant p pk ctx msg sig detI (fuel + 1) n tbl hle hpref
          (fun r => (r.1 = true ∧ isFreshForgery entries ctx msg sig = true) ∨
            ∃ u ∈ r.2.2, IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds u)
          (fun ok tblF logV hall hext _ _ hvT => by
            right
            have hstep := (verifyT_deterministicTrace p pk ctx msg sig).step
              (tmpHashModel detI tbl) (tmpHashModel detI tblF) idx0 (by
                intro i hi w hw
                have his := hprev0 i hi w hw
                cases htw : totalLookup detI tbl w with
                | none => simp [htw] at his
                | some val =>
                  change (totalLookup detI tbl w).getD defaultVec32 = (totalLookup detI tblF w).getD defaultVec32
                  rw [htw, hext w val htw])
            rw [ite_eq_right (by omega), hvT] at hstep
            have hu0_log : logV[idx0]? = some u0 := by
              have h1 : (logV.take (idx0 + 1))[idx0]? = some u0 := by
                rw [← hstep, List.getElem?_take_of_lt (Nat.lt_succ_self idx0), hget0]
              rwa [List.getElem?_take_of_lt (Nat.lt_succ_self idx0)] at h1
            exact ⟨u0, List.mem_of_getElem? hu0_log, hhid0⟩)
        rw [hR1]; exact prob_le_one _ _
      · have hprev_nh : ∀ i < idx0, ∀ w,
            (@verifyT (tmpHashModel detI tbl) p pk ctx msg sig).log[i]? = some w →
            ¬ IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds w := by
          intro i hi w hw hhidw
          have his := hprev0 i hi w hw
          cases htw : totalLookup detI tbl w with
          | none => simp [htw] at his
          | some val =>
            unfold totalLookup at htw
            cases hd : detI w with
            | none =>
              rw [hd] at htw
              exact htbl_nh (w, val) (lookupAssoc_eq_some_mem htw) hhidw
            | some x =>
              cases hle' : lookupExposed p seed Y_pub Y_exp wctr Ds w with
              | some y =>
                obtain ⟨a, hdom, hexp, hw_eq, -⟩ := (lookupExposed_eq_some_iff hv hseed).mp hle'
                obtain ⟨a', hdom', hnotexp', hw_eq'⟩ := hhidw
                obtain ⟨hin, -⟩ := exposed_depends_on_exp (seed := seed) (skSeed := skSeed) (Y_hid := Y_hid) hv hpub hdom hexp
                have ha := honestInputY_inj hv hseed hdom.1 hdom'.1 (hin.trans (hw_eq.symm.trans hw_eq'))
                subst ha
                rw [hexp] at hnotexp'; cases hnotexp'
              | none =>
                simp only [detI, detIdeal, hle'] at hd
                exact hsigned_nh (w, x) (lookupAssoc_eq_some_mem hd) hhidw
        have htake_IR : (@verifyT (tmpHashModel detI tbl) p pk ctx msg sig).log.take (idx0 + 1) =
            (@verifyT (tmpHashModel detR tbl) p pk ctx msg sig).log.take (idx0 + 1) := by
          have hstep := (verifyT_deterministicTrace p pk ctx msg sig).step
            (tmpHashModel detI tbl) (tmpHashModel detR tbl) idx0 (by
              intro i hi w hw
              change (totalLookup detI tbl w).getD defaultVec32 = (totalLookup detR tbl w).getD defaultVec32
              rw [hdet_eq w (hprev_nh i hi w hw)])
          rwa [ite_eq_right (by omega)] at hstep
        have hfR : (@verifyT (tmpHashModel detR tbl) p pk ctx msg sig).log.find?
            (fun u => (totalLookup detR tbl u).isNone) = some u0 := by
          have hgetR : (@verifyT (tmpHashModel detR tbl) p pk ctx msg sig).log[idx0]? = some u0 := by
            have h1 : ((@verifyT (tmpHashModel detR tbl) p pk ctx msg sig).log.take (idx0 + 1))[idx0]? = some u0 := by
              rw [← htake_IR, List.getElem?_take_of_lt (Nat.lt_succ_self idx0), hget0]
            rwa [List.getElem?_take_of_lt (Nat.lt_succ_self idx0)] at h1
          refine find?_eq_some_of_prefix hgetR (by rw [← hdet_eq u0 hhid0]; exact hnone0) ?_
          intro i hi w hw
          have hwI : (@verifyT (tmpHashModel detI tbl) p pk ctx msg sig).log[i]? = some w := by
            have h1 : ((@verifyT (tmpHashModel detI tbl) p pk ctx msg sig).log.take (idx0 + 1))[i]? = some w := by
              rw [htake_IR, List.getElem?_take_of_lt (by omega), hw]
            rwa [List.getElem?_take_of_lt (by omega)] at h1
          rw [← hdet_eq w (hprev_nh i hi w hwI)]
          exact hprev0 i hi w hwI
        have hfR' := hfR
        have hfI' := hfI
        dsimp only [detR, detI, pk, Y_sec] at hfR' hfI'
        simp only [evalVerify, hfR', hfI', prob_bind]
        refine expect_le unifDigestVec fun v => ?_
        have hext1 : ∀ u w, totalLookup detI tbl u = some w →
            totalLookup detI ((u0, v) :: tbl) u = some w := by
          intro u w hu
          unfold totalLookup at hu ⊢
          cases hd : detI u with
          | some x => rw [hd] at hu; exact hu
          | none =>
            rw [hd] at hu
            have hne : u0 ≠ u := fun heq => by
              subst heq; unfold totalLookup at hnone0'; rw [hdetI0, hu] at hnone0'; cases hnone0'
            rw [lookupAssoc_cons_ne hne v tbl]; exact hu
        have htake_step : (@verifyT (tmpHashModel detI tbl) p pk ctx msg sig).log.take (idx0 + 1) =
            (@verifyT (tmpHashModel detI ((u0, v) :: tbl)) p pk ctx msg sig).log.take (idx0 + 1) := by
          have hstep := (verifyT_deterministicTrace p pk ctx msg sig).step
            (tmpHashModel detI tbl) (tmpHashModel detI ((u0, v) :: tbl)) idx0 (by
              intro i hi w hw
              have his := hprev0 i hi w hw
              cases htw : totalLookup detI tbl w with
              | none => simp [htw] at his
              | some val =>
                change (totalLookup detI tbl w).getD defaultVec32 =
                  (totalLookup detI ((u0, v) :: tbl) w).getD defaultVec32
                rw [htw, hext1 w val htw])
          rwa [ite_eq_right (by omega)] at hstep
        have hpref' : ∀ i < idx0 + 1, ∀ w,
            (@verifyT (tmpHashModel detI ((u0, v) :: tbl)) p pk ctx msg sig).log[i]? = some w →
            (totalLookup detI ((u0, v) :: tbl) w).isSome = true := by
          intro i hi w hw
          have hw_take : ((@verifyT (tmpHashModel detI ((u0, v) :: tbl)) p pk ctx msg sig).log.take (idx0 + 1))[i]? = some w := by
            rw [List.getElem?_take_of_lt hi, hw]
          rw [← htake_step, List.getElem?_take_of_lt hi] at hw_take
          by_cases heq : i = idx0
          · subst heq
            rw [hget0, Option.some.injEq] at hw_take
            subst hw_take
            simp [totalLookup, hdetI0, lookupAssoc_cons_eq]
          · have his := hprev0 i (by omega) w hw_take
            cases htw : totalLookup detI tbl w with
            | none => simp [htw] at his
            | some val => rw [hext1 w val htw]; rfl
        have htbl_nh' : ∀ kv ∈ (u0, v) :: tbl, ¬ IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds kv.1 := by
          intro kv hkv
          rcases List.mem_cons.mp hkv with rfl | hrest
          · exact hhid0
          · exact htbl_nh kv hrest
        exact evalVerify_coupled hv hseed hpub signed ctx msg sig entries hsigned_nh fuel (idx0 + 1)
          ((u0, v) :: tbl) (by omega) hpref' htbl_nh'

theorem finishVerify_coupled {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16)
    {Y_pub Y_exp Y_hid : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable p Y_pub wctr) {Ds : List (Vector UInt8 32)}
    (signed : List (Bytes × Vector UInt8 32)) (ctx msg sig : Bytes)
    (entries : List SignedEntry) (tbl : List (Bytes × Vector UInt8 32))
    (hsigned_nh : ∀ kv ∈ signed, ¬ IsHiddenInput p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds kv.1)
    (htbl_nh : ∀ kv ∈ tbl, ¬ IsHiddenInput p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds kv.1) :
    prob (finishVerify p seed (pkRootY p Y_pub)
            (detReal p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr signed) ctx msg sig tbl)
      (fun vr => vr.ok = true ∧ isFreshForgery entries ctx msg sig = true) ≤
    prob (finishVerify p seed (pkRootY p Y_pub)
            (detIdeal p seed Y_pub Y_exp wctr Ds signed) ctx msg sig tbl)
      (fun vr => (vr.ok = true ∧ isFreshForgery entries ctx msg sig = true) ∨
        ∃ u ∈ vr.logV, IsHiddenInput p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds u) := by
  let Y_sec := mergeSec p Y_pub Ds Y_exp Y_hid
  let detR := detReal p seed skSeed Y_pub Y_sec wctr signed
  let detI := detIdeal p seed Y_pub Y_exp wctr Ds signed
  unfold finishVerify
  dsimp only
  cases hg : verifyGuard p (seed ++ pkRootY p Y_pub) ctx sig with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, prob_pure]
    have hf : ¬ (False ∧ isFreshForgery entries ctx msg sig = true) := fun h => h.1
    rw [ite_eq_right hf]; exact zero_le _
  | true =>
    simp only [↓reduceIte]
    have hbindR : totalLookup detR tbl (bindInput p seed) = some (Y_pub .params) := by
      simp [totalLookup, detR, detReal_bindInput hv hseed signed]
    have hbindI : totalLookup detI tbl (bindInput p seed) = some (Y_pub .params) := by
      simp [totalLookup, detI, detIdeal_bindInput hv hseed signed]
    have hseed'R : ((totalLookup detR tbl (bindInput p seed)).getD defaultVec32).toList.take 16 =
        boundSeedY Y_pub := by
      rw [hbindR]; rfl
    have hseed'I : ((totalLookup detI tbl (bindInput p seed)).getD defaultVec32).toList.take 16 =
        boundSeedY Y_pub := by
      rw [hbindI]; rfl
    dsimp only [detR, detI, Y_sec] at hseed'R hseed'I
    rw [hseed'R, hseed'I]
    let u0 := msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) (parse p sig).r ctx msg (parse p sig).ctr
    have hu0_nh : ¬ IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds u0 := by
      rintro ⟨a, hdom, -, hu⟩
      exact msgInput_ne_honestInputY hseed hdom hu
    have hdet0 : totalLookup detR tbl u0 = totalLookup detI tbl u0 := by
      unfold totalLookup; dsimp only [detR, detI, Y_sec]; rw [detReal_eq_detIdeal hv hseed hpub signed hu0_nh]
    have hhc := hashCalls_ge_two hv
    rw [hdet0]
    cases hl0 : totalLookup detI tbl u0 with
    | some v0 =>
      simp only [prob_bind_pure]
      refine evalVerify_coupled hv hseed hpub signed ctx msg sig entries hsigned_nh (p.hashCalls - 2) 2 tbl (by omega) ?_ htbl_nh
      intro i hi u hget
      match i with
      | 0 =>
        rw [verifyT_log_head0 hseed hg] at hget
        simp only [Option.some.injEq] at hget; subst hget
        rw [hbindI]; rfl
      | 1 =>
        rw [verifyT_log_head1 hseed hg, boundSeed_tmpHashModel_detIdeal hv hseed] at hget
        simp only [Option.some.injEq] at hget; subst hget
        rw [hl0]; rfl
    | none =>
      rw [prob_bind, prob_bind]
      refine expect_le unifDigestVec fun v0 => ?_
      rw [prob_bind_pure, prob_bind_pure]
      have hdetI0 : detI u0 = none := by
        unfold totalLookup at hl0
        cases hd : detI u0 with
        | none => rfl | some _ => rw [hd] at hl0; cases hl0
      refine evalVerify_coupled hv hseed hpub signed ctx msg sig entries hsigned_nh (p.hashCalls - 2) 2
        ((u0, v0) :: tbl) (by omega) ?_ (fun kv hkv => by
          rcases List.mem_cons.mp hkv with rfl | hrest
          · exact hu0_nh
          · exact htbl_nh kv hrest)
      intro i hi u hget
      match i with
      | 0 =>
        rw [verifyT_log_head0 hseed hg] at hget
        simp only [Option.some.injEq] at hget; subst hget
        simp [totalLookup, detIdeal_bindInput hv hseed signed]
      | 1 =>
        rw [verifyT_log_head1 hseed hg, boundSeed_tmpHashModel_detIdeal hv hseed] at hget
        simp only [Option.some.injEq] at hget; subst hget
        change (totalLookup detI ((u0, v0) :: tbl) u0).isSome = true
        simp [totalLookup, hdetI0, lookupAssoc_cons_eq]

private theorem runAdv_coupled {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16)
    {Y_pub Y_exp Y_hid : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable p Y_pub wctr) {Ds : List (Vector UInt8 32)} :
    ∀ {Q q : Nat} (A : Adv Q q)
      (entries : List SignedEntry) (signed : List (Bytes × Vector UInt8 32))
      (remDs : List (Vector UInt8 32)) (tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes),
      (∀ d ∈ remDs, d ∈ Ds) →
      (∀ kv ∈ signed, ¬ IsHiddenInput p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds kv.1) →
      (∀ kv ∈ tbl, ¬ IsHiddenInput p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds kv.1) →
      prob (.bind (runAdvReal p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr A
              entries signed remDs tbl advQs false) fun st =>
            .bind (finishVerify p seed (pkRootY p Y_pub)
              (detReal p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr st.signed)
              st.ctx st.msg st.sig st.tbl) fun vr =>
            .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig))
        (· = true) ≤
      prob (.bind (runAdvIdeal p seed Y_pub Y_exp wctr Ds A
              entries signed remDs tbl advQs false) fun st =>
            .bind (finishVerify p seed (pkRootY p Y_pub)
              (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
              st.ctx st.msg st.sig st.tbl) fun vr =>
            .pure ⟨st, vr⟩)
        (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
          EvBadR o ∨ EvBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds o)
  | _, _, .output ctx msg sig, entries, signed, remDs, tbl, advQs, _, hsigned_nh, htbl_nh => by
    simp only [runAdvReal, runAdvIdeal]
    change prob (.bind (finishVerify p seed (pkRootY p Y_pub)
        (detReal p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr signed) ctx msg sig tbl)
        fun vr => .pure (vr.ok && isFreshForgery entries ctx msg sig)) (· = true) ≤
      prob (.bind (finishVerify p seed (pkRootY p Y_pub)
        (detIdeal p seed Y_pub Y_exp wctr Ds signed) ctx msg sig tbl)
        fun vr => .pure (IdealOutcome.mk ⟨ctx, msg, sig, entries, signed, remDs, tbl, advQs, false⟩ vr)) _
    rw [prob_bind_pure, prob_bind_pure]
    have hL : prob (finishVerify p seed (pkRootY p Y_pub)
          (detReal p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr signed) ctx msg sig tbl)
          (fun vr => (vr.ok && isFreshForgery entries ctx msg sig) = true) =
        prob (finishVerify p seed (pkRootY p Y_pub)
          (detReal p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr signed) ctx msg sig tbl)
          (fun vr => vr.ok = true ∧ isFreshForgery entries ctx msg sig = true) :=
      prob_congr _ fun vr => Iff.of_eq (Bool.and_eq_true ..)
    rw [hL]
    refine le_trans (finishVerify_coupled hv hseed hpub signed ctx msg sig entries tbl hsigned_nh htbl_nh) ?_
    refine prob_mono _ fun vr h => ?_
    rcases h with hwin | ⟨u, hu, hhid⟩
    · exact Or.inl hwin
    · exact Or.inr (Or.inr ⟨u, List.mem_append_right _ hu, hhid⟩)
  | _, _, .hashQuery u k, entries, signed, remDs, tbl, advQs, hrem, hsigned_nh, htbl_nh => by
    let Y_sec := mergeSec p Y_pub Ds Y_exp Y_hid
    by_cases hhid : IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds u
    · have hR1 : prob (.bind (runAdvIdeal p seed Y_pub Y_exp wctr Ds (.hashQuery u k)
              entries signed remDs tbl advQs false) fun st =>
            .bind (finishVerify p seed (pkRootY p Y_pub)
              (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
              st.ctx st.msg st.sig st.tbl) fun vr =>
            .pure ⟨st, vr⟩)
          (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
            EvBadR o ∨ EvBadSec p seed skSeed Y_pub Y_sec wctr Ds o) = 1 := by
        have hadv1 : prob (runAdvIdeal p seed Y_pub Y_exp wctr Ds (.hashQuery u k)
            entries signed remDs tbl advQs false) (fun st => u ∈ st.advQs) = 1 := by
          simp only [runAdvIdeal]
          split
          · exact runAdvIdeal_advQs_mono p seed Y_pub Y_exp wctr Ds u (k _) _ _ _ _ _ _ (List.mem_cons_self ..)
          · simp only [prob_bind]
            rw [← expect_const unifDigestVec 1]
            exact expect_congr unifDigestVec fun v =>
              runAdvIdeal_advQs_mono p seed Y_pub Y_exp wctr Ds u (k v) _ _ _ _ _ _ (List.mem_cons_self ..)
        have hge : prob (runAdvIdeal p seed Y_pub Y_exp wctr Ds (.hashQuery u k)
            entries signed remDs tbl advQs false) (fun st => u ∈ st.advQs) ≤
          prob (.bind (runAdvIdeal p seed Y_pub Y_exp wctr Ds (.hashQuery u k)
            entries signed remDs tbl advQs false) fun st =>
            .bind (finishVerify p seed (pkRootY p Y_pub)
              (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
              st.ctx st.msg st.sig st.tbl) fun vr => .pure ⟨st, vr⟩)
            (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
              EvBadR o ∨ EvBadSec p seed skSeed Y_pub Y_sec wctr Ds o) := by
          rw [prob_bind]
          unfold prob
          refine expect_le _ fun st => ?_
          by_cases hm : u ∈ st.advQs
          · rw [ite_eq_left hm]
            have hfin1 : prob (.bind (finishVerify p seed (pkRootY p Y_pub)
                (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
                st.ctx st.msg st.sig st.tbl) fun vr => .pure ⟨st, vr⟩)
              (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
                EvBadR o ∨ EvBadSec p seed skSeed Y_pub Y_sec wctr Ds o) = 1 := by
              rw [prob_bind_pure]
              unfold prob
              calc expect _ _
                  = expect _ (fun _ => 1) := expect_congr _ fun vr => by
                      have hev : (vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = true) ∨
                          EvBadR ⟨st, vr⟩ ∨ EvBadSec p seed skSeed Y_pub Y_sec wctr Ds ⟨st, vr⟩ :=
                        Or.inr (Or.inr ⟨u, List.mem_append_left _ hm, hhid⟩)
                      exact ite_eq_left hev
                _ = 1 := expect_const _ 1
            unfold prob at hfin1
            rw [hfin1]; exact le_refl 1
          · rw [ite_eq_right hm]; exact zero_le _
        rw [hadv1] at hge
        exact nnq_le_antisymm (prob_le_one _ _) hge
      rw [hR1]; exact prob_le_one _ _
    · have hdet_eq : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl u =
          totalLookup (detIdeal p seed Y_pub Y_exp wctr Ds signed) tbl u := by
        unfold totalLookup; dsimp only [Y_sec]; rw [detReal_eq_detIdeal hv hseed hpub signed hhid]
      simp only [runAdvReal, runAdvIdeal]
      rw [hdet_eq]
      cases totalLookup (detIdeal p seed Y_pub Y_exp wctr Ds signed) tbl u with
      | some v =>
        exact runAdv_coupled hv hseed hpub (k v) entries signed remDs tbl (u :: advQs) hrem hsigned_nh htbl_nh
      | none =>
        simp only [prob_bind]
        refine expect_le unifDigestVec fun v => ?_
        exact runAdv_coupled hv hseed hpub (k v) entries signed remDs ((u, v) :: tbl) (u :: advQs) hrem hsigned_nh
          (fun kv hkv => by
            rcases List.mem_cons.mp hkv with rfl | hrest
            · exact hhid
            · exact htbl_nh kv hrest)
  | _, _, .signQuery ctx msg k, entries, signed, remDs, tbl, advQs, hrem, hsigned_nh, htbl_nh => by
    let Y_sec := mergeSec p Y_pub Ds Y_exp Y_hid
    unfold runAdvReal runAdvIdeal; dsimp only
    by_cases hctx : ctx.length ≤ 255
    · simp only [hctx, ↓reduceIte]
      cases lookupEntry entries ctx msg with
      | some e =>
        exact runAdv_coupled hv hseed hpub (k (some e.parts)) entries signed remDs tbl advQs hrem hsigned_nh htbl_nh
      | none =>
        cases remDs with
        | nil =>
          exact runAdv_coupled hv hseed hpub (k none) entries signed [] tbl advQs hrem hsigned_nh htbl_nh
        | cons d rest =>
          rw [prob_bind, expect_bind, prob_bind, expect_bind]
          refine expect_le unifSecret fun r => ?_
          rw [← prob_bind, ← prob_bind]
          cases lookupAssoc tbl (msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg (be 0 4)) with
          | some v =>
            have hR1 : prob (.bind (runAdvIdeal p seed Y_pub Y_exp wctr Ds (k none)
                  entries signed rest tbl advQs true) fun st =>
                .bind (finishVerify p seed (pkRootY p Y_pub)
                  (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
                  st.ctx st.msg st.sig st.tbl) fun vr => .pure ⟨st, vr⟩)
                (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
                  EvBadR o ∨ EvBadSec p seed skSeed Y_pub Y_sec wctr Ds o) = 1 := by
              have hbr1 := runAdvIdeal_badR_true p seed Y_pub Y_exp wctr Ds (k none) entries signed rest tbl advQs
              have hge : prob (runAdvIdeal p seed Y_pub Y_exp wctr Ds (k none) entries signed rest tbl advQs true)
                  (fun st => st.badR = true) ≤
                prob (.bind (runAdvIdeal p seed Y_pub Y_exp wctr Ds (k none) entries signed rest tbl advQs true) fun st =>
                  .bind (finishVerify p seed (pkRootY p Y_pub)
                    (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
                    st.ctx st.msg st.sig st.tbl) fun vr => .pure ⟨st, vr⟩)
                  (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
                    EvBadR o ∨ EvBadSec p seed skSeed Y_pub Y_sec wctr Ds o) := by
                rw [prob_bind]
                unfold prob
                refine expect_le _ fun st => ?_
                by_cases hb : st.badR = true
                · rw [ite_eq_left hb]
                  have h1 : prob (.bind (finishVerify p seed (pkRootY p Y_pub)
                      (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
                      st.ctx st.msg st.sig st.tbl) fun vr => .pure ⟨st, vr⟩)
                    (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
                      EvBadR o ∨ EvBadSec p seed skSeed Y_pub Y_sec wctr Ds o) = 1 := by
                    rw [prob_bind_pure]
                    unfold prob
                    calc expect _ _
                        = expect _ (fun _ => 1) := expect_congr _ fun vr => by
                            have hev : (vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = true) ∨
                                EvBadR ⟨st, vr⟩ ∨ EvBadSec p seed skSeed Y_pub Y_sec wctr Ds ⟨st, vr⟩ :=
                              Or.inr (Or.inl hb)
                            exact ite_eq_left hev
                      _ = 1 := expect_const _ 1
                  unfold prob at h1
                  rw [h1]; exact le_refl 1
                · rw [ite_eq_right hb]; exact zero_le _
              rw [hbr1] at hge
              exact nnq_le_antisymm (prob_le_one _ _) hge
            rw [hR1]; exact prob_le_one _ _
          | none =>
            have hd_mem : d ∈ Ds := hrem d (List.mem_cons_self ..)
            have hsign_eq := signY_depends_on_exp (Y_exp := Y_exp) (Y_hid := Y_hid) hv hpub hd_mem r (be 0 4)
            rw [hsign_eq]
            exact runAdv_coupled hv hseed hpub (k (some (signY p Y_pub Y_exp wctr r (be 0 4) d.toList)))
              (⟨⟨ctx, msg, r, be 0 4⟩, signY p Y_pub Y_exp wctr r (be 0 4) d.toList, d⟩ :: entries)
              ((msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg (be 0 4), d) :: signed)
              rest tbl advQs
              (fun d' hd' => hrem d' (List.mem_cons_of_mem _ hd'))
              (fun kv hkv => by
                rcases List.mem_cons.mp hkv with rfl | hrest
                · rintro ⟨a, hdom, -, hu⟩; exact msgInput_ne_honestInputY hseed hdom hu
                · exact hsigned_nh kv hrest)
              htbl_nh
    · simp only [hctx, ↓reduceIte]
      exact runAdv_coupled hv hseed hpub (k none) entries signed remDs tbl advQs hrem hsigned_nh htbl_nh

/-! ## Step 2: Deterministic extraction (`suf_cma_extraction`) on `IdealOutcome` -/

/-- Structural invariant holding with probability 1 for every outcome `o` of `idealInner`. -/
def IdealOutcomeInv (p : Params) (seed : Bytes) (Y_pub Y_exp : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (Ds : List (Vector UInt8 32)) (Q : Nat)
    (o : IdealOutcome) : Prop :=
  let detI := detIdeal p seed Y_pub Y_exp wctr Ds o.st.signed
  IdealStateInv p seed Y_pub Y_exp wctr Ds Q o.st ∧
  o.vr.logV.length ≤ p.hashCalls ∧
  (∀ u ∈ o.vr.logV, (totalLookup detI o.vr.tblFinal u).isSome = true) ∧
  (o.vr.ok = true →
    verifyGuard p (seed ++ pkRootY p Y_pub) o.st.ctx o.st.sig = true ∧
    let u0 := msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) (parse p o.st.sig).r o.st.ctx o.st.msg (parse p o.st.sig).ctr
    (totalLookup detI o.vr.tblPre u0).isSome = true ∧
    totalLookup detI o.vr.tblPre u0 = totalLookup detI o.vr.tblFinal u0 ∧
    @verifyT (tmpHashModel detI o.vr.tblFinal) p (seed ++ pkRootY p Y_pub) o.st.ctx o.st.msg o.st.sig =
      ⟨o.vr.ok, o.vr.logV⟩)

private theorem idealInner_inv {p : Params} (hv : p.Valid) {seed : Bytes} (hseed : seed.length = 16)
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    {Q q : Nat} (A : Bytes → Adv Q q) (Ds : List (Vector UInt8 32)) :
    prob (idealInner p seed Y_pub Y_exp wctr A Ds)
      (IdealOutcomeInv p seed Y_pub Y_exp wctr Ds Q) = 1 := by
  have hst := runAdvIdeal_inv p seed Y_pub Y_exp wctr Ds (A (seed ++ pkRootY p Y_pub))
    [] [] Ds [] [] false (fun _ => ⟨by simp, List.nodup_nil, rfl, by simp⟩)
  simp only [List.length_nil, Nat.zero_add] at hst
  have hge : prob (runAdvIdeal p seed Y_pub Y_exp wctr Ds (A (seed ++ pkRootY p Y_pub))
        [] [] Ds [] [] false)
      (IdealStateInv p seed Y_pub Y_exp wctr Ds Q) ≤
    prob (idealInner p seed Y_pub Y_exp wctr A Ds)
      (IdealOutcomeInv p seed Y_pub Y_exp wctr Ds Q) := by
    unfold idealInner
    rw [prob_bind]
    unfold prob
    refine expect_le _ fun st => ?_
    by_cases hsi : IdealStateInv p seed Y_pub Y_exp wctr Ds Q st
    · rw [ite_eq_left hsi]
      let detI := detIdeal p seed Y_pub Y_exp wctr Ds st.signed
      have hfin1 : prob (.bind (finishVerify p seed (pkRootY p Y_pub) detI st.ctx st.msg st.sig st.tbl)
            fun vr => .pure ⟨st, vr⟩) (IdealOutcomeInv p seed Y_pub Y_exp wctr Ds Q) = 1 := by
        rw [prob_bind_pure]
        unfold finishVerify
        dsimp only
        cases hg : verifyGuard p (seed ++ pkRootY p Y_pub) st.ctx st.sig with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, prob_pure]
          exact ite_eq_left ⟨hsi, Nat.zero_le _, by simp, fun h => by cases h⟩
        | true =>
          simp only [↓reduceIte]
          have hhc := hashCalls_ge_two hv
          have hbindI : totalLookup detI st.tbl (bindInput p seed) = some (Y_pub .params) := by
            simp [totalLookup, detI, detIdeal_bindInput hv hseed st.signed]
          have hseed'I : ((totalLookup detI st.tbl (bindInput p seed)).getD defaultVec32).toList.take 16 =
              boundSeedY Y_pub := by
            rw [hbindI]; rfl
          rw [hseed'I]
          let u0 := msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) (parse p st.sig).r st.ctx st.msg (parse p st.sig).ctr
          cases hl0 : totalLookup detI st.tbl u0 with
          | some v0 =>
            rw [prob_bind_pure]
            refine evalVerify_invariant p (seed ++ pkRootY p Y_pub) st.ctx st.msg st.sig detI
              (p.hashCalls - 2) 2 st.tbl (by omega) (fun i hi u hget => by
                match i with
                | 0 =>
                  rw [verifyT_log_head0 hseed hg] at hget
                  simp only [Option.some.injEq] at hget; subst hget; rw [hbindI]; rfl
                | 1 =>
                  rw [verifyT_log_head1 hseed hg, boundSeed_tmpHashModel_detIdeal hv hseed] at hget
                  simp only [Option.some.injEq] at hget; subst hget; rw [hl0]; rfl)
              _ (fun ok tblF logV hall hext _ _ hvT => by
                have hlenV : logV.length ≤ p.hashCalls := by
                  have := @verifyT_log_length_le (tmpHashModel detI tblF) p (seed ++ pkRootY p Y_pub) st.ctx st.msg st.sig
                  rwa [hvT] at this
                exact ⟨hsi, hlenV, hall, fun _ => ⟨hg, by rw [hl0]; rfl, hl0.trans (hext u0 v0 hl0).symm, hvT⟩⟩)
          | none =>
            rw [prob_bind]
            rw [← expect_const unifDigestVec 1]
            refine expect_congr unifDigestVec fun v0 => ?_
            rw [prob_bind_pure]
            have hdetI0 : detI u0 = none := by
              unfold totalLookup at hl0
              cases hd : detI u0 with
              | none => rfl | some _ => rw [hd] at hl0; cases hl0
            have hl1 : totalLookup detI ((u0, v0) :: st.tbl) u0 = some v0 := by
              simp [totalLookup, hdetI0, lookupAssoc_cons_eq]
            refine evalVerify_invariant p (seed ++ pkRootY p Y_pub) st.ctx st.msg st.sig detI
              (p.hashCalls - 2) 2 ((u0, v0) :: st.tbl) (by omega) (fun i hi u hget => by
                match i with
                | 0 =>
                  rw [verifyT_log_head0 hseed hg] at hget
                  simp only [Option.some.injEq] at hget; subst hget
                  simp [totalLookup, detI, detIdeal_bindInput hv hseed st.signed]
                | 1 =>
                  rw [verifyT_log_head1 hseed hg, boundSeed_tmpHashModel_detIdeal hv hseed] at hget
                  simp only [Option.some.injEq] at hget; subst hget; rw [hl1]; rfl)
              _ (fun ok tblF logV hall hext _ _ hvT => by
                have hlenV : logV.length ≤ p.hashCalls := by
                  have := @verifyT_log_length_le (tmpHashModel detI tblF) p (seed ++ pkRootY p Y_pub) st.ctx st.msg st.sig
                  rwa [hvT] at this
                exact ⟨hsi, hlenV, hall, fun _ => ⟨hg, by rw [hl1]; rfl, hl1.trans (hext u0 v0 hl1).symm, hvT⟩⟩)
      unfold prob at hfin1
      rw [hfin1]; exact le_refl 1
    · rw [ite_eq_right hsi]; exact zero_le _
  rw [hst] at hge
  exact nnq_le_antisymm (prob_le_one _ _) hge

/-- Maximum byte length across a list of byte strings. -/
private def maxBytesLen : List Bytes → Nat
  | [] => 0
  | x :: xs => max x.length (maxBytesLen xs)

private theorem le_maxBytesLen {xs : List Bytes} {x : Bytes} (hx : x ∈ xs) :
    x.length ≤ maxBytesLen xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [maxBytesLen]
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih hrest) (Nat.le_max_right ..)

private theorem msgInput_length_ge_msg (seed root r ctx msg ctr : Bytes) :
    msg.length ≤ (msgInput seed root r ctx msg ctr).length := by
  simp only [msgInput, tweakInput, List.length_append, List.length_cons, List.length_nil]
  omega

/-- Deterministic extraction on any valid winning outcome of `idealInner`: if `o` satisfies
`IdealOutcomeInv`, wins SUF-CMA (`o.vr.ok = true`, fresh forgery), and neither `EvBadR` nor
`EvBadSec` holds, then `EvTargetCol o ∨ EvForsHit p Ds o` holds. -/
private theorem ideal_win_implies_col_or_fors {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16)
    {Y_pub Y_exp Y_hid : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable p Y_pub wctr) {Ds : List (Vector UInt8 32)}
    (hDs_zero : ∀ d ∈ Ds, zeroOK p d.toList = true) {Q : Nat} {o : IdealOutcome}
    (hinv : IdealOutcomeInv p seed Y_pub Y_exp wctr Ds Q o)
    (hok : o.vr.ok = true)
    (hfresh : isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true)
    (hnR : ¬ EvBadR o)
    (hnSec : ¬ EvBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds o) :
    EvTargetCol p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) o ∨ EvForsHit p Ds o := by
  let Y_sec := mergeSec p Y_pub Ds Y_exp Y_hid
  let seed' := boundSeedY Y_pub
  let root := pkRootY p Y_pub
  let pk := seed ++ root
  let detI := detIdeal p seed Y_pub Y_exp wctr Ds o.st.signed
  have hseed'_len : seed'.length = 16 := boundSeedY_length Y_pub
  have hroot_len : root.length = 16 := pkRootY_length p Y_pub
  have hbadF : o.st.badR = false := by
    cases hb : o.st.badR
    · rfl
    · exact absurd hb hnR
  obtain ⟨⟨-, hstate⟩, -, hlog_ans, hok_inv⟩ := hinv
  obtain ⟨hDs_split, hnd_msg, hsigned_eq, hentries⟩ := hstate hbadF
  obtain ⟨hguard, hu0_pre_is, hu0_pre_eq, hvT_ideal⟩ := hok_inv hok
  -- Pad `o.st.entries` with dummy records using `o.st.remDs` so `qs_full` matches `Ds` 1-to-1
  let M := 1 + maxBytesLen (o.st.msg :: o.vr.logV ++ o.vr.tblFinal.map Prod.fst ++ o.st.signed.map Prod.fst)
  let dummyRec (s : Nat) : SignRecord := ⟨[], List.replicate (M + s) 0, be 0 16, be 0 4⟩
  let dummyInp (s : Nat) : Bytes := msgInput seed' root (be 0 16) [] (List.replicate (M + s) 0) (be 0 4)
  let dummySigned : List (Bytes × Vector UInt8 32) :=
    (List.range o.st.remDs.length).map fun s => (dummyInp s, o.st.remDs.getD s defaultVec32)
  let signedFull := o.st.signed ++ dummySigned
  let qsFull : List SignRecord :=
    (o.st.entries.map (·.record)).reverse ++ (List.range o.st.remDs.length).map dummyRec
  let Hfull : HashModel := mkHashModel p seed skSeed Y_pub Y_sec wctr signedFull o.vr.tblFinal
  have hdummy_len : ∀ s, M ≤ (dummyInp s).length := fun s => by
    have h1 := msgInput_length_ge_msg seed' root (be 0 16) [] (List.replicate (M + s) 0) (be 0 4)
    simp only [List.length_replicate] at h1
    dsimp only [dummyInp]; omega
  have hdummy_not_mem_all : ∀ s u,
      u ∈ o.st.msg :: o.vr.logV ++ o.vr.tblFinal.map Prod.fst ++ o.st.signed.map Prod.fst →
      dummyInp s ≠ u := fun s u hu heq => by
    have hle := le_maxBytesLen hu
    have hge := hdummy_len s
    rw [heq] at hge; omega
  have hdummy_ne_log : ∀ s, ∀ u ∈ o.vr.logV, dummyInp s ≠ u := fun s u hu =>
    hdummy_not_mem_all s u (by simp [hu])
  have hdummy_ne_signed : ∀ s, ∀ kv ∈ o.st.signed, dummyInp s ≠ kv.1 := fun s kv hkv =>
    hdummy_not_mem_all s kv.1 (by simp [List.mem_map_of_mem hkv])
  have hdummy_inj : ∀ s1 s2, dummyInp s1 = dummyInp s2 → s1 = s2 := fun s1 s2 h => by
    have h1 := (msgInput_inj hseed'_len hseed'_len hroot_len hroot_len (be_length 0 16) (be_length 0 16)
      (by simp) (by simp) (be_length 0 4) (be_length 0 4) h).2.2.2.2.1
    have hl := congrArg List.length h1
    simp only [List.length_replicate] at hl; omega
  have hsigned_nodup : (o.st.signed.map Prod.fst).Nodup := by
    rw [hsigned_eq, List.map_map]
    have key : ∀ (es : List SignedEntry),
        (es.map fun e => (e.record.ctx, e.record.msg)).Nodup →
        (∀ e ∈ es, e.record.ctx.length ≤ 255 ∧ e.record.r.length = 16 ∧ e.record.ctr.length = 4) →
        (es.map fun e => msgInput seed' root e.record.r e.record.ctx e.record.msg e.record.ctr).Nodup := by
      intro es
      induction es with
      | nil => intro _ _; exact List.nodup_nil
      | cons e es ih =>
        intro hnd he
        simp only [List.map_cons, List.nodup_cons] at hnd ⊢
        refine ⟨fun hmem => ?_, ih hnd.2 (fun x hx => he x (List.mem_cons_of_mem _ hx))⟩
        rw [List.mem_map] at hmem
        obtain ⟨e', he', heq⟩ := hmem
        have h1 := he e (List.mem_cons_self ..)
        have h2 := he e' (List.mem_cons_of_mem _ he')
        have hinj := msgInput_inj hseed'_len hseed'_len hroot_len hroot_len h2.2.1 h1.2.1 h2.1 h1.1 h2.2.2 h1.2.2 heq
        exact hnd.1 (List.mem_map.mpr ⟨e', he', Prod.ext hinj.2.2.2.1 hinj.2.2.2.2.1⟩)
    exact key o.st.entries hnd_msg (fun e he => let h := hentries e he; ⟨h.1, h.2.1, h.2.2.1⟩)
  have hdummy_nodup : (dummySigned.map Prod.fst).Nodup := by
    simp only [dummySigned, List.map_map]
    exact nodup_map_of_inj List.nodup_range fun _ _ h => hdummy_inj _ _ h
  have hsignedFull_nodup : (signedFull.map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hsigned_nodup, hdummy_nodup, fun a ha b hb hab => ?_⟩
    subst hab
    rw [List.mem_map] at ha hb
    obtain ⟨kv, hkv, rfl⟩ := ha
    simp only [dummySigned, List.mem_map, List.mem_range] at hb
    obtain ⟨⟨_, _⟩, ⟨s, -, hpair⟩, rfl⟩ := hb
    have h1 := congrArg Prod.fst hpair
    exact hdummy_ne_signed s kv hkv h1
  -- Show `Hfull` agrees with `tmpHashModel detI o.vr.tblFinal` on all of `o.vr.logV`
  have hHfull_agree : ∀ u ∈ o.vr.logV,
      (tmpHashModel detI o.vr.tblFinal).sha256 u = Hfull.sha256 u := by
    intro u hu
    have hnh : ¬ IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds u :=
      fun h => hnSec ⟨u, List.mem_append_right _ hu, h⟩
    have hlh := lookupHonest_eq_lookupExposed hv hseed hpub hnh
    change (totalLookup detI o.vr.tblFinal u).getD defaultVec32 =
      mkHashModelFn p seed skSeed Y_pub Y_sec wctr signedFull o.vr.tblFinal u
    simp only [totalLookup, detI, detIdeal, mkHashModelFn]
    dsimp only [Y_sec]
    rw [hlh]
    cases lookupExposed p seed Y_pub Y_exp wctr Ds u with
    | some v => rfl
    | none =>
      cases hs : lookupAssoc o.st.signed u with
      | some v =>
        rw [lookupAssoc_append_left hs]; rfl
      | none =>
        rw [lookupAssoc_append_right hs]
        have hndum : lookupAssoc dummySigned u = none := by
          rw [lookupAssoc_eq_none_iff]
          intro kv hkv heq
          simp only [dummySigned, List.mem_map, List.mem_range] at hkv
          obtain ⟨s, -, rfl⟩ := hkv
          exact hdummy_ne_log s u hu heq
        rw [hndum]
        cases lookupAssoc o.vr.tblFinal u <;> rfl
  have hvT_full : @verifyT Hfull p pk o.st.ctx o.st.msg o.st.sig = ⟨o.vr.ok, o.vr.logV⟩ := by
    have heq := (verifyT_deterministicTrace p pk o.st.ctx o.st.msg o.st.sig).eq_of_agree
      (h1 := tmpHashModel detI o.vr.tblFinal) (h2 := Hfull) (by
        rw [hvT_ideal]; exact hHfull_agree)
    rw [← heq, hvT_ideal]
  have hverify_full : @verify Hfull p (seed ++ @pkRoot Hfull p seed skSeed) o.st.ctx o.st.msg o.st.sig = true := by
    rw [pkRoot_mkHashModel hv hseed]
    unfold verify
    rw [hvT_full, hok]
  -- Match every index `s < qsFull.length` with `Ds[s]`
  have hqs_len : qsFull.length = Ds.length := by
    have h1 := congrArg List.length hDs_split
    simp only [qsFull, List.length_append, List.length_reverse, List.length_map, List.length_range] at h1 ⊢
    exact h1
  have hqs_dig : ∀ s < qsFull.length, ∀ e d, qsFull[s]? = some e → Ds[s]? = some d →
      @SignRecord.digest Hfull p seed skSeed e = d.toList := by
    intro s hs e d he hd
    have hlen_rev : ((o.st.entries.map (·.record)).reverse).length = o.st.entries.length := by simp
    by_cases hlt : s < o.st.entries.length
    · have he' : ((o.st.entries.map (·.record)).reverse)[s]? = some e := by
        simpa [qsFull, List.getElem?_append_left (by omega : s < ((o.st.entries.map (·.record)).reverse).length)] using he
      have hd' : ((o.st.entries.map (·.digest)).reverse)[s]? = some d := by
        rw [← hDs_split, List.getElem?_append_left (by simp; omega)] at hd
        exact hd
      have hidx : o.st.entries.length - 1 - s < o.st.entries.length := by omega
      have he_orig : o.st.entries[o.st.entries.length - 1 - s].record = e := by
        rw [List.getElem?_reverse (by simp; omega), List.length_map, List.getElem?_map,
          List.getElem?_eq_getElem hidx, Option.map_some, Option.some.injEq] at he'
        exact he'
      have hd_orig : o.st.entries[o.st.entries.length - 1 - s].digest = d := by
        rw [List.getElem?_reverse (by simp; omega), List.length_map, List.getElem?_map,
          List.getElem?_eq_getElem hidx, Option.map_some, Option.some.injEq] at hd'
        exact hd'
      let ent := o.st.entries[o.st.entries.length - 1 - s]
      have hent_mem : ent ∈ o.st.entries := List.getElem_mem hidx
      have hpair_mem : (msgInput seed' root ent.record.r ent.record.ctx ent.record.msg ent.record.ctr, ent.digest) ∈ signedFull := by
        refine List.mem_append_left _ ?_
        rw [hsigned_eq]
        exact List.mem_map_of_mem hent_mem
      have hlook := lookupAssoc_of_nodup_mem hsignedFull_nodup hpair_mem
      unfold SignRecord.digest hash
      rw [boundSeed_mkHashModel hv hseed, pkRoot_mkHashModel hv hseed]
      have hsha : Hfull.sha256 (msgInput seed' root e.r e.ctx e.msg e.ctr) = d := by
        rw [← he_orig, ← hd_orig]
        rw [mkHashModel_of_not_honest (fun a hdom => msgInput_ne_honestInputY hseed hdom)]
        rw [hlook]
      rw [hsha]
    · have hs_rem : s - o.st.entries.length < o.st.remDs.length := by
        have := congrArg List.length hDs_split
        simp only [List.length_append, List.length_reverse, List.length_map] at this
        omega
      have he' : ((List.range o.st.remDs.length).map dummyRec)[s - o.st.entries.length]? = some e := by
        simpa [qsFull, List.getElem?_append_right (by omega : ((o.st.entries.map (·.record)).reverse).length ≤ s),
          hlen_rev] using he
      rw [List.getElem?_map, List.getElem?_range hs_rem, Option.map_some, Option.some.injEq] at he'
      have hd' : o.st.remDs[s - o.st.entries.length]? = some d := by
        rw [← hDs_split, List.getElem?_append_right (by simp; omega)] at hd
        simpa using hd
      have hgetD : o.st.remDs.getD (s - o.st.entries.length) defaultVec32 = d := by
        rw [List.getD_eq_getElem?_getD, hd']; rfl
      have hpair_mem : (dummyInp (s - o.st.entries.length), d) ∈ signedFull := by
        refine List.mem_append_right _ ?_
        rw [← hgetD]
        exact List.mem_map.mpr ⟨s - o.st.entries.length, List.mem_range.mpr hs_rem, rfl⟩
      have hlook := lookupAssoc_of_nodup_mem hsignedFull_nodup hpair_mem
      unfold SignRecord.digest hash
      rw [boundSeed_mkHashModel hv hseed, pkRoot_mkHashModel hv hseed]
      have hsha : Hfull.sha256 (msgInput seed' root e.r e.ctx e.msg e.ctr) = d := by
        rw [← he']
        rw [mkHashModel_of_not_honest (fun a hdom => msgInput_ne_honestInputY hseed hdom)]
        rw [hlook]
      rw [hsha]
  -- `TranscriptValid` for `qsFull` under `Hfull`
  have htr_valid : @TranscriptValid Hfull p seed skSeed wctr qsFull := by
    intro e he
    obtain ⟨s, hs, hget⟩ := List.getElem_of_mem he
    have hsD : s < Ds.length := hqs_len ▸ hs
    have hdig_s := hqs_dig s hs e Ds[s] (by rw [List.getElem?_eq_getElem hs, hget]) (List.getElem?_eq_getElem hsD)
    have hfields : e.ctx.length ≤ 255 ∧ e.r.length = 16 ∧ e.ctr.length = 4 := by
      simp only [qsFull, List.mem_append, List.mem_reverse, List.mem_map, List.mem_range] at he
      rcases he with ⟨ent, hent, rfl⟩ | ⟨k, -, rfl⟩
      · have h := hentries ent hent; exact ⟨h.1, h.2.1, h.2.2.1⟩
      · exact ⟨by simp [dummyRec], be_length 0 16, be_length 0 4⟩
    refine ⟨hfields.1, hfields.2.1, hfields.2.2, ?_, ?_⟩
    · rw [hdig_s]; exact hDs_zero Ds[s] (List.getElem_mem hsD)
    · intro j hj
      have hleaf_lt : (@SignRecord.leaf Hfull p seed skSeed e) < 2 ^ p.h := leafIndex_lt p _
      have hs_le : (p.heights.take j).sum ≤ p.h := by
        unfold Params.h
        have := congrArg List.sum (List.take_append_drop j p.heights)
        rw [List.sum_append] at this; omega
      let g := (@SignRecord.leaf Hfull p seed skSeed e) / 2 ^ (p.heights.take j).sum
      have hg_lt : g < 2 ^ (p.h - (p.heights.take j).sum) := by
        apply Nat.div_lt_of_lt_mul
        rw [← Nat.pow_add, Nat.add_sub_of_le hs_le]
        exact hleaf_lt
      dsimp only
      rw [boundSeed_mkHashModel hv hseed, honestP_mkHashModel hv hseed hj hg_lt]
      have hp_ok := hpub j hj g hg_lt
      refine ⟨hp_ok.1, ?_⟩
      have hdom5 : IsKeyDomain p (.wotsDigest j g) := ⟨⟨hj, hg_lt⟩, fun h => by cases h⟩
      have hwd := mkHashModel_honestInputY hv hseed skSeed Y_pub Y_sec wctr signedFull o.vr.tblFinal hdom5
      have hval : (@hash Hfull (wotsDigestInput seed' j g (honestPY p Y_pub j g)
            (wctr j g (honestPY p Y_pub j g)))).val =
          (Y_pub (.wotsDigest j g)).toList := by
        simpa [hash, wotsDigestInput, honestInputY, honestPayloadY, combineY, isSecAdrs, seed'] using
          congrArg Vector.toList hwd
      rw [hval]
      exact hp_ok.2
  -- Freshness against `qsFull`
  have hfresh_full : ∀ e ∈ qsFull,
      (o.st.ctx, o.st.msg, o.st.sig) ≠ (e.ctx, e.msg, (@SignRecord.sig Hfull p seed skSeed wctr e).bytes) := by
    intro e he heq
    simp only [qsFull, List.mem_append, List.mem_reverse, List.mem_map, List.mem_range] at he
    rcases he with ⟨ent, hent, rfl⟩ | ⟨s, -, rfl⟩
    · have hpair_mem : (msgInput seed' root ent.record.r ent.record.ctx ent.record.msg ent.record.ctr, ent.digest) ∈ signedFull := by
        refine List.mem_append_left _ ?_
        rw [hsigned_eq]; exact List.mem_map_of_mem hent
      have hsha : Hfull.sha256 (msgInput seed' root ent.record.r ent.record.ctx ent.record.msg ent.record.ctr) = ent.digest := by
        rw [mkHashModel_of_not_honest (fun a hdom => msgInput_ne_honestInputY hseed hdom),
          lookupAssoc_of_nodup_mem hsignedFull_nodup hpair_mem]
      have hsig_eq : @SignRecord.sig Hfull p seed skSeed wctr ent.record = ent.parts := by
        unfold SignRecord.sig
        rw [sign_mkHashModel hv hseed hsha]
        have hd_mem : ent.digest ∈ Ds := by
          rw [← hDs_split]
          exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_map_of_mem hent))
        rw [signY_depends_on_exp hv hpub hd_mem]
        exact (hentries ent hent).2.2.2.symm
      rw [hsig_eq] at heq
      simp only [Prod.mk.injEq] at heq
      simp only [isFreshForgery, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        beq_eq_false_iff_ne] at hfresh
      have hf := hfresh ent hent
      rcases hf with (h1 | h2) | h3
      · exact h1 heq.1
      · exact h2 heq.2.1
      · exact h3 heq.2.2
    · simp only [Prod.mk.injEq] at heq
      have hmsg_le : o.st.msg.length ≤ maxBytesLen (o.st.msg :: o.vr.logV ++ o.vr.tblFinal.map Prod.fst ++ o.st.signed.map Prod.fst) :=
        le_maxBytesLen (by simp)
      have hl := congrArg List.length heq.2.1
      simp only [dummyRec, List.length_replicate] at hl
      omega
  -- Invoke deterministic forgery extraction: `BSlhDsa128.Security.suf_cma_extraction`.
  have hvalid : p.valid = true := by
    simp only [verifyGuard, Bool.and_eq_true] at hguard
    exact hguard.1.1.1
  have hextract := @suf_cma_extraction Hfull p hvalid seed skSeed hseed wctr qsFull htr_valid
    o.st.ctx o.st.msg o.st.sig hverify_full hfresh_full
  have hlog_full : (@verifyT Hfull p (seed ++ @pkRoot Hfull p seed skSeed) o.st.ctx o.st.msg o.st.sig).log = o.vr.logV := by
    rw [pkRoot_mkHashModel hv hseed, hvT_full]
  rw [hlog_full] at hextract
  rcases hextract with hcol | hwots | hfors | hsub
  · -- Event (a): `TargetCollision` → `EvTargetCol`
    left
    obtain ⟨a, x, y, hdom_a, hhon, hne, hu_mem, hcoll⟩ := hcol
    rw [boundSeed_mkHashModel hv hseed] at hhon hu_mem hcoll
    have ha_ne6 : a ≠ .msgDigest := by
      intro h6; subst h6; simp [honestPayload] at hhon
    have ha_ne9 : a ≠ .params := by
      intro h9; subst h9; simp [honestPayload] at hhon
    have hkd : IsKeyDomain p a := ⟨hdom_a, ha_ne6⟩
    have hy_eq : y = honestPayloadY p skSeed Y_pub Y_sec wctr a := by
      rw [honestPayload_mkHashModel hv hseed hkd ha_ne9, Option.some.injEq] at hhon
      exact hhon.symm
    subst hy_eq
    have hu_not_hon : ∀ a', IsKeyDomain p a' →
        tweakInput seed' a x ≠ honestInputY p seed skSeed Y_pub Y_sec wctr a' := by
      intro a' hkd' heq
      cases a' with
      | params =>
        exact tweakInput_ne_bindInput (hseed'_len.trans hseed.symm) ha_ne9 heq
      | wotsHash _ _ _ _ | wotsPk _ _ | tree _ _ _ _ | forsTree _ _ _ | wotsDigest _ _
      | msgDigest | wotsPrf _ _ _ | forsPrf _ _ =>
        obtain ⟨rfl, hxy⟩ := tweakInput_inDomain_inj hv hdom_a hkd'.1 heq
        exact hne hxy
    have hu_not_signed : lookupAssoc o.st.signed (tweakInput seed' a x) = none := by
      rw [lookupAssoc_eq_none_iff]
      intro kv hkv heq
      rw [hsigned_eq, List.mem_map] at hkv
      obtain ⟨ent, -, rfl⟩ := hkv
      exact tweakInput_ne_of_type_ne (a := .msgDigest) (b := a) rfl (by
        cases a with
        | msgDigest => exact absurd rfl ha_ne6
        | params => exact absurd rfl ha_ne9
        | wotsHash _ _ _ _ | wotsPk _ _ | tree _ _ _ _ | forsTree _ _ _
        | wotsDigest _ _ | wotsPrf _ _ _ | forsPrf _ _ =>
          simp [Adrs.type, Adrs.fields]) heq
    have hu_not_exp : lookupExposed p seed Y_pub Y_exp wctr Ds (tweakInput seed' a x) = none := by
      have hnh : ¬ IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds (tweakInput seed' a x) :=
        fun h => hnSec ⟨_, List.mem_append_right _ hu_mem, h⟩
      rw [← lookupHonest_eq_lookupExposed hv hseed hpub hnh, lookupHonest_eq_none_iff]
      exact hu_not_hon
    dsimp only [seed'] at hu_not_exp hu_not_signed
    have hu_ans := hlog_ans _ hu_mem
    simp only [totalLookup, detIdeal, hu_not_exp, hu_not_signed] at hu_ans
    cases hl : lookupAssoc o.vr.tblFinal (tweakInput (boundSeedY Y_pub) a x) with
    | none => simp [hl] at hu_ans
    | some v =>
      have hmem_tbl := lookupAssoc_eq_some_mem hl
      have hsha_u : Hfull.sha256 (tweakInput (boundSeedY Y_pub) a x) = v := by
        rw [← hHfull_agree _ hu_mem]
        change (totalLookup detI o.vr.tblFinal (tweakInput (boundSeedY Y_pub) a x)).getD defaultVec32 = v
        simp [totalLookup, detI, detIdeal, hu_not_exp, hu_not_signed, hl]
      have hsha_y : Hfull.sha256 (tweakInput (boundSeedY Y_pub) a (honestPayloadY p skSeed Y_pub Y_sec wctr a)) =
          combineY Y_pub Y_sec a := by
        rw [← honestInputY_of_ne_params ha_ne9]
        exact mkHashModel_honestInputY hv hseed skSeed Y_pub Y_sec wctr signedFull o.vr.tblFinal hkd
      have htr_eq : v.toList.take 16 = (combineY Y_pub Y_sec a).toList.take 16 := by
        have hc := hcoll.2
        unfold trunc at hc
        rw [hsha_u, hsha_y] at hc
        exact hc
      exact ⟨(tweakInput (boundSeedY Y_pub) a x, v), hmem_tbl, a, x, hkd, ha_ne9, rfl, htr_eq⟩
  · -- Event (b): `WotsPreimage` → contradicts `hnSec`
    exact absurd (let ⟨u, hu, hhid⟩ := wotsPreimage_implies_hidden hv hseed hqs_len hqs_dig hwots
      ⟨u, List.mem_append_right _ hu, hhid⟩) hnSec
  · -- Event (c): `ForsPreimage` → contradicts `hnSec`
    exact absurd (let ⟨u, hu, hhid⟩ := forsPreimage_implies_hidden hv hseed hqs_len hqs_dig hfors
      ⟨u, List.mem_append_right _ hu, hhid⟩) hnSec
  · -- Event (d): `ForsSubsetHit` → `EvForsHit`
    right
    unfold ForsSubsetHit at hsub
    rw [boundSeed_mkHashModel hv hseed, pkRoot_mkHashModel hv hseed] at hsub
    obtain ⟨hfresh_inp, hz_ok, hall_open⟩ := hsub
    let u0 := msgInput seed' (pkRootY p Y_pub) (parse p o.st.sig).r o.st.ctx o.st.msg (parse p o.st.sig).ctr
    have hu0_not_exp : lookupExposed p seed Y_pub Y_exp wctr Ds u0 = none := by
      have hnh : ¬ IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds u0 :=
        fun ⟨a, hkd, _, hu⟩ => msgInput_ne_honestInputY hseed hkd hu
      rw [← lookupHonest_eq_lookupExposed hv hseed hpub hnh, lookupHonest_eq_none_iff]
      intro a hkd; exact msgInput_ne_honestInputY hseed hkd
    have hu0_not_signed : lookupAssoc o.st.signed u0 = none := by
      rw [lookupAssoc_eq_none_iff]
      intro kv hkv heq
      rw [hsigned_eq, List.mem_map] at hkv
      obtain ⟨ent, hent, rfl⟩ := hkv
      have hmem_qs : ent.record ∈ qsFull :=
        List.mem_append_left _ (List.mem_reverse.mpr (List.mem_map_of_mem hent))
      exact hfresh_inp ent.record hmem_qs heq.symm
    have hu0_not_signedFull : lookupAssoc signedFull u0 = none := by
      rw [lookupAssoc_append_right hu0_not_signed, lookupAssoc_eq_none_iff]
      intro kv hkv heq
      simp only [dummySigned, List.mem_map, List.mem_range] at hkv
      obtain ⟨s, hs, rfl⟩ := hkv
      have hmem_qs : dummyRec s ∈ qsFull :=
        List.mem_append_right _ (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩)
      exact hfresh_inp (dummyRec s) hmem_qs heq.symm
    dsimp only [u0, seed'] at hu0_not_exp hu0_not_signed hu0_not_signedFull
    simp only [totalLookup, detIdeal, hu0_not_exp, hu0_not_signed] at hu0_pre_is hu0_pre_eq
    cases hl0 : lookupAssoc o.vr.tblPre u0 with
    | none =>
      dsimp only [u0, seed'] at hl0
      simp [hl0] at hu0_pre_is
    | some v0 =>
      have hlF : lookupAssoc o.vr.tblFinal u0 = some v0 := by
        dsimp only [u0, seed'] at hl0 ⊢
        rw [← hu0_pre_eq, hl0]
      have hsha0 : Hfull.sha256 u0 = v0 := by
        rw [mkHashModel_of_not_honest (fun a hkd => msgInput_ne_honestInputY hseed hkd),
          hu0_not_signedFull, hlF]
      dsimp only [u0, seed'] at hsha0
      refine ⟨(u0, v0), lookupAssoc_eq_some_mem hl0, ?_⟩
      unfold digestHit
      rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · simpa [hash, hsha0] using hz_ok
      · rw [List.all_eq_true]
        intro i hi
        rw [List.mem_range] at hi
        obtain ⟨e, he_qs, hleaf_e, hfors_e⟩ := hall_open i hi
        obtain ⟨s, hs, hget_e⟩ := List.getElem_of_mem he_qs
        have hsD : s < Ds.length := hqs_len ▸ hs
        have hdig_e := hqs_dig s hs e Ds[s] (by rw [List.getElem?_eq_getElem hs, hget_e]) (List.getElem?_eq_getElem hsD)
        unfold trOpened
        rw [List.any_eq_true]
        refine ⟨digestToPair p Ds[s], List.mem_map_of_mem (List.getElem_mem hsD), ?_⟩
        simp only [digestToPair, Bool.and_eq_true, beq_iff_eq]
        unfold SignRecord.leaf at hleaf_e
        rw [hdig_e] at hleaf_e hfors_e
        simpa [hash, hsha0] using And.intro hleaf_e hfors_e

/-! ## Step 3: Exact probability bounds for the four bad events -/

/-- Decidable check whether `u` has the exact form `msgInput seed root r ctx msg ctr` for some
16-byte `r` and 4-byte `ctr`. -/
def isMsgInputFor (seed root ctx msg u : Bytes) : Bool :=
  u.length == 66 + ctx.length + msg.length &&
  u == msgInput seed root (slice u 28 16) ctx msg (u.drop (62 + ctx.length + msg.length))

theorem isMsgInputFor_of_eq {seed root r ctx msg ctr : Bytes}
    (hs : seed.length = 16) (hroot : root.length = 16) (hr : r.length = 16) (hc : ctr.length = 4) :
    isMsgInputFor seed root ctx msg (msgInput seed root r ctx msg ctr) = true := by
  have hpre : (seed ++ Adrs.msgDigest.encode ++ (r ++ root ++ [0, UInt8.ofNat ctx.length] ++ ctx ++ msg)).length =
      62 + ctx.length + msg.length := by
    simp only [List.length_append, List.length_cons, List.length_nil, hs, Adrs.encode_length, hr, hroot]
    omega
  have hlen : (msgInput seed root r ctx msg ctr).length = 66 + ctx.length + msg.length := by
    simp only [msgInput, tweakInput, List.length_append, List.length_cons, List.length_nil,
      hs, Adrs.encode_length, hr, hroot, hc]
    omega
  have hdrop : (msgInput seed root r ctx msg ctr).drop (62 + ctx.length + msg.length) = ctr := by
    unfold msgInput tweakInput
    have heq : seed ++ Adrs.msgDigest.encode ++ (r ++ root ++ [0, UInt8.ofNat ctx.length] ++ ctx ++ msg ++ ctr) =
        (seed ++ Adrs.msgDigest.encode ++ (r ++ root ++ [0, UInt8.ofNat ctx.length] ++ ctx ++ msg)) ++ ctr := by
      simp only [List.append_assoc]
    rw [heq, List.drop_left' hpre]
  simp only [isMsgInputFor, hlen, beq_self_eq_true, Bool.true_and, beq_iff_eq]
  rw [slice_msgInput_r hs hr, hdrop]

theorem isMsgInputFor_disj {seed root ctx1 msg1 ctx2 msg2 u : Bytes}
    (hs : seed.length = 16) (hroot : root.length = 16)
    (hc1 : ctx1.length ≤ 255) (hc2 : ctx2.length ≤ 255)
    (h1 : isMsgInputFor seed root ctx1 msg1 u = true)
    (h2 : isMsgInputFor seed root ctx2 msg2 u = true) :
    ctx1 = ctx2 ∧ msg1 = msg2 := by
  simp only [isMsgInputFor, Bool.and_eq_true, beq_iff_eq] at h1 h2
  have hr1 : (slice u 28 16).length = 16 := by simp [slice]; omega
  have hr2 : (slice u 28 16).length = 16 := hr1
  have hct1 : (u.drop (62 + ctx1.length + msg1.length)).length = 4 := by simp; omega
  have hct2 : (u.drop (62 + ctx2.length + msg2.length)).length = 4 := by simp; omega
  have hinj := msgInput_inj hs hs hroot hroot hr1 hr2 hc1 hc2 hct1 hct2 (h1.2.symm.trans h2.2)
  exact ⟨hinj.2.2.2.1, hinj.2.2.2.2.1⟩

/-- Bound 1 (`BadR`): potential-function induction giving `≤ Q / 2^128` (independent of `q`!). -/
private theorem runAdvIdeal_badR_le {p : Params} {seed : Bytes} (hseed : seed.length = 16)
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (Ds : List (Vector UInt8 32)) :
    ∀ {Q q : Nat} (A : Adv Q q) (entries : List SignedEntry)
      (signed : List (Bytes × Vector UInt8 32)) (remDs : List (Vector UInt8 32))
      (tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes),
      (∀ e ∈ entries, e.record.ctx.length ≤ 255) →
      let seed' := boundSeedY Y_pub
      let root := pkRootY p Y_pub
      let remTbl := tbl.filter fun kv => entries.all fun e => !isMsgInputFor seed' root e.record.ctx e.record.msg kv.1
      prob (runAdvIdeal p seed Y_pub Y_exp wctr Ds A entries signed remDs tbl advQs false)
        (fun st => st.badR = true) ≤
      ofFrac (remTbl.length + Q) (2 ^ 128) (Nat.two_pow_pos 128)
  | _, _, .output .., _, _, _, _, _, _ => by
    simp only [runAdvIdeal, prob_pure]
    rw [ite_eq_right (by decide)]
    exact zero_le _
  | Q + 1, _, .hashQuery u k, entries, signed, remDs, tbl, advQs, hent => by
    let seed' := boundSeedY Y_pub
    let root := pkRootY p Y_pub
    let remTbl := tbl.filter fun kv => entries.all fun e => !isMsgInputFor seed' root e.record.ctx e.record.msg kv.1
    simp only [runAdvIdeal]
    split
    · refine le_trans (runAdvIdeal_badR_le hseed Y_pub Y_exp wctr Ds (k _) entries signed remDs tbl (u :: advQs) hent) ?_
      rw [le_iff]; exact Nat.mul_le_mul_right _ (by omega)
    · refine prob_bind_le unifDigestVec _ _ _ fun v => ?_
      refine le_trans (runAdvIdeal_badR_le hseed Y_pub Y_exp wctr Ds (k v) entries signed remDs ((u, v) :: tbl) (u :: advQs) hent) ?_
      have hlen : (((u, v) :: tbl).filter fun kv =>
          entries.all fun e => !isMsgInputFor seed' root e.record.ctx e.record.msg kv.1).length ≤ remTbl.length + 1 := by
        simp only [List.filter_cons]
        split <;> simp [remTbl]
      dsimp only [remTbl, seed', root] at hlen
      rw [le_iff]
      exact Nat.mul_le_mul_right _ (by omega)
  | Q, q + 1, .signQuery ctx msg k, entries, signed, remDs, tbl, advQs, hent => by
    let seed' := boundSeedY Y_pub
    let root := pkRootY p Y_pub
    let remTbl := tbl.filter fun kv => entries.all fun e => !isMsgInputFor seed' root e.record.ctx e.record.msg kv.1
    have hseed'_len : seed'.length = 16 := boundSeedY_length Y_pub
    have hroot_len : root.length = 16 := pkRootY_length p Y_pub
    unfold runAdvIdeal; dsimp only
    split
    · rename_i hctx
      cases hl : lookupEntry entries ctx msg with
      | some e =>
        exact runAdvIdeal_badR_le hseed Y_pub Y_exp wctr Ds (k (some e.parts)) entries signed remDs tbl advQs hent
      | none =>
        cases remDs with
        | nil =>
          exact runAdvIdeal_badR_le hseed Y_pub Y_exp wctr Ds (k none) entries signed [] tbl advQs hent
        | cons d rest =>
          let hitTbl := remTbl.filter fun kv => isMsgInputFor seed' root ctx msg kv.1
          let nextRemTbl := remTbl.filter fun kv => !isMsgInputFor seed' root ctx msg kv.1
          have hsplit_len : hitTbl.length + nextRemTbl.length = remTbl.length := by
            have key : ∀ (xs : List (Bytes × Vector UInt8 32)) (P : Bytes × Vector UInt8 32 → Bool),
                (xs.filter P).length + (xs.filter fun x => !P x).length = xs.length := by
              intro xs P
              induction xs with
              | nil => rfl
              | cons x xs ih =>
                simp only [List.filter_cons]
                cases P x <;> simp <;> omega
            exact key remTbl (fun kv => isMsgInputFor seed' root ctx msg kv.1)
          have hnext_eq : ∀ (r : Bytes) (parts : SigParts), (tbl.filter fun kv =>
              (⟨⟨ctx, msg, r, be 0 4⟩, parts, d⟩ :: entries).all
                fun e => !isMsgInputFor seed' root e.record.ctx e.record.msg kv.1) = nextRemTbl := fun r parts => by
            simp only [nextRemTbl, remTbl, List.filter_filter]
            refine List.filter_congr fun kv _ => ?_
            simp [List.all_cons]
          have hhit_le : prob unifSecret (fun r =>
              r.length = 16 ∧ (lookupAssoc tbl (msgInput seed' root r ctx msg (be 0 4))).isSome = true) ≤
              ofFrac hitTbl.length (2 ^ 128) (Nat.two_pow_pos 128) := by
            have hsub : prob unifSecret (fun r =>
                  r.length = 16 ∧ (lookupAssoc tbl (msgInput seed' root r ctx msg (be 0 4))).isSome = true) ≤
                prob unifSecret (fun r => ∃ kv ∈ hitTbl, r = slice kv.1 28 16) := by
              refine prob_mono unifSecret fun r ⟨hr, his⟩ => ?_
              cases hl' : lookupAssoc tbl (msgInput seed' root r ctx msg (be 0 4)) with
              | none => simp [hl'] at his
              | some v =>
                have hmem_tbl := lookupAssoc_eq_some_mem hl'
                have his_m := isMsgInputFor_of_eq (r := r) (ctx := ctx) (msg := msg) (ctr := be 0 4)
                  hseed'_len hroot_len hr (be_length 0 4)
                have hmem_rem : (msgInput seed' root r ctx msg (be 0 4), v) ∈ remTbl := by
                  rw [List.mem_filter]
                  refine ⟨hmem_tbl, ?_⟩
                  rw [List.all_eq_true]
                  intro e he
                  simp only [Bool.not_eq_true']
                  cases hmatch : isMsgInputFor seed' root e.record.ctx e.record.msg (msgInput seed' root r ctx msg (be 0 4)) with
                  | false => rfl
                  | true =>
                    obtain ⟨hc_eq, hm_eq⟩ := isMsgInputFor_disj hseed'_len hroot_len (hent e he) hctx hmatch his_m
                    have hnone := List.find?_eq_none.mp hl e he
                    simp [hc_eq, hm_eq] at hnone
                have hmem_hit : (msgInput seed' root r ctx msg (be 0 4), v) ∈ hitTbl := by
                  rw [List.mem_filter]; exact ⟨hmem_rem, his_m⟩
                exact ⟨_, hmem_hit, (slice_msgInput_r hseed'_len hr).symm⟩
            refine le_trans hsub ?_
            have hub := prob_exists_list_le unifSecret hitTbl (fun kv r => r = slice kv.1 28 16)
              (ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) (fun kv _ => prob_unifSecret_eq_le (slice kv.1 28 16))
            refine le_trans hub ?_
            change ofFrac hitTbl.length 1 _ * ofFrac 1 (2 ^ 128) _ ≤ ofFrac hitTbl.length (2 ^ 128) _
            rw [mul_ofFrac, le_iff]
            simp only [Nat.mul_one, Nat.one_mul]
            exact Nat.le_refl _
          have hstep : prob (.bind unifSecret fun r =>
                match lookupAssoc tbl (msgInput seed' root r ctx msg (be 0 4)) with
                | some _ => runAdvIdeal p seed Y_pub Y_exp wctr Ds (k none) entries signed rest tbl advQs true
                | none =>
                  let parts := signY p Y_pub Y_exp wctr r (be 0 4) d.toList
                  let entry : SignedEntry := ⟨⟨ctx, msg, r, be 0 4⟩, parts, d⟩
                  runAdvIdeal p seed Y_pub Y_exp wctr Ds (k (some parts))
                    (entry :: entries) ((msgInput seed' root r ctx msg (be 0 4), d) :: signed) rest tbl advQs false)
                (fun st => st.badR = true) ≤
              prob unifSecret (fun r => r.length = 16 ∧ (lookupAssoc tbl (msgInput seed' root r ctx msg (be 0 4))).isSome = true) +
              ofFrac (nextRemTbl.length + Q) (2 ^ 128) (Nat.two_pow_pos 128) := by
            rw [prob_bind]
            have hbound : ∀ r : Bytes, r.length = 16 →
                prob (match lookupAssoc tbl (msgInput seed' root r ctx msg (be 0 4)) with
                  | some _ => runAdvIdeal p seed Y_pub Y_exp wctr Ds (k none) entries signed rest tbl advQs true
                  | none =>
                    let parts := signY p Y_pub Y_exp wctr r (be 0 4) d.toList
                    let entry : SignedEntry := ⟨⟨ctx, msg, r, be 0 4⟩, parts, d⟩
                    runAdvIdeal p seed Y_pub Y_exp wctr Ds (k (some parts))
                      (entry :: entries) ((msgInput seed' root r ctx msg (be 0 4), d) :: signed) rest tbl advQs false)
                  (fun st => st.badR = true) ≤
                @ite NNQ (r.length = 16 ∧ (lookupAssoc tbl (msgInput seed' root r ctx msg (be 0 4))).isSome = true)
                  (Classical.propDecidable _) 1 0 +
                ofFrac (nextRemTbl.length + Q) (2 ^ 128) (Nat.two_pow_pos 128) := fun r hr => by
              cases hl' : lookupAssoc tbl (msgInput seed' root r ctx msg (be 0 4)) with
              | some v =>
                have hcond : r.length = 16 ∧ (some v).isSome = true := ⟨hr, rfl⟩
                rw [ite_eq_left hcond]
                exact le_trans (prob_le_one _ _) (le_add_right 1 _)
              | none =>
                have hrec := runAdvIdeal_badR_le (p := p) hseed Y_pub Y_exp wctr Ds
                  (k (some (signY p Y_pub Y_exp wctr r (be 0 4) d.toList)))
                  (⟨⟨ctx, msg, r, be 0 4⟩, signY p Y_pub Y_exp wctr r (be 0 4) d.toList, d⟩ :: entries)
                  ((msgInput seed' root r ctx msg (be 0 4), d) :: signed) rest tbl advQs
                  (fun e he => by
                    rcases List.mem_cons.mp he with rfl | hrest
                    · exact hctx
                    · exact hent e hrest)
                dsimp only at hrec
                rw [hnext_eq] at hrec
                exact le_trans hrec (le_add_left _ _)
            have hle_exp : expect unifSecret (fun r =>
                  prob (match lookupAssoc tbl (msgInput seed' root r ctx msg (be 0 4)) with
                    | some _ => runAdvIdeal p seed Y_pub Y_exp wctr Ds (k none) entries signed rest tbl advQs true
                    | none =>
                      let parts := signY p Y_pub Y_exp wctr r (be 0 4) d.toList
                      let entry : SignedEntry := ⟨⟨ctx, msg, r, be 0 4⟩, parts, d⟩
                      runAdvIdeal p seed Y_pub Y_exp wctr Ds (k (some parts))
                        (entry :: entries) ((msgInput seed' root r ctx msg (be 0 4), d) :: signed) rest tbl advQs false)
                    (fun st => st.badR = true)) ≤
                expect unifSecret (fun r =>
                  @ite NNQ (r.length = 16 ∧ (lookupAssoc tbl (msgInput seed' root r ctx msg (be 0 4))).isSome = true)
                    (Classical.propDecidable _) 1 0 +
                  ofFrac (nextRemTbl.length + Q) (2 ^ 128) (Nat.two_pow_pos 128)) := by
              unfold unifSecret
              rw [expect_bind, expect_bind]
              refine expect_le _ fun N => ?_
              rw [expect_pure, expect_pure]
              exact hbound (be N.val 16) (be_length N.val 16)
            rw [expect_add, expect_const] at hle_exp
            exact hle_exp
          calc _ ≤ prob unifSecret (fun r => r.length = 16 ∧ (lookupAssoc tbl (msgInput seed' root r ctx msg (be 0 4))).isSome = true) +
                  ofFrac (nextRemTbl.length + Q) (2 ^ 128) (Nat.two_pow_pos 128) := hstep
            _ ≤ ofFrac hitTbl.length (2 ^ 128) (Nat.two_pow_pos 128) +
                  ofFrac (nextRemTbl.length + Q) (2 ^ 128) (Nat.two_pow_pos 128) :=
                add_le_add hhit_le (le_refl _)
            _ = ofFrac (hitTbl.length + (nextRemTbl.length + Q)) (2 ^ 128) (Nat.two_pow_pos 128) := add_ofFrac_same
            _ = ofFrac (remTbl.length + Q) (2 ^ 128) (Nat.two_pow_pos 128) := by
                rw [← Nat.add_assoc, hsplit_len]
    · exact runAdvIdeal_badR_le hseed Y_pub Y_exp wctr Ds (k none) entries signed remDs tbl advQs hent

/-- Bound 1 specialized to `idealInner`: `Pr[EvBadR] ≤ Q / 2^128`. -/
private theorem prob_ideal_badR_le {p : Params} {seed : Bytes} (hseed : seed.length = 16)
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    {Q q : Nat} (A : Bytes → Adv Q q) (Ds : List (Vector UInt8 32)) :
    prob (idealInner p seed Y_pub Y_exp wctr A Ds) EvBadR ≤
      ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) := by
  unfold idealInner EvBadR
  rw [prob_bind]
  have hinner : ∀ st : GameState,
      prob (.bind (finishVerify p seed (pkRootY p Y_pub)
        (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
        st.ctx st.msg st.sig st.tbl) fun vr => .pure (IdealOutcome.mk st vr)) (fun o => o.st.badR = true) =
      @ite NNQ (st.badR = true) (Classical.propDecidable _) 1 0 := fun st => by
    rw [prob_bind_pure]
    unfold prob
    by_cases hb : st.badR = true
    · rw [ite_eq_left hb]
      calc expect _ _
          = expect _ (fun _ => 1) := expect_congr _ fun _ => ite_eq_left hb
        _ = 1 := expect_const _ 1
    · rw [ite_eq_right hb]
      calc expect _ _
          = expect _ (fun _ => 0) := expect_congr _ fun _ => ite_eq_right hb
        _ = 0 := expect_zero _
  rw [expect_congr _ hinner]
  have h := runAdvIdeal_badR_le (p := p) hseed Y_pub Y_exp wctr Ds (A (seed ++ pkRootY p Y_pub))
    [] [] Ds [] [] (by simp)
  dsimp only at h
  simp only [List.filter_nil, List.length_nil, Nat.zero_add] at h
  exact h

/-- Bound 3 helper: a single fresh uniform digest hits `HitsTargetCol` with probability `≤ 2^(−128)`. -/
theorem prob_unifDigestVec_hitsTargetCol_le {p : Params} (hv : p.Valid)
    (Y_pub Y_sec : Adrs → Vector UInt8 32) (u : Bytes) :
    prob unifDigestVec (fun v => HitsTargetCol p Y_pub Y_sec u v) ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) := by
  by_cases hex : ∃ a payload, IsKeyDomain p a ∧ a ≠ .params ∧ u = tweakInput (boundSeedY Y_pub) a payload
  · obtain ⟨a, payload, hkd, -, hu⟩ := hex
    have himp : ∀ v : Vector UInt8 32,
        HitsTargetCol p Y_pub Y_sec u v →
        v.toList.take 16 = (combineY Y_pub Y_sec a).toList.take 16 := by
      rintro v ⟨a', payload', hkd', -, hu', heq⟩
      have ha := (tweakInput_inDomain_inj hv hkd.1 hkd'.1 (hu.symm.trans hu')).1
      subst ha; exact heq
    exact le_trans (prob_mono unifDigestVec himp) (prob_unifDigestVec_trunc_le _)
  · rw [prob_eq_zero unifDigestVec (fun v ⟨a, payload, hkd, hne, hu, _⟩ => hex ⟨a, payload, hkd, hne, hu⟩)]
    exact zero_le _

/-- Generic fresh-draw union bound over `evalVerify`. -/
theorem evalVerify_fresh_event_le (p : Params) (pk ctx msg sig : Bytes)
    (detLookup : Bytes → Option (Vector UInt8 32))
    (E : Bytes → Vector UInt8 32 → Prop) (B : NNQ)
    (hE : ∀ u, prob unifDigestVec (fun v => E u v) ≤ B) :
    ∀ (fuel : Nat) (tbl : List (Bytes × Vector UInt8 32)),
      (∀ kv ∈ tbl, ¬ E kv.1 kv.2) →
      prob (evalVerify p pk ctx msg sig detLookup fuel tbl)
        (fun r => ∃ kv ∈ r.2.1, E kv.1 kv.2) ≤ ofNat fuel * B
  | 0, tbl, hnone => by
    simp only [evalVerify, prob_pure]
    have hf : ¬ (∃ kv ∈ tbl, E kv.1 kv.2) := fun ⟨kv, hmem, h⟩ => hnone kv hmem h
    rw [ite_eq_right hf]; exact zero_le _
  | fuel + 1, tbl, hnone => by
    simp only [evalVerify]
    split
    · simp only [prob_pure]
      have hf : ¬ (∃ kv ∈ tbl, E kv.1 kv.2) := fun ⟨kv, hmem, h⟩ => hnone kv hmem h
      rw [ite_eq_right hf]; exact zero_le _
    · rename_i u _
      rw [prob_bind]
      have hstep : ∀ v : Vector UInt8 32,
          prob (evalVerify p pk ctx msg sig detLookup fuel ((u, v) :: tbl))
            (fun r => ∃ kv ∈ r.2.1, E kv.1 kv.2) ≤
          @ite NNQ (E u v) (Classical.propDecidable _) 1 0 + ofNat fuel * B := fun v => by
        by_cases he : E u v
        · rw [ite_eq_left he]
          exact le_trans (prob_le_one _ _) (le_add_right 1 _)
        · rw [ite_eq_right he, zero_add]
          exact evalVerify_fresh_event_le p pk ctx msg sig detLookup E B hE fuel ((u, v) :: tbl)
            (fun kv hkv => by
              rcases List.mem_cons.mp hkv with rfl | hrest
              · exact he
              · exact hnone kv hrest)
      calc expect unifDigestVec (fun v => prob (evalVerify p pk ctx msg sig detLookup fuel ((u, v) :: tbl)) _)
          ≤ expect unifDigestVec (fun v => @ite NNQ (E u v) (Classical.propDecidable _) 1 0 + ofNat fuel * B) :=
              expect_le unifDigestVec hstep
        _ = prob unifDigestVec (fun v => E u v) + ofNat fuel * B := by
              rw [expect_add, expect_const]; rfl
        _ ≤ B + ofNat fuel * B := add_le_add (hE u) (le_refl _)
        _ = ofNat (fuel + 1) * B := by
              rw [ofNat_add, right_distrib]
              change B + ofNat fuel * B = ofNat fuel * B + 1 * B
              rw [one_mul, add_comm]

/-- Generic fresh-draw union bound over `finishVerify` (`tblFinal` gets `≤ p.hashCalls − 1 ≤ p.hashCalls`
fresh draws; `tblPre` gets `≤ 1` fresh draw). -/
theorem finishVerify_fresh_final_le {p : Params} (hv : p.Valid) (seed root : Bytes)
    (detLookup : Bytes → Option (Vector UInt8 32)) (ctx msg sig : Bytes)
    (E : Bytes → Vector UInt8 32 → Prop) (B : NNQ)
    (hE : ∀ u, prob unifDigestVec (fun v => E u v) ≤ B)
    (tbl : List (Bytes × Vector UInt8 32)) (hnone : ∀ kv ∈ tbl, ¬ E kv.1 kv.2) :
    prob (finishVerify p seed root detLookup ctx msg sig tbl)
      (fun vr => ∃ kv ∈ vr.tblFinal, E kv.1 kv.2) ≤ ofNat p.hashCalls * B := by
  have hhc := hashCalls_ge_two hv
  unfold finishVerify
  dsimp only
  split
  · split
    · rw [prob_bind_pure]
      refine le_trans (evalVerify_fresh_event_le p (seed ++ root) ctx msg sig detLookup E B hE (p.hashCalls - 2) tbl hnone) ?_
      exact mul_le_mul_right B (ofNat_le (by omega))
    · rw [prob_bind]
      let seed' := ((totalLookup detLookup tbl (bindInput p seed)).getD defaultVec32).toList.take 16
      let u0 := msgInput seed' root (parse p sig).r ctx msg (parse p sig).ctr
      have hstep : ∀ v0 : Vector UInt8 32,
          prob (.bind (evalVerify p (seed ++ root) ctx msg sig detLookup (p.hashCalls - 2) ((u0, v0) :: tbl))
              fun r => .pure (VerifyOutcome.mk r.1 r.2.1 ((u0, v0) :: tbl) r.2.2))
            (fun vr => ∃ kv ∈ vr.tblFinal, E kv.1 kv.2) ≤
          @ite NNQ (E u0 v0) (Classical.propDecidable _) 1 0 + ofNat (p.hashCalls - 2) * B := fun v0 => by
        rw [prob_bind_pure]
        by_cases he : E u0 v0
        · rw [ite_eq_left he]; exact le_trans (prob_le_one _ _) (le_add_right 1 _)
        · rw [ite_eq_right he, zero_add]
          exact evalVerify_fresh_event_le p (seed ++ root) ctx msg sig detLookup E B hE (p.hashCalls - 2)
            ((u0, v0) :: tbl) (fun kv hkv => by
              rcases List.mem_cons.mp hkv with rfl | hrest
              · exact he
              · exact hnone kv hrest)
      calc expect unifDigestVec _
          ≤ expect unifDigestVec (fun v0 => @ite NNQ (E u0 v0) (Classical.propDecidable _) 1 0 + ofNat (p.hashCalls - 2) * B) :=
              expect_le unifDigestVec hstep
        _ = prob unifDigestVec (fun v0 => E u0 v0) + ofNat (p.hashCalls - 2) * B := by
              rw [expect_add, expect_const]; rfl
        _ ≤ B + ofNat (p.hashCalls - 2) * B := add_le_add (hE u0) (le_refl _)
        _ = ofNat (p.hashCalls - 1) * B := by
              have h1 : p.hashCalls - 1 = (p.hashCalls - 2) + 1 := by omega
              conv => rhs; rw [h1, ofNat_add, right_distrib]
              change B + ofNat (p.hashCalls - 2) * B = ofNat (p.hashCalls - 2) * B + 1 * B
              rw [one_mul, add_comm]
        _ ≤ ofNat p.hashCalls * B := mul_le_mul_right B (ofNat_le (by omega))
  · simp only [prob_pure]
    have hf : ¬ (∃ kv ∈ tbl, E kv.1 kv.2) := fun ⟨kv, hmem, h⟩ => hnone kv hmem h
    rw [ite_eq_right hf]; exact zero_le _

theorem finishVerify_fresh_pre_le (p : Params) (seed root : Bytes)
    (detLookup : Bytes → Option (Vector UInt8 32)) (ctx msg sig : Bytes)
    (E : Bytes → Vector UInt8 32 → Prop) (B : NNQ)
    (hE : ∀ u, prob unifDigestVec (fun v => E u v) ≤ B)
    (tbl : List (Bytes × Vector UInt8 32)) (hnone : ∀ kv ∈ tbl, ¬ E kv.1 kv.2) :
    prob (finishVerify p seed root detLookup ctx msg sig tbl)
      (fun vr => ∃ kv ∈ vr.tblPre, E kv.1 kv.2) ≤ B := by
  unfold finishVerify
  dsimp only
  split
  · split
    · rw [prob_bind_pure]
      have hz : prob (evalVerify p (seed ++ root) ctx msg sig detLookup (p.hashCalls - 2) tbl)
          (fun _ => ∃ kv ∈ tbl, E kv.1 kv.2) = 0 :=
        prob_eq_zero _ fun _ ⟨kv, hmem, h⟩ => hnone kv hmem h
      rw [hz]; exact zero_le _
    · rw [prob_bind]
      let seed' := ((totalLookup detLookup tbl (bindInput p seed)).getD defaultVec32).toList.take 16
      let u0 := msgInput seed' root (parse p sig).r ctx msg (parse p sig).ctr
      have hstep : ∀ v0 : Vector UInt8 32,
          prob (.bind (evalVerify p (seed ++ root) ctx msg sig detLookup (p.hashCalls - 2) ((u0, v0) :: tbl))
              fun r => .pure (VerifyOutcome.mk r.1 r.2.1 ((u0, v0) :: tbl) r.2.2))
            (fun vr => ∃ kv ∈ vr.tblPre, E kv.1 kv.2) ≤
          @ite NNQ (E u0 v0) (Classical.propDecidable _) 1 0 := fun v0 => by
        rw [prob_bind_pure]
        by_cases he : E u0 v0
        · rw [ite_eq_left he]; exact prob_le_one _ _
        · rw [ite_eq_right he]
          have hz : prob (evalVerify p (seed ++ root) ctx msg sig detLookup (p.hashCalls - 2) ((u0, v0) :: tbl))
              (fun _ => ∃ kv ∈ (u0, v0) :: tbl, E kv.1 kv.2) = 0 :=
            prob_eq_zero _ fun _ ⟨kv, hmem, h⟩ => by
              rcases List.mem_cons.mp hmem with rfl | hrest
              · exact he h
              · exact hnone kv hrest h
          rw [hz]; exact le_refl 0
      calc expect unifDigestVec _
          ≤ expect unifDigestVec (fun v0 => @ite NNQ (E u0 v0) (Classical.propDecidable _) 1 0) :=
              expect_le unifDigestVec hstep
        _ = prob unifDigestVec (fun v0 => E u0 v0) := rfl
        _ ≤ B := hE u0
  · simp only [prob_pure]
    have hf : ¬ (∃ kv ∈ tbl, E kv.1 kv.2) := fun ⟨kv, hmem, h⟩ => hnone kv hmem h
    rw [ite_eq_right hf]; exact zero_le _

/-- Generic fresh-draw union bound over `runAdvIdeal` followed by a continuation with bound `kB`. -/
private theorem runAdvIdeal_fresh_event_le (p : Params) (seed : Bytes)
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (Ds : List (Vector UInt8 32))
    (E : Bytes → Vector UInt8 32 → Prop) (B : NNQ)
    (hE : ∀ u, prob unifDigestVec (fun v => E u v) ≤ B)
    (cont : GameState → Dist IdealOutcome) (ev : IdealOutcome → Prop) (kB : NNQ)
    (hcont : ∀ st, (∀ kv ∈ st.tbl, ¬ E kv.1 kv.2) → prob (cont st) ev ≤ kB) :
    ∀ {Q q : Nat} (A : Adv Q q) entries signed remDs tbl advQs badR,
      (∀ kv ∈ tbl, ¬ E kv.1 kv.2) →
      prob (.bind (runAdvIdeal p seed Y_pub Y_exp wctr Ds A entries signed remDs tbl advQs badR) cont) ev ≤
        ofNat Q * B + kB
  | Q, _, .output ctx msg sig, entries, signed, remDs, tbl, advQs, badR, hnone => by
    simp only [runAdvIdeal, prob_bind, expect_pure]
    exact le_trans (hcont _ hnone) (le_add_left _ _)
  | Q + 1, _, .hashQuery u k, entries, signed, remDs, tbl, advQs, badR, hnone => by
    simp only [runAdvIdeal]
    split
    · refine le_trans (runAdvIdeal_fresh_event_le p seed Y_pub Y_exp wctr Ds E B hE cont ev kB hcont
          (k _) entries signed remDs tbl (u :: advQs) badR hnone) ?_
      exact add_le_add (mul_le_mul_right B (ofNat_le (Nat.le_succ Q))) (le_refl kB)
    · rw [prob_bind]
      have hstep : ∀ v : Vector UInt8 32,
          prob (.bind (runAdvIdeal p seed Y_pub Y_exp wctr Ds (k v) entries signed remDs ((u, v) :: tbl) (u :: advQs) badR) cont) ev ≤
          @ite NNQ (E u v) (Classical.propDecidable _) 1 0 + (ofNat Q * B + kB) := fun v => by
        by_cases he : E u v
        · rw [ite_eq_left he]; exact le_trans (prob_le_one _ _) (le_add_right 1 _)
        · rw [ite_eq_right he, zero_add]
          exact runAdvIdeal_fresh_event_le p seed Y_pub Y_exp wctr Ds E B hE cont ev kB hcont
            (k v) entries signed remDs ((u, v) :: tbl) (u :: advQs) badR (fun kv hkv => by
              rcases List.mem_cons.mp hkv with rfl | hrest
              · exact he
              · exact hnone kv hrest)
      calc expect unifDigestVec _
          ≤ expect unifDigestVec (fun v => @ite NNQ (E u v) (Classical.propDecidable _) 1 0 + (ofNat Q * B + kB)) :=
              expect_le unifDigestVec hstep
        _ = prob unifDigestVec (fun v => E u v) + (ofNat Q * B + kB) := by
              rw [expect_add, expect_const]; rfl
        _ ≤ B + (ofNat Q * B + kB) := add_le_add (hE u) (le_refl _)
        _ = ofNat (Q + 1) * B + kB := by
              rw [← add_assoc, ofNat_add, right_distrib]
              change B + ofNat Q * B + kB = (ofNat Q * B + 1 * B) + kB
              rw [one_mul, add_comm B]
  | Q, q + 1, .signQuery ctx msg k, entries, signed, remDs, tbl, advQs, badR, hnone => by
    unfold runAdvIdeal; dsimp only
    split
    · split
      · exact runAdvIdeal_fresh_event_le p seed Y_pub Y_exp wctr Ds E B hE cont ev kB hcont
          (k _) entries signed remDs tbl advQs badR hnone
      · cases remDs with
        | nil =>
          exact runAdvIdeal_fresh_event_le p seed Y_pub Y_exp wctr Ds E B hE cont ev kB hcont
            (k none) entries signed [] tbl advQs badR hnone
        | cons d rest =>
          rw [prob_bind, expect_bind, ← expect_const unifSecret (ofNat Q * B + kB)]
          refine expect_le unifSecret fun r => ?_
          rw [← prob_bind]
          split <;>
            exact runAdvIdeal_fresh_event_le p seed Y_pub Y_exp wctr Ds E B hE cont ev kB hcont
              (k _) _ _ rest tbl advQs _ hnone
    · exact runAdvIdeal_fresh_event_le p seed Y_pub Y_exp wctr Ds E B hE cont ev kB hcont
        (k none) entries signed remDs tbl advQs badR hnone

/-- Bound 3 (`TargetCollision`): `Pr[EvTargetCol] ≤ (Q + p.hashCalls) / 2^128`. -/
private theorem prob_ideal_targetCol_le {p : Params} (hv : p.Valid) (seed : Bytes)
    (Y_pub Y_exp Y_hid : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    {Q q : Nat} (A : Bytes → Adv Q q) (Ds : List (Vector UInt8 32)) :
    prob (idealInner p seed Y_pub Y_exp wctr A Ds)
      (EvTargetCol p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid)) ≤
    ofFrac (Q + p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) := by
  let Y_sec := mergeSec p Y_pub Ds Y_exp Y_hid
  let B := ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)
  have h := runAdvIdeal_fresh_event_le p seed Y_pub Y_exp wctr Ds
    (HitsTargetCol p Y_pub Y_sec) B
    (fun u => prob_unifDigestVec_hitsTargetCol_le hv Y_pub Y_sec u)
    (fun st =>
      .bind (finishVerify p seed (pkRootY p Y_pub)
        (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
        st.ctx st.msg st.sig st.tbl) fun vr => .pure ⟨st, vr⟩)
    (EvTargetCol p Y_pub Y_sec)
    (ofNat p.hashCalls * B)
    (fun st hnone => by
      rw [prob_bind_pure]
      exact finishVerify_fresh_final_le hv seed (pkRootY p Y_pub) _ st.ctx st.msg st.sig
        (HitsTargetCol p Y_pub Y_sec) B
        (fun u => prob_unifDigestVec_hitsTargetCol_le hv Y_pub Y_sec u) st.tbl hnone)
    (A (seed ++ pkRootY p Y_pub)) [] [] Ds [] [] false (by simp)
  refine le_trans h ?_
  have hmul : ∀ n : Nat, ofNat n * B = ofFrac n (2 ^ 128) (Nat.two_pow_pos 128) := fun n => by
    change ofFrac n 1 (by decide) * ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) = _
    rw [mul_ofFrac, eq_iff]; simp
  rw [hmul Q, hmul p.hashCalls, add_ofFrac_same]
  exact le_refl _

/-- Bound 4 (`ForsSubsetHit` for fixed `Ds`): `Pr[EvForsHit] ≤ (Q + 1) * fixedTranscriptProb p (trOpened ...)`. -/
private theorem prob_ideal_forsHit_le {p : Params} (hv : p.Valid) (seed : Bytes)
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    {Q q : Nat} (A : Bytes → Adv Q q) (Ds : List (Vector UInt8 32)) :
    prob (idealInner p seed Y_pub Y_exp wctr A Ds) (EvForsHit p Ds) ≤
      ofNat (Q + 1) * fixedTranscriptProb p (trOpened (Ds.map (digestToPair p))) := by
  let opened := trOpened (Ds.map (digestToPair p))
  let B := fixedTranscriptProb p opened
  have hE : ∀ _ : Bytes, prob unifDigestVec (fun v => digestHit p opened v.toList = true) ≤ B :=
    fun _ => (prob_unifDigestVec_digestHit hv opened) ▸ le_refl B
  have h := runAdvIdeal_fresh_event_le p seed Y_pub Y_exp wctr Ds
    (fun _ v => digestHit p opened v.toList = true) B hE
    (fun st =>
      .bind (finishVerify p seed (pkRootY p Y_pub)
        (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
        st.ctx st.msg st.sig st.tbl) fun vr => .pure ⟨st, vr⟩)
    (EvForsHit p Ds) B
    (fun st hnone => by
      rw [prob_bind_pure]
      exact finishVerify_fresh_pre_le p seed (pkRootY p Y_pub) _ st.ctx st.msg st.sig
        (fun _ v => digestHit p opened v.toList = true) B hE st.tbl hnone)
    (A (seed ++ pkRootY p Y_pub)) [] [] Ds [] [] false (by simp)
  refine le_trans h ?_
  rw [ofNat_add, right_distrib]
  change ofNat Q * B + B ≤ ofNat Q * B + 1 * B
  rw [one_mul]
  exact le_refl _

theorem expect_le_of_prob_one {α : Type} {d : Dist α} {P : α → Prop} {f : α → NNQ} {B : NNQ}
    (hP : prob d P = 1) (hf1 : ∀ a, f a ≤ 1) (hB : ∀ a, P a → f a ≤ B) :
    expect d f ≤ B := by
  have hnot0 : prob d (fun a => ¬ P a) = 0 := prob_not_eq_zero hP
  have hpt : ∀ a, f a ≤ B + @ite NNQ (¬ P a) (Classical.propDecidable _) 1 0 := fun a => by
    by_cases hp : P a
    · rw [ite_eq_right (fun h : ¬ P a => h hp), add_zero]; exact hB a hp
    · rw [ite_eq_left hp]; exact le_trans (hf1 a) (le_add_left B 1)
  calc expect d f
      ≤ expect d (fun a => B + @ite NNQ (¬ P a) (Classical.propDecidable _) 1 0) := expect_le d hpt
    _ = B + prob d (fun a => ¬ P a) := by rw [expect_add, expect_const]; rfl
    _ = B := by rw [hnot0, add_zero]

/-- Bound 2 (`BadSecret` averaged over `(skSeed, Y_hid)`): `≤ (Q + p.hashCalls) / 2^128`. -/
private theorem expect_ideal_badSec_le {p : Params} (hv : p.Valid) {seed : Bytes}
    (hseed : seed.length = 16) (Y_pub Y_exp : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) {Q q : Nat} (A : Bytes → Adv Q q)
    (Ds : List (Vector UInt8 32)) :
    let hidList := (secDomainAdrs p).filter fun a => !isExposedSec p Y_pub Ds a
    expect unifSecret (fun skSeed =>
      expect (sampleMap hidList) fun Y_hid =>
        prob (idealInner p seed Y_pub Y_exp wctr A Ds)
          (EvBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds)) ≤
      ofFrac (Q + p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) := by
  dsimp only
  let hidList := (secDomainAdrs p).filter fun a => !isExposedSec p Y_pub Ds a
  let dHid : Dist (Bytes × (Adrs → Vector UInt8 32)) :=
    .bind unifSecret fun skSeed => .bind (sampleMap hidList) fun Y_hid => .pure (skSeed, Y_hid)
  have hpack : expect unifSecret (fun skSeed =>
        expect (sampleMap hidList) fun Y_hid =>
          prob (idealInner p seed Y_pub Y_exp wctr A Ds)
            (EvBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds)) =
      expect dHid (fun p0 =>
        prob (idealInner p seed Y_pub Y_exp wctr A Ds)
          (EvBadSec p seed p0.1 Y_pub (mergeSec p Y_pub Ds Y_exp p0.2) wctr Ds)) := rfl
  rw [hpack]
  have hswap : expect dHid (fun p0 =>
        prob (idealInner p seed Y_pub Y_exp wctr A Ds)
          (EvBadSec p seed p0.1 Y_pub (mergeSec p Y_pub Ds Y_exp p0.2) wctr Ds)) =
      expect (idealInner p seed Y_pub Y_exp wctr A Ds) (fun o =>
        prob dHid (fun p0 => EvBadSec p seed p0.1 Y_pub (mergeSec p Y_pub Ds Y_exp p0.2) wctr Ds o)) := by
    unfold prob
    exact expect_swap dHid (idealInner p seed Y_pub Y_exp wctr A Ds) _
  rw [hswap]
  refine expect_le_of_prob_one (idealInner_inv hv hseed Y_pub Y_exp wctr A Ds)
    (fun o => prob_le_one dHid _) (fun o hinv => ?_)
  obtain ⟨⟨hQ, -⟩, hlog_le, -, -⟩ := hinv
  have hub := prob_exists_list_le dHid (o.st.advQs ++ o.vr.logV)
    (fun u p0 => IsHiddenInput p seed p0.1 Y_pub (mergeSec p Y_pub Ds Y_exp p0.2) wctr Ds u)
    (ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128))
    (fun u _ => prob_hidden_hit_le hv seed Y_pub Y_exp wctr Ds u)
  refine le_trans hub ?_
  change ofFrac (o.st.advQs ++ o.vr.logV).length 1 _ * ofFrac 1 (2 ^ 128) _ ≤
    ofFrac (Q + p.hashCalls) (2 ^ 128) _
  rw [mul_ofFrac, le_iff, List.length_append]
  simp only [Nat.mul_one, Nat.one_mul]
  exact Nat.mul_le_mul_right _ (by omega)

/-! ## Step 4: SUF-CMA bounds for the fixed-table game -/

/-- **SUF-CMA bound for B-SLH-DSA-128 in the fixed-table game `sufCmaGame` (Binomial FORS+C bound)**:
for every valid parameter set `p` (`d = 1` or `d = 2`, mixed arity, folded tops, counter-last digest),
every 16-byte `PK.seed`, every public table `Y_pub` and valid deterministic WOTS+C counter function
`wctr`, and every adaptive adversary `A` making at most `Q` hash oracle queries and at most `q`
deterministic signing queries, the probability of producing a fresh accepting forgery `(ctx*, msg*, sig*)`
is at most
`(3·Q + 2·p.hashCalls) / 2^128 + (Q + 1)·epsBin q p.h p.a p.k p.z`. -/
theorem rom_suf_cma_security {p : Params} (hv : p.Valid) {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable p Y_pub wctr) (Q q : Nat) (A : Bytes → Adv Q q) :
    prob (sufCmaGame p seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z := by
  unfold sufCmaGame
  simp only [prob_bind]
  -- Bound the inner expectation for any fixed `Ds` with `∀ d ∈ Ds, zeroOK p d.toList = true`
  have hinner_Ds : ∀ Ds : List (Vector UInt8 32),
      (∀ d ∈ Ds, zeroOK p d.toList = true) →
      expect unifSecret (fun skSeed =>
        expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
          prob (realInner p seed skSeed Y_pub Y_sec wctr A Ds) (· = true)) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat (Q + 1) * fixedTranscriptProb p (trOpened (Ds.map (digestToPair p))) := by
    intro Ds hDs_zero
    let expList := (secDomainAdrs p).filter (isExposedSec p Y_pub Ds)
    let hidList := (secDomainAdrs p).filter fun a => !isExposedSec p Y_pub Ds a
    -- Split `sampleMap (secDomainAdrs p)` into `Y_exp` and `Y_hid`, and pull `Y_exp` outside `skSeed`
    have hsplit : expect unifSecret (fun skSeed =>
          expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
            prob (realInner p seed skSeed Y_pub Y_sec wctr A Ds) (· = true)) =
        expect (sampleMap expList) (fun Y_exp =>
          expect unifSecret fun skSeed =>
          expect (sampleMap hidList) fun Y_hid =>
            prob (realInner p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr A Ds) (· = true)) := by
      have h1 : expect unifSecret (fun skSeed =>
            expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
              prob (realInner p seed skSeed Y_pub Y_sec wctr A Ds) (· = true)) =
          expect unifSecret (fun skSeed =>
            expect (sampleMap expList) fun Y_exp =>
            expect (sampleMap hidList) fun Y_hid =>
              prob (realInner p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr A Ds) (· = true)) :=
        expect_congr unifSecret fun skSeed =>
          sampleMap_split (isExposedSec p Y_pub Ds) (secDomainAdrs p) _
      rw [h1, expect_swap]
    rw [hsplit]
    rw [← expect_const (sampleMap expList)
      (ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
       ofNat (Q + 1) * fixedTranscriptProb p (trOpened (Ds.map (digestToPair p))))]
    refine expect_le (sampleMap expList) fun Y_exp => ?_
    -- Pointwise coupling + deterministic extraction + 4-way union bound for each `(skSeed, Y_hid)`
    have hpt_le : ∀ skSeed Y_hid,
        prob (realInner p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr A Ds) (· = true) ≤
          prob (idealInner p seed Y_pub Y_exp wctr A Ds) EvBadR +
          prob (idealInner p seed Y_pub Y_exp wctr A Ds)
            (EvBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds) +
          prob (idealInner p seed Y_pub Y_exp wctr A Ds)
            (EvTargetCol p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid)) +
          prob (idealInner p seed Y_pub Y_exp wctr A Ds) (EvForsHit p Ds) := by
      intro skSeed Y_hid
      let Y_sec := mergeSec p Y_pub Ds Y_exp Y_hid
      have hc := runAdv_coupled (skSeed := skSeed) (Y_exp := Y_exp) (Y_hid := Y_hid) hv hseed hpub
        (A (seed ++ pkRootY p Y_pub)) [] [] Ds [] [] (fun _ h => h) (by simp) (by simp)
      have hinv := idealInner_inv hv hseed Y_pub Y_exp wctr A Ds
      have hmono : prob (idealInner p seed Y_pub Y_exp wctr A Ds)
            (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
              EvBadR o ∨ EvBadSec p seed skSeed Y_pub Y_sec wctr Ds o) ≤
          prob (idealInner p seed Y_pub Y_exp wctr A Ds)
            (fun o => EvBadR o ∨ EvBadSec p seed skSeed Y_pub Y_sec wctr Ds o ∨
              EvTargetCol p Y_pub Y_sec o ∨ EvForsHit p Ds o) := by
        rw [prob_and_of_prob_one hinv]
        refine prob_mono _ fun o ⟨hoi, hdisj⟩ => ?_
        rcases hdisj with ⟨hok, hfresh⟩ | hR | hSec
        · by_cases hbR : EvBadR o
          · exact Or.inl hbR
          · by_cases hbSec : EvBadSec p seed skSeed Y_pub Y_sec wctr Ds o
            · exact Or.inr (Or.inl hbSec)
            · rcases ideal_win_implies_col_or_fors hv hseed hpub hDs_zero hoi hok hfresh hbR hbSec with hcol | hfors
              · exact Or.inr (Or.inr (Or.inl hcol))
              · exact Or.inr (Or.inr (Or.inr hfors))
        · exact Or.inl hR
        · exact Or.inr (Or.inl hSec)
      exact le_trans hc (le_trans hmono (prob_or4_le _ _ _ _ _))
    -- Take expectations over `skSeed` and `Y_hid` and apply the four bounds
    have hsum_le : expect unifSecret (fun skSeed =>
          expect (sampleMap hidList) fun Y_hid =>
            prob (realInner p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr A Ds) (· = true)) ≤
        prob (idealInner p seed Y_pub Y_exp wctr A Ds) EvBadR +
        expect unifSecret (fun skSeed => expect (sampleMap hidList) fun Y_hid =>
          prob (idealInner p seed Y_pub Y_exp wctr A Ds)
            (EvBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds)) +
        expect unifSecret (fun skSeed => expect (sampleMap hidList) fun Y_hid =>
          prob (idealInner p seed Y_pub Y_exp wctr A Ds)
            (EvTargetCol p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid))) +
        prob (idealInner p seed Y_pub Y_exp wctr A Ds) (EvForsHit p Ds) := by
      calc expect unifSecret (fun skSeed => expect (sampleMap hidList) fun Y_hid =>
              prob (realInner p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr A Ds) (· = true))
          ≤ expect unifSecret (fun skSeed => expect (sampleMap hidList) fun Y_hid =>
              prob (idealInner p seed Y_pub Y_exp wctr A Ds) EvBadR +
              prob (idealInner p seed Y_pub Y_exp wctr A Ds)
                (EvBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds) +
              prob (idealInner p seed Y_pub Y_exp wctr A Ds)
                (EvTargetCol p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid)) +
              prob (idealInner p seed Y_pub Y_exp wctr A Ds) (EvForsHit p Ds)) :=
            expect_le unifSecret fun skSeed => expect_le (sampleMap hidList) fun Y_hid => hpt_le skSeed Y_hid
        _ = prob (idealInner p seed Y_pub Y_exp wctr A Ds) EvBadR +
            expect unifSecret (fun skSeed => expect (sampleMap hidList) fun Y_hid =>
              prob (idealInner p seed Y_pub Y_exp wctr A Ds)
                (EvBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds)) +
            expect unifSecret (fun skSeed => expect (sampleMap hidList) fun Y_hid =>
              prob (idealInner p seed Y_pub Y_exp wctr A Ds)
                (EvTargetCol p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid))) +
            prob (idealInner p seed Y_pub Y_exp wctr A Ds) (EvForsHit p Ds) := by
          simp only [expect_add, expect_const]
    have hB1 := prob_ideal_badR_le (p := p) hseed Y_pub Y_exp wctr A Ds
    have hB2 := expect_ideal_badSec_le hv hseed Y_pub Y_exp wctr A Ds
    have hB3 : expect unifSecret (fun _ => expect (sampleMap hidList) fun Y_hid =>
          prob (idealInner p seed Y_pub Y_exp wctr A Ds)
            (EvTargetCol p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid))) ≤
        ofFrac (Q + p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) := by
      rw [← expect_const unifSecret (ofFrac (Q + p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128))]
      refine expect_le unifSecret fun _ => ?_
      rw [← expect_const (sampleMap hidList) (ofFrac (Q + p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128))]
      exact expect_le (sampleMap hidList) fun Y_hid => prob_ideal_targetCol_le hv seed Y_pub Y_exp Y_hid wctr A Ds
    have hB4 := prob_ideal_forsHit_le hv seed Y_pub Y_exp wctr A Ds
    have hcomb := add_le_add (add_le_add (add_le_add hB1 hB2) hB3) hB4
    refine le_trans hsum_le (le_trans hcomb ?_)
    rw [add_ofFrac_same, add_ofFrac_same]
    have hnum : Q + (Q + p.hashCalls) + (Q + p.hashCalls) = 3 * Q + 2 * p.hashCalls := by omega
    rw [hnum]
    exact le_refl _
  -- Outer expectation over `Ds ← unifValidDigests p q`
  have houter : expect (unifValidDigests p q) (fun Ds =>
        expect unifSecret fun skSeed =>
        expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
          prob (realInner p seed skSeed Y_pub Y_sec wctr A Ds) (· = true)) ≤
      expect (unifValidDigests p q) (fun Ds =>
        ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
        ofNat (Q + 1) * fixedTranscriptProb p (trOpened (Ds.map (digestToPair p)))) := by
    have hsup1 := expect_unifValidDigests_support hv q
      (fun Ds => expect unifSecret fun skSeed => expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
        prob (realInner p seed skSeed Y_pub Y_sec wctr A Ds) (· = true))
      (fun Ds => if ∀ d ∈ Ds, zeroOK p d.toList = true then
        expect unifSecret fun skSeed => expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
          prob (realInner p seed skSeed Y_pub Y_sec wctr A Ds) (· = true) else 0)
      (fun Ds _ hz => (ite_eq_left hz).symm)
    rw [hsup1]
    refine expect_le (unifValidDigests p q) fun Ds => ?_
    by_cases hz : ∀ d ∈ Ds, zeroOK p d.toList = true
    · rw [ite_eq_left hz]; exact hinner_Ds Ds hz
    · rw [ite_eq_right hz]; exact zero_le _
  refine le_trans houter ?_
  rw [expect_add, expect_const, expect_mul_left, expect_unifValidDigests_fixedProb hv q]
  exact le_refl _

/-- **SUF-CMA bound for B-SLH-DSA-128 in the fixed-table game `sufCmaGame` (Touchard upper bound)**:
unconditional closed-form polynomial bound obtained by chaining `rom_suf_cma_security` with
`fors_binomial_le_touchard`. -/
theorem rom_suf_cma_security_touchard {p : Params} (hv : p.Valid) {seed : Bytes}
    (hseed : seed.length = 16) {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable p Y_pub wctr) (Q q : Nat) (A : Bytes → Adv Q q) :
    prob (sufCmaGame p seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat (Q + 1) * epsTouchard q p.h p.a p.k p.z :=
  le_trans (rom_suf_cma_security hv hseed hpub Q q A)
    (add_le_add (le_refl _) (mul_le_mul_left _ (fors_binomial_le_touchard q p.h p.a p.k p.z)))

/-- Replace only the `.params` (type 9) entry of `Y_pub` with `vBind`. -/
def setBindDigest (Y_pub : Adrs → Vector UInt8 32) (vBind : Vector UInt8 32) (a : Adrs) :
    Vector UInt8 32 :=
  if a = .params then vBind else Y_pub a

private theorem validPubTable_setBindDigest {p : Params} {Y_pub : Adrs → Vector UInt8 32}
    {wctr : Nat → Nat → Bytes → Bytes} (hpub : ValidPubTable p Y_pub wctr)
    (vBind : Vector UInt8 32) :
    ValidPubTable p (setBindDigest Y_pub vBind) wctr := by
  have htree : ∀ (adrs : Nat → Nat → Adrs) (leafY : Nat → Bytes),
      (∀ lv m, adrs lv m ≠ .params) →
      ∀ (rs : List Nat) (m : Nat),
        treeNodeY (setBindDigest Y_pub vBind) adrs leafY rs m = treeNodeY Y_pub adrs leafY rs m := by
    intro adrs leafY hne rs m
    cases rs with
    | nil => rfl
    | cons _ _ => simp [treeNodeY, truncY, setBindDigest, hne]
  have hleafW : ∀ j tr hj m, wotsLeafY (setBindDigest Y_pub vBind) j tr hj m = wotsLeafY Y_pub j tr hj m := by
    intro j tr hj m; simp [wotsLeafY, truncY, setBindDigest]
  have hleafF : ∀ g0 m, forsLeafY (setBindDigest Y_pub vBind) g0 m = forsLeafY Y_pub g0 m := by
    intro g0 m; simp [forsLeafY, truncY, setBindDigest]
  have hP : ∀ j g, honestPY p (setBindDigest Y_pub vBind) j g = honestPY p Y_pub j g := by
    intro j g
    cases j with
    | zero =>
      simp only [honestPY, forsMsgY]
      apply congrArg List.flatten
      refine List.map_congr_left fun i _ => ?_
      simp only [forsTopY]
      have hf : forsLeafY (setBindDigest Y_pub vBind) g = forsLeafY Y_pub g := funext (hleafF g)
      rw [hf, htree (forsAdrs g) (forsLeafY Y_pub g) (fun _ _ h => by cases h),
        htree (forsAdrs g) (forsLeafY Y_pub g) (fun _ _ h => by cases h)]
    | succ j =>
      simp only [honestPY, treeTopY]
      have hw : wotsLeafY (setBindDigest Y_pub vBind) j g (p.heights.getD j 0) =
          wotsLeafY Y_pub j g (p.heights.getD j 0) := funext (hleafW j g _)
      rw [hw, htree (treeAdrs j g) _ (fun _ _ h => by cases h),
        htree (treeAdrs j g) _ (fun _ _ h => by cases h)]
  intro j hj g hg
  have h0 := hpub j hj g hg
  simpa [hP j g, setBindDigest] using h0

/-- Variant of `sufCmaGame` that samples the step-0 seed-derivation oracle output
`H(PK.seed ∥ ADRS(9) ∥ ENC)` uniformly from `unifDigestVec` inside the game; the rest of `Y_pub` stays
fixed. -/
def sufCmaGameRandBind (p : Params) (seed : Bytes) (Y_pub : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (Q q : Nat) (A : Bytes → Adv Q q) : Dist Bool :=
  .bind unifDigestVec fun vBind =>
    sufCmaGame p seed (setBindDigest Y_pub vBind) wctr Q q A

/-- **SUF-CMA bound with a uniformly sampled seed-derivation oracle output**: drawing
`H(PK.seed ∥ ADRS(9) ∥ ENC) ← unifDigestVec` inside the fixed-table game, the rest of `Y_pub` fixed
under `ValidPubTable`, satisfies the same bound
`(3·Q + 2·p.hashCalls) / 2^128 + (Q + 1)·epsBin q p.h p.a p.k p.z`. -/
theorem rom_suf_cma_security_rand_bind {p : Params} (hv : p.Valid) {seed : Bytes}
    (hseed : seed.length = 16) {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable p Y_pub wctr) (Q q : Nat) (A : Bytes → Adv Q q) :
    prob (sufCmaGameRandBind p seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z := by
  unfold sufCmaGameRandBind
  refine prob_bind_le unifDigestVec _ _ _ fun vBind =>
    rom_suf_cma_security hv hseed (validPubTable_setBindDigest hpub vBind) Q q A

end Security
end BSlhDsa128
