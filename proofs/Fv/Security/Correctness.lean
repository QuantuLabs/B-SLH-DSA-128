import Fv.Security.Rom
import Fv.Theorems.Complete
import Fv.Spec.Sets

/-! # In-game completeness, oracle faithfulness, replay resistance, and non-vacuity

Soundness and faithfulness properties of the fixed-table SUF-CMA game (`sufCmaGame`, and
`sufCmaGameFull`, which returns its whole outcome). For the uniform game after successful key
generation and the real message-counter game, see `Fv.Security.UniformCorrectness`.

1. **In-game completeness & oracle faithfulness** (`sufCmaGame_faithful_complete`):
   with probability `1` in `sufCmaGameFull`, there is one total `Fv.HashModel`
   `H := mkHashModel p seed skSeed Y_pub Y_sec wctr st.signed vr.tblFinal` such that:
   - `seed ++ @Fv.pkRoot H p seed skSeed = seed ++ pkRootY p Y_pub`;
   - `H` agrees with `combineY Y_pub Y_sec a` on every honest key-domain input, with every
     `(u, v) ∈ st.signed`, and with every `(u, v) ∈ vr.tblFinal` (covering every lazy hash-oracle
     answer returned to `A` and every verification query in `vr.logV`);
   - every signing-oracle answer `e ∈ st.entries` equals `@Fv.sign H ...` and is accepted by
     `@Fv.verify H p (seed ++ @Fv.pkRoot H p seed skSeed) e.record.ctx e.record.msg e.parts.bytes = true`
     (via `Fv.sign_complete_honest`, even in runs where `st.badR = true`);
   - the game's verification decision `vr.ok` equals `@Fv.verify H p (seed ++ @Fv.pkRoot H p seed skSeed) st.ctx st.msg st.sig`.
2. **Active verification and replay resistance** (`replayAdv_verifies_in_game`, `replayAdv_loses`):
   an adversary that queries `signQuery ctx msg` (with `ctx.length ≤ 255`) and outputs the returned
   signature is accepted by the verifier with probability `1`, and wins the SUF-CMA game with
   probability `0` (for every `ctx, msg`).
3. **Non-vacuity of `ValidPubTable`** (`B34_37C_validPubTable_nonempty`,
   `B32_37_validPubTable_nonempty`): concrete kernel-checked witnesses showing that the public-table
   hypothesis of `B34_37C_suf_cma` and `B32_37_suf_cma` is inhabited. -/

namespace Fv
namespace Security

open NNQ Dist Fv.Sets

/-! ## Small probability-1 helpers -/

private theorem nnq_le_antisymm' {a b : NNQ} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  refine Quotient.inductionOn₂ a b (fun x y h1 h2 => ?_) h1 h2
  have h1' : x.num * y.den ≤ y.num * x.den := h1.val
  have h2' : y.num * x.den ≤ x.num * y.den := h2.val
  apply Quotient.sound
  change x.num * y.den = y.num * x.den
  omega

private theorem prob_eq_one_imp' {α : Type} {d : Dist α} {P Q : α → Prop}
    (hP : prob d P = 1) (himp : ∀ a, P a → Q a) : prob d Q = 1 :=
  nnq_le_antisymm' (prob_le_one d Q) (hP ▸ prob_mono d himp)

private theorem prob_not_eq_zero' {α : Type} {d : Dist α} {P : α → Prop}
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

private theorem prob_and_eq_one' {α : Type} {d : Dist α} {P Q : α → Prop}
    (hP : prob d P = 1) (hQ : prob d Q = 1) : prob d (fun a => P a ∧ Q a) = 1 := by
  have hnot : prob d (fun a => ¬ (P a ∧ Q a)) = 0 := by
    have h1 : prob d (fun a => ¬ (P a ∧ Q a)) ≤ prob d (fun a => ¬ P a ∨ ¬ Q a) :=
      prob_mono d fun a h => by
        by_cases hp : P a
        · exact Or.inr fun hq => h ⟨hp, hq⟩
        · exact Or.inl hp
    have h2 := prob_or_le d (fun a => ¬ P a) (fun a => ¬ Q a)
    rw [prob_not_eq_zero' hP, prob_not_eq_zero' hQ, add_zero] at h2
    exact nnq_le_antisymm' (le_trans h1 h2) (zero_le _)
  have hadd : prob d (fun a => P a ∧ Q a) + prob d (fun a => ¬ (P a ∧ Q a)) = 1 := by
    calc prob d (fun a => P a ∧ Q a) + prob d (fun a => ¬ (P a ∧ Q a))
        = expect d (fun a => @ite NNQ (P a ∧ Q a) (Classical.propDecidable _) 1 0 +
            @ite NNQ (¬ (P a ∧ Q a)) (Classical.propDecidable _) 1 0) := (expect_add d _ _).symm
      _ = expect d (fun _ => 1) := expect_congr d fun a => by
            by_cases h : P a ∧ Q a
            · rw [ite_eq_left h, ite_eq_right (fun hn : ¬ (P a ∧ Q a) => hn h), add_zero]
            · rw [ite_eq_right h, ite_eq_left h, zero_add]
      _ = 1 := expect_const d 1
  rwa [hnot, add_zero] at hadd

private theorem prob_bind_eq_one_of {α β : Type} {d : Dist α} {g : α → Dist β}
    {P : α → Prop} {Q : β → Prop}
    (hP : prob d P = 1) (hQ : ∀ a, P a → prob (g a) Q = 1) :
    prob (.bind d g) Q = 1 := by
  have hle : prob d P ≤ prob (.bind d g) Q := by
    rw [prob_bind]
    unfold prob
    refine expect_le d fun a => ?_
    by_cases hp : P a
    · rw [ite_eq_left hp]
      have h1 := hQ a hp
      unfold prob at h1
      rw [h1]
      exact le_refl 1
    · rw [ite_eq_right hp]
      exact zero_le _
  rw [hP] at hle
  exact nnq_le_antisymm' (prob_le_one _ _) hle

private theorem prob_unifValidDigests_zeroOK {p : Params} (hv : p.Valid) (q : Nat) :
    prob (unifValidDigests p q) (fun Ds => Ds.length = q ∧ ∀ d ∈ Ds, zeroOK p d.toList = true) = 1 := by
  have h := expect_unifValidDigests_support hv q
    (fun Ds => @ite NNQ (Ds.length = q ∧ ∀ d ∈ Ds, zeroOK p d.toList = true) (Classical.propDecidable _) 1 0)
    (fun _ => 1) (fun ds hlen hz => ite_eq_left ⟨hlen, hz⟩)
  exact h.trans (expect_const _ 1)

/-! ## Full real game distribution -/

/-- Inner real SUF-CMA game returning the full `(GameState, VerifyOutcome)` pair. -/
def realInnerFull (p : Params) (seed skSeed : Bytes) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) {Q q : Nat} (A : Bytes → Adv Q q)
    (Ds : List (Vector UInt8 32)) : Dist (GameState × VerifyOutcome) :=
  let pk := seed ++ pkRootY p Y_pub
  .bind (runAdvReal p seed skSeed Y_pub Y_sec wctr (A pk) [] [] Ds [] [] false) fun st =>
  .bind (finishVerify p seed (pkRootY p Y_pub)
      (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
  .pure (st, vr)

/-- The full game returns `(skSeed, Y_sec, st, vr)` with the distinct successful signing entries,
the oracle tables and the final verification trace. Cache hits and refusals have no separate entries. -/
def sufCmaGameFull (p : Params) (seed : Bytes) (Y_pub : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (Q q : Nat) (A : Bytes → Adv Q q) :
    Dist (Bytes × (Adrs → Vector UInt8 32) × GameState × VerifyOutcome) :=
  .bind (unifValidDigests p q) fun Ds =>
  .bind unifSecret fun skSeed =>
  .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
  .bind (realInnerFull p seed skSeed Y_pub Y_sec wctr A Ds) fun r =>
  .pure (skSeed, Y_sec, r.1, r.2)

/-- `sufCmaGame` is the exact win-bit projection of `sufCmaGameFull`. -/
theorem sufCmaGame_eq_full (p : Params) (seed : Bytes) (Y_pub : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (Q q : Nat) (A : Bytes → Adv Q q) :
    prob (sufCmaGame p seed Y_pub wctr Q q A) (· = true) =
      prob (sufCmaGameFull p seed Y_pub wctr Q q A)
        (fun r => r.2.2.2.ok = true ∧ isFreshForgery r.2.2.1.entries r.2.2.1.ctx r.2.2.1.msg r.2.2.1.sig = true) := by
  unfold sufCmaGame sufCmaGameFull realInner realInnerFull
  simp only [prob_bind]
  refine expect_congr _ fun Ds => expect_congr _ fun skSeed => expect_congr _ fun Y_sec => ?_
  simp only [prob_pure, expect_bind, expect_pure]
  refine expect_congr _ fun st => expect_congr _ fun vr => ?_
  by_cases h : vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = true
  · have h' : (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig) = true := by
      simp [h.1, h.2]
    rw [ite_eq_left h', ite_eq_left h]
  · have h' : ¬ ((vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig) = true) := by
      rw [Bool.and_eq_true]; exact h
    rw [ite_eq_right h', ite_eq_right h]

/-! ## Equivalence between `tmpHashModel (detReal ...)` and `mkHashModel` -/

theorem tmpHashModel_detReal_eq_mkHashModel (p : Params) (seed skSeed : Bytes)
    (Y_pub Y_sec : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (signed tbl : List (Bytes × Vector UInt8 32)) :
    tmpHashModel (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl =
      mkHashModel p seed skSeed Y_pub Y_sec wctr signed tbl := by
  unfold tmpHashModel mkHashModel
  congr 1
  funext u
  unfold totalLookup detReal mkHashModelFn
  cases lookupHonest p seed skSeed Y_pub Y_sec wctr u <;>
    cases lookupAssoc signed u <;>
    cases lookupAssoc tbl u <;> rfl

private theorem detReal_bindInput' {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16) {Y_pub Y_sec : Adrs → Vector UInt8 32}
    {wctr : Nat → Nat → Bytes → Bytes} (signed : List (Bytes × Vector UInt8 32)) :
    detReal p seed skSeed Y_pub Y_sec wctr signed (bindInput p seed) = some (Y_pub .params) := by
  have hdom : IsKeyDomain p .params := ⟨trivial, fun h => by cases h⟩
  have hlh : lookupHonest p seed skSeed Y_pub Y_sec wctr (bindInput p seed) = some (Y_pub .params) :=
    lookupHonest_honestInputY hv hseed hdom
  simp [detReal, hlh]

private theorem boundSeed_tmpHashModel_detReal {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16) {Y_pub Y_sec : Adrs → Vector UInt8 32}
    {wctr : Nat → Nat → Bytes → Bytes} (signed tbl : List (Bytes × Vector UInt8 32)) :
    @boundSeed (tmpHashModel (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl) p seed =
      boundSeedY Y_pub := by
  rw [tmpHashModel_detReal_eq_mkHashModel]
  exact boundSeed_mkHashModel hv hseed

/-! ## Table invariant of `evalVerify` and `finishVerify` -/

private theorem evalVerify_tbl_inv (p : Params) (pk ctx msg sig : Bytes)
    (detLookup : Bytes → Option (Vector UInt8 32)) :
    ∀ (fuel : Nat) (tbl : List (Bytes × Vector UInt8 32)),
      (tbl.map Prod.fst).Nodup →
      (∀ kv ∈ tbl, detLookup kv.1 = none) →
      prob (evalVerify p pk ctx msg sig detLookup fuel tbl)
        (fun r =>
          (r.2.1.map Prod.fst).Nodup ∧
          (∀ kv ∈ r.2.1, detLookup kv.1 = none) ∧
          (∀ kv ∈ tbl, kv ∈ r.2.1)) = 1
  | 0, tbl, hnd, hdet => by
    simp only [evalVerify, prob_pure]
    exact ite_eq_left ⟨hnd, hdet, fun _ h => h⟩
  | fuel + 1, tbl, hnd, hdet => by
    simp only [evalVerify]
    cases hf : (@verifyT (tmpHashModel detLookup tbl) p pk ctx msg sig).log.find?
        (fun u => (totalLookup detLookup tbl u).isNone) with
    | none =>
      simp only [prob_pure]
      exact ite_eq_left ⟨hnd, hdet, fun _ h => h⟩
    | some u0 =>
      have hpred := List.find?_some hf
      have hnone : totalLookup detLookup tbl u0 = none := by
        cases ht : totalLookup detLookup tbl u0 with
        | none => rfl | some _ => simp [ht] at hpred
      have hdet0 : detLookup u0 = none := by
        unfold totalLookup at hnone
        cases hd : detLookup u0 with
        | none => rfl | some _ => rw [hd] at hnone; cases hnone
      have htbl0 : lookupAssoc tbl u0 = none := by
        unfold totalLookup at hnone
        rwa [hdet0] at hnone
      have hnotmem : u0 ∉ tbl.map Prod.fst := by
        rw [List.mem_map]
        rintro ⟨kv, hkv, heq⟩
        exact lookupAssoc_eq_none_iff.mp htbl0 kv hkv heq
      simp only [prob_bind]
      rw [← expect_const unifDigestVec 1]
      refine expect_congr unifDigestVec fun v => ?_
      have hnd' : (((u0, v) :: tbl).map Prod.fst).Nodup := by
        simp only [List.map_cons, List.nodup_cons]
        exact ⟨hnotmem, hnd⟩
      have hdet' : ∀ kv ∈ (u0, v) :: tbl, detLookup kv.1 = none := by
        intro kv hkv
        rcases List.mem_cons.mp hkv with rfl | hrest
        · exact hdet0
        · exact hdet kv hrest
      exact prob_eq_one_imp'
        (evalVerify_tbl_inv p pk ctx msg sig detLookup fuel ((u0, v) :: tbl) hnd' hdet')
        (fun r ⟨hn, hd, hsub⟩ => ⟨hn, hd, fun kv hkv => hsub kv (List.mem_cons_of_mem _ hkv)⟩)

private theorem finishVerify_inv_real {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16) {Y_pub Y_sec : Adrs → Vector UInt8 32}
    {wctr : Nat → Nat → Bytes → Bytes} (signed : List (Bytes × Vector UInt8 32))
    (ctx msg sig : Bytes) (tbl : List (Bytes × Vector UInt8 32))
    (hnd : (tbl.map Prod.fst).Nodup)
    (hdet : ∀ kv ∈ tbl, detReal p seed skSeed Y_pub Y_sec wctr signed kv.1 = none) :
    let det := detReal p seed skSeed Y_pub Y_sec wctr signed
    prob (finishVerify p seed (pkRootY p Y_pub) det ctx msg sig tbl)
      (fun vr =>
        (vr.tblFinal.map Prod.fst).Nodup ∧
        (∀ kv ∈ vr.tblFinal, det kv.1 = none) ∧
        (∀ kv ∈ tbl, kv ∈ vr.tblFinal) ∧
        (∀ u ∈ vr.logV, (totalLookup det vr.tblFinal u).isSome = true) ∧
        (∀ u v, totalLookup det tbl u = some v → totalLookup det vr.tblFinal u = some v) ∧
        vr.ok = @verify (tmpHashModel det vr.tblFinal) p (seed ++ pkRootY p Y_pub) ctx msg sig) = 1 := by
  dsimp only
  let det := detReal p seed skSeed Y_pub Y_sec wctr signed
  let pk := seed ++ pkRootY p Y_pub
  unfold finishVerify
  dsimp only
  cases hg : verifyGuard p pk ctx sig with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, prob_pure]
    have hnot : ¬ (p.valid = true ∧ pk.length = 32 ∧ ctx.length ≤ 255 ∧ sig.length = p.sigLen) := by
      intro hcond
      have htr : verifyGuard p pk ctx sig = true := by
        simp [verifyGuard, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2]
      rw [hg] at htr; cases htr
    have hvis : @verify (tmpHashModel det tbl) p pk ctx msg sig = false := by
      unfold verify verifyT
      rw [ite_eq_right hnot]
      rfl
    exact ite_eq_left ⟨hnd, hdet, fun _ h => h, by simp, fun _ _ h => h, hvis.symm⟩
  | true =>
    simp only [↓reduceIte]
    have hhc := hashCalls_ge_two hv
    have hbind : totalLookup det tbl (bindInput p seed) = some (Y_pub .params) := by
      simp [totalLookup, det, detReal_bindInput' hv hseed signed]
    have hseed' : ((totalLookup det tbl (bindInput p seed)).getD defaultVec32).toList.take 16 =
        boundSeedY Y_pub := by
      rw [hbind]; rfl
    dsimp only [det] at hseed'
    rw [hseed']
    let u0 := msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) (parse p sig).r ctx msg (parse p sig).ctr
    cases hl0 : totalLookup det tbl u0 with
    | some v0 =>
      rw [prob_bind_pure]
      have hsound := evalVerify_sound p pk ctx msg sig det (p.hashCalls - 2) 2 tbl (by omega)
        (fun i hi u hget => by
          match i with
          | 0 =>
            rw [verifyT_log_head0 hseed hg] at hget
            simp only [Option.some.injEq] at hget; subst hget; rw [hbind]; rfl
          | 1 =>
            rw [verifyT_log_head1 hseed hg, boundSeed_tmpHashModel_detReal hv hseed] at hget
            simp only [Option.some.injEq] at hget; subst hget; rw [hl0]; rfl)
      have htbl := evalVerify_tbl_inv p pk ctx msg sig det (p.hashCalls - 2) tbl hnd hdet
      exact prob_eq_one_imp' (prob_and_eq_one' hsound htbl)
        (fun r ⟨⟨hall, hext, hvT⟩, ⟨hndF, hdetF, hsubF⟩⟩ =>
          ⟨hndF, hdetF, hsubF, hall, hext, by unfold verify; rw [hvT]⟩)
    | none =>
      have hdet0 : det u0 = none := by
        unfold totalLookup at hl0
        cases hd : det u0 with
        | none => rfl | some _ => rw [hd] at hl0; cases hl0
      have htbl0 : lookupAssoc tbl u0 = none := by
        unfold totalLookup at hl0
        rwa [hdet0] at hl0
      have hnotmem : u0 ∉ tbl.map Prod.fst := by
        rw [List.mem_map]
        rintro ⟨kv, hkv, heq⟩
        exact lookupAssoc_eq_none_iff.mp htbl0 kv hkv heq
      rw [prob_bind, ← expect_const unifDigestVec 1]
      refine expect_congr unifDigestVec fun v0 => ?_
      rw [prob_bind_pure]
      have hnd1 : (((u0, v0) :: tbl).map Prod.fst).Nodup := by
        simp only [List.map_cons, List.nodup_cons]; exact ⟨hnotmem, hnd⟩
      have hdet1 : ∀ kv ∈ (u0, v0) :: tbl, det kv.1 = none := by
        intro kv hkv
        rcases List.mem_cons.mp hkv with rfl | hrest
        · exact hdet0
        · exact hdet kv hrest
      have hext1 : ∀ u w, totalLookup det tbl u = some w →
          totalLookup det ((u0, v0) :: tbl) u = some w := by
        intro u w hu
        unfold totalLookup at hu ⊢
        cases hd : det u with
        | some x => rw [hd] at hu; exact hu
        | none =>
          rw [hd] at hu
          have hne : u0 ≠ u := fun heq => by
            subst heq; rw [htbl0] at hu; cases hu
          rw [lookupAssoc_cons_ne hne v0 tbl]; exact hu
      have hsound := evalVerify_sound p pk ctx msg sig det (p.hashCalls - 2) 2 ((u0, v0) :: tbl)
        (by omega) (fun i hi u hget => by
          match i with
          | 0 =>
            rw [verifyT_log_head0 hseed hg] at hget
            simp only [Option.some.injEq] at hget; subst hget
            simp [totalLookup, det, detReal_bindInput' hv hseed signed]
          | 1 =>
            rw [verifyT_log_head1 hseed hg, boundSeed_tmpHashModel_detReal hv hseed] at hget
            simp only [Option.some.injEq] at hget; subst hget
            change (totalLookup det ((u0, v0) :: tbl) u0).isSome = true
            simp [totalLookup, hdet0, lookupAssoc_cons_eq])
      have htbl := evalVerify_tbl_inv p pk ctx msg sig det (p.hashCalls - 2) ((u0, v0) :: tbl) hnd1 hdet1
      exact prob_eq_one_imp' (prob_and_eq_one' hsound htbl)
        (fun r ⟨⟨hall, hext, hvT⟩, ⟨hndF, hdetF, hsubF⟩⟩ =>
          ⟨hndF, hdetF, fun kv hkv => hsubF kv (List.mem_cons_of_mem _ hkv),
           hall, fun u w hu => hext u w (hext1 u w hu), by unfold verify; rw [hvT]⟩)

/-- Public wrapper of `finishVerify_inv_real` for reuse across game faithfulness proofs. -/
theorem finishVerify_real_faithful {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16) {Y_pub Y_sec : Adrs → Vector UInt8 32}
    {wctr : Nat → Nat → Bytes → Bytes} (signed : List (Bytes × Vector UInt8 32))
    (ctx msg sig : Bytes) (tbl : List (Bytes × Vector UInt8 32))
    (hnd : (tbl.map Prod.fst).Nodup)
    (hdet : ∀ kv ∈ tbl, detReal p seed skSeed Y_pub Y_sec wctr signed kv.1 = none) :
    let det := detReal p seed skSeed Y_pub Y_sec wctr signed
    prob (finishVerify p seed (pkRootY p Y_pub) det ctx msg sig tbl)
      (fun vr =>
        (vr.tblFinal.map Prod.fst).Nodup ∧
        (∀ kv ∈ vr.tblFinal, det kv.1 = none) ∧
        (∀ kv ∈ tbl, kv ∈ vr.tblFinal) ∧
        (∀ u ∈ vr.logV, (totalLookup det vr.tblFinal u).isSome = true) ∧
        (∀ u v, totalLookup det tbl u = some v → totalLookup det vr.tblFinal u = some v) ∧
        vr.ok = @verify (tmpHashModel det vr.tblFinal) p (seed ++ pkRootY p Y_pub) ctx msg sig) = 1 :=
  finishVerify_inv_real hv hseed signed ctx msg sig tbl hnd hdet

/-! ## Real execution invariant of `runAdvReal` -/

/-- Structural invariant maintained with probability 1 throughout `runAdvReal` (even when `badR = true`). -/
def RealStateInv (p : Params) (seed skSeed : Bytes) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes)
    (entries : List SignedEntry) (signed : List (Bytes × Vector UInt8 32))
    (remDs : List (Vector UInt8 32)) (tbl : List (Bytes × Vector UInt8 32)) : Prop :=
  (∀ d ∈ remDs, zeroOK p d.toList = true) ∧
  (signed.map Prod.fst).Nodup ∧
  (tbl.map Prod.fst).Nodup ∧
  (∀ kv ∈ signed, lookupHonest p seed skSeed Y_pub Y_sec wctr kv.1 = none) ∧
  (∀ kv ∈ tbl, detReal p seed skSeed Y_pub Y_sec wctr signed kv.1 = none) ∧
  (∀ kv ∈ signed, ∃ e ∈ entries,
    kv.1 = msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) e.record.r e.record.ctx e.record.msg e.record.ctr) ∧
  (∀ e ∈ entries,
    e.record.ctx.length ≤ 255 ∧ e.record.r.length = 16 ∧ e.record.ctr.length = 4 ∧
    zeroOK p e.digest.toList = true ∧
    e.parts = signY p Y_pub Y_sec wctr e.record.r e.record.ctr e.digest.toList ∧
    totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl
      (msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) e.record.r e.record.ctx e.record.msg e.record.ctr) =
      some e.digest)

private theorem runAdvReal_inv {p : Params} {seed skSeed : Bytes} (hseed : seed.length = 16)
    (Y_pub Y_sec : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes) :
    ∀ {Q q : Nat} (A : Adv Q q) (entries : List SignedEntry)
      (signed : List (Bytes × Vector UInt8 32)) (remDs : List (Vector UInt8 32))
      (tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes) (badR : Bool),
      RealStateInv p seed skSeed Y_pub Y_sec wctr entries signed remDs tbl →
      prob (runAdvReal p seed skSeed Y_pub Y_sec wctr A entries signed remDs tbl advQs badR)
        (fun st => RealStateInv p seed skSeed Y_pub Y_sec wctr st.entries st.signed st.remDs st.tbl) = 1
  | _, _, .output .., _, _, _, _, _, _, hinv => by
    simp only [runAdvReal, prob_pure]
    exact ite_eq_left hinv
  | _, _, .hashQuery u k, entries, signed, remDs, tbl, advQs, badR, hinv => by
    simp only [runAdvReal]
    cases hl : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl u with
    | some v =>
      exact runAdvReal_inv hseed Y_pub Y_sec wctr (k v) entries signed remDs tbl (u :: advQs) badR hinv
    | none =>
      have hdet0 : detReal p seed skSeed Y_pub Y_sec wctr signed u = none := by
        unfold totalLookup at hl
        cases hd : detReal p seed skSeed Y_pub Y_sec wctr signed u with
        | none => rfl | some _ => rw [hd] at hl; cases hl
      have htbl0 : lookupAssoc tbl u = none := by
        unfold totalLookup at hl
        rwa [hdet0] at hl
      have hnotmem : u ∉ tbl.map Prod.fst := by
        rw [List.mem_map]
        rintro ⟨kv, hkv, heq⟩
        exact lookupAssoc_eq_none_iff.mp htbl0 kv hkv heq
      simp only [prob_bind]
      rw [← expect_const unifDigestVec 1]
      refine expect_congr unifDigestVec fun v => ?_
      obtain ⟨hrem, hndS, hndT, hShon, hTdet, hSmem, hent⟩ := hinv
      refine runAdvReal_inv hseed Y_pub Y_sec wctr (k v) entries signed remDs ((u, v) :: tbl)
        (u :: advQs) badR ⟨hrem, hndS, ?_, hShon, ?_, hSmem, ?_⟩
      · simp only [List.map_cons, List.nodup_cons]; exact ⟨hnotmem, hndT⟩
      · intro kv hkv
        rcases List.mem_cons.mp hkv with rfl | hrest
        · exact hdet0
        · exact hTdet kv hrest
      · intro e he
        obtain ⟨hctx, hr, hctr, hz, hparts, hlu⟩ := hent e he
        refine ⟨hctx, hr, hctr, hz, hparts, ?_⟩
        let ue := msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) e.record.r e.record.ctx e.record.msg e.record.ctr
        have hne : u ≠ ue := fun heq => by subst heq; rw [hl] at hlu; cases hlu
        unfold totalLookup at hlu ⊢
        cases hd : detReal p seed skSeed Y_pub Y_sec wctr signed ue with
        | some w => rw [hd] at hlu; exact hlu
        | none => rw [hd] at hlu; rw [lookupAssoc_cons_ne hne v tbl]; exact hlu
  | _, _, .signQuery ctx msg k, entries, signed, remDs, tbl, advQs, badR, hinv => by
    unfold runAdvReal; dsimp only
    by_cases hctx : ctx.length ≤ 255
    · simp only [hctx, ↓reduceIte]
      cases hl : lookupEntry entries ctx msg with
      | some e =>
        exact runAdvReal_inv hseed Y_pub Y_sec wctr (k (some e.parts)) entries signed remDs tbl advQs badR hinv
      | none =>
        cases remDs with
        | nil =>
          exact runAdvReal_inv hseed Y_pub Y_sec wctr (k none) entries signed [] tbl advQs badR hinv
        | cons d rest =>
          obtain ⟨hrem, hndS, hndT, hShon, hTdet, hSmem, hent⟩ := hinv
          have hd_zero : zeroOK p d.toList = true := hrem d (List.mem_cons_self ..)
          have hrem_rest : ∀ d' ∈ rest, zeroOK p d'.toList = true :=
            fun d' hd' => hrem d' (List.mem_cons_of_mem _ hd')
          simp only [prob_bind]
          unfold unifSecret
          rw [expect_bind, ← expect_const (.unif (2 ^ 128) (Nat.two_pow_pos 128)) 1]
          refine expect_congr _ fun N => ?_
          rw [expect_pure]
          let r := be N.val 16
          have hr_len : r.length = 16 := be_length N.val 16
          let ctr := be 0 4
          have hctr_len : ctr.length = 4 := be_length 0 4
          let u := msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg ctr
          have hu_not_hon : lookupHonest p seed skSeed Y_pub Y_sec wctr u = none :=
            lookupHonest_eq_none_iff.mpr fun a ha => msgInput_ne_honestInputY hseed ha
          cases htbl_u : lookupAssoc tbl u with
          | some v =>
            by_cases hvz : zeroOK p v.toList = true
            · simp only [hvz, ↓reduceIte]
              have hdet_u : detReal p seed skSeed Y_pub Y_sec wctr signed u = none :=
                hTdet (u, v) (lookupAssoc_eq_some_mem htbl_u)
              refine runAdvReal_inv hseed Y_pub Y_sec wctr (k _) _ signed rest tbl advQs true
                ⟨hrem_rest, hndS, hndT, hShon, hTdet,
                  fun kv hkv => by
                    obtain ⟨e', he', heq⟩ := hSmem kv hkv
                    exact ⟨e', List.mem_cons_of_mem _ he', heq⟩,
                  fun e he => by
                    rcases List.mem_cons.mp he with rfl | hrest
                    · refine ⟨hctx, hr_len, hctr_len, hvz, rfl, ?_⟩
                      dsimp only [u, r, ctr] at hdet_u htbl_u
                      simp [totalLookup, hdet_u, htbl_u]
                    · exact hent e hrest⟩
            · simp only [hvz, Bool.false_eq_true, ↓reduceIte]
              exact runAdvReal_inv hseed Y_pub Y_sec wctr (k none) entries signed rest tbl advQs true
                ⟨hrem_rest, hndS, hndT, hShon, hTdet, hSmem, hent⟩
          | none =>
            have hu_not_signed : u ∉ signed.map Prod.fst := by
              rw [List.mem_map]
              rintro ⟨kv, hkv, hkeq⟩
              obtain ⟨e', he', hkv_eq⟩ := hSmem kv hkv
              obtain ⟨hctx', hr', hctr', -, -, -⟩ := hent e' he'
              have hminj := msgInput_inj (boundSeedY_length Y_pub) (boundSeedY_length Y_pub)
                (pkRootY_length p Y_pub) (pkRootY_length p Y_pub)
                hr' hr_len hctx' hctx hctr' hctr_len (hkv_eq.symm.trans hkeq)
              have hnone := List.find?_eq_none.mp hl e' he'
              simp [hminj.2.2.2.1, hminj.2.2.2.2.1] at hnone
            have hndS' : (((u, d) :: signed).map Prod.fst).Nodup := by
              simp only [List.map_cons, List.nodup_cons]; exact ⟨hu_not_signed, hndS⟩
            have hShon' : ∀ kv ∈ (u, d) :: signed, lookupHonest p seed skSeed Y_pub Y_sec wctr kv.1 = none := by
              intro kv hkv
              rcases List.mem_cons.mp hkv with rfl | hrest
              · exact hu_not_hon
              · exact hShon kv hrest
            have hTdet' : ∀ kv ∈ tbl, detReal p seed skSeed Y_pub Y_sec wctr ((u, d) :: signed) kv.1 = none := by
              intro kv hkv
              have hprev := hTdet kv hkv
              have hne : u ≠ kv.1 := fun heq => by
                have hnone := lookupAssoc_eq_none_iff.mp htbl_u kv hkv
                exact hnone heq.symm
              unfold detReal at hprev ⊢
              cases hlh : lookupHonest p seed skSeed Y_pub Y_sec wctr kv.1 with
              | some _ => rw [hlh] at hprev; cases hprev
              | none =>
                rw [hlh] at hprev
                rw [lookupAssoc_cons_ne hne d signed]
                exact hprev
            refine runAdvReal_inv hseed Y_pub Y_sec wctr (k _) _ ((u, d) :: signed) rest tbl advQs badR
              ⟨hrem_rest, hndS', hndT, hShon', hTdet', ?_, ?_⟩
            · intro kv hkv
              rcases List.mem_cons.mp hkv with rfl | hrest
              · exact ⟨_, List.mem_cons_self .., rfl⟩
              · obtain ⟨e', he', heq⟩ := hSmem kv hrest
                exact ⟨e', List.mem_cons_of_mem _ he', heq⟩
            · intro e he
              rcases List.mem_cons.mp he with rfl | hrest
              · refine ⟨hctx, hr_len, hctr_len, hd_zero, rfl, ?_⟩
                change totalLookup (detReal p seed skSeed Y_pub Y_sec wctr ((u, d) :: signed)) tbl u = some d
                simp [totalLookup, detReal, hu_not_hon, lookupAssoc_cons_eq]
              · obtain ⟨hctx', hr', hctr', hz', hparts', hlu'⟩ := hent e hrest
                refine ⟨hctx', hr', hctr', hz', hparts', ?_⟩
                let ue := msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) e.record.r e.record.ctx e.record.msg e.record.ctr
                have hne : u ≠ ue := fun heq => by
                  have hminj := msgInput_inj (boundSeedY_length Y_pub) (boundSeedY_length Y_pub)
                    (pkRootY_length p Y_pub) (pkRootY_length p Y_pub)
                    hr_len hr' hctx hctx' hctr_len hctr' heq
                  have hnone := List.find?_eq_none.mp hl e hrest
                  simp [hminj.2.2.2.1, hminj.2.2.2.2.1] at hnone
                unfold totalLookup detReal at hlu' ⊢
                cases hlh : lookupHonest p seed skSeed Y_pub Y_sec wctr ue with
                | some w => rw [hlh] at hlu'; exact hlu'
                | none =>
                  rw [hlh] at hlu'
                  rw [lookupAssoc_cons_ne hne d signed]
                  exact hlu'
    · simp only [hctx, ↓reduceIte]
      exact runAdvReal_inv hseed Y_pub Y_sec wctr (k none) entries signed remDs tbl advQs badR hinv

/-! ## In-game completeness and oracle faithfulness -/

/-- Full consistency, oracle faithfulness, and in-game completeness predicate for an outcome
`(skSeed, Y_sec, st, vr)` of `sufCmaGameFull`. -/
def GameFaithfulAndComplete (p : Params) (seed : Bytes) (Y_pub : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (skSeed : Bytes) (Y_sec : Adrs → Vector UInt8 32)
    (st : GameState) (vr : VerifyOutcome) : Prop :=
  let H := mkHashModel p seed skSeed Y_pub Y_sec wctr st.signed vr.tblFinal
  let pk := seed ++ @pkRoot H p seed skSeed
  pk = seed ++ pkRootY p Y_pub ∧
  (∀ a, IsKeyDomain p a →
    H.sha256 (honestInputY p seed skSeed Y_pub Y_sec wctr a) = combineY Y_pub Y_sec a) ∧
  (∀ kv ∈ st.signed, H.sha256 kv.1 = kv.2) ∧
  (∀ kv ∈ vr.tblFinal, H.sha256 kv.1 = kv.2) ∧
  (∀ u ∈ vr.logV, (totalLookup (detReal p seed skSeed Y_pub Y_sec wctr st.signed) vr.tblFinal u).isSome = true) ∧
  vr.ok = @verify H p pk st.ctx st.msg st.sig ∧
  (∀ e ∈ st.entries,
    e.parts = @sign H p seed skSeed e.record.r e.record.ctr wctr e.record.ctx e.record.msg ∧
    @verify H p pk e.record.ctx e.record.msg e.parts.bytes = true)

private theorem layerHonestP_eq_honestP [HashModel] (p : Params) (seed' skSeed : Bytes) (j g : Nat) :
    layerHonestP p seed' skSeed j g = honestP p seed' skSeed j g := by
  cases j <;> rfl

/-- **In-game completeness and oracle faithfulness**: with probability `1` in `sufCmaGameFull`,
there is one total `HashModel` `H := mkHashModel p seed skSeed Y_pub Y_sec wctr st.signed vr.tblFinal`
under which `pkRoot`, every honest key-domain input, every signed message digest, every lazy hash
answer returned to `A`, every verification query, `Fv.verify` on the forgery attempt, and both
`Fv.sign` and `Fv.verify = true` on every signature returned by the signing oracle all hold. -/
theorem sufCmaGame_faithful_complete {p : Params} (hv : p.Valid) {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable p Y_pub wctr) (Q q : Nat) (A : Bytes → Adv Q q) :
    prob (sufCmaGameFull p seed Y_pub wctr Q q A)
      (fun r => GameFaithfulAndComplete p seed Y_pub wctr r.1 r.2.1 r.2.2.1 r.2.2.2) = 1 := by
  unfold sufCmaGameFull
  refine prob_bind_eq_one_of (prob_unifValidDigests_zeroOK hv q) fun Ds ⟨_, hDs_zero⟩ => ?_
  rw [prob_bind, ← expect_const unifSecret 1]
  refine expect_congr unifSecret fun skSeed => ?_
  rw [prob_bind, ← expect_const (sampleMap (secDomainAdrs p)) 1]
  refine expect_congr (sampleMap (secDomainAdrs p)) fun Y_sec => ?_
  rw [prob_bind_pure]
  unfold realInnerFull
  have hst := runAdvReal_inv (skSeed := skSeed) hseed Y_pub Y_sec wctr (A (seed ++ pkRootY p Y_pub))
    [] [] Ds [] [] false ⟨hDs_zero, List.nodup_nil, List.nodup_nil, by simp, by simp, by simp, by simp⟩
  refine prob_bind_eq_one_of hst fun st hstInv => ?_
  obtain ⟨_, hndS, hndT, hShon, hTdet, _, hent⟩ := hstInv
  rw [prob_bind_pure]
  have hfin := finishVerify_inv_real hv hseed st.signed st.ctx st.msg st.sig st.tbl hndT hTdet
  refine prob_eq_one_imp' hfin fun vr hvr => ?_
  obtain ⟨hndF, hdetF, _, hallV, hext, hok⟩ := hvr
  let H := mkHashModel p seed skSeed Y_pub Y_sec wctr st.signed vr.tblFinal
  have hH_eq : tmpHashModel (detReal p seed skSeed Y_pub Y_sec wctr st.signed) vr.tblFinal = H :=
    tmpHashModel_detReal_eq_mkHashModel p seed skSeed Y_pub Y_sec wctr st.signed vr.tblFinal
  have hroot : @pkRoot H p seed skSeed = pkRootY p Y_pub := pkRoot_mkHashModel hv hseed
  have hbound : @boundSeed H p seed = boundSeedY Y_pub := boundSeed_mkHashModel hv hseed
  refine ⟨by simp [hroot], ?_, ?_, ?_, hallV, ?_, ?_⟩
  · intro a ha
    exact mkHashModel_honestInputY hv hseed skSeed Y_pub Y_sec wctr st.signed vr.tblFinal ha
  · intro kv hkv
    have hhon := hShon kv hkv
    have hlu := lookupAssoc_of_nodup_mem hndS hkv
    change mkHashModelFn p seed skSeed Y_pub Y_sec wctr st.signed vr.tblFinal kv.1 = kv.2
    unfold mkHashModelFn
    rw [hhon, hlu]
  · intro kv hkv
    have hdet0 := hdetF kv hkv
    have hhon : lookupHonest p seed skSeed Y_pub Y_sec wctr kv.1 = none := by
      unfold detReal at hdet0
      cases hlh : lookupHonest p seed skSeed Y_pub Y_sec wctr kv.1 with
      | none => rfl | some _ => rw [hlh] at hdet0; cases hdet0
    have hsig0 : lookupAssoc st.signed kv.1 = none := by
      unfold detReal at hdet0
      rwa [hhon] at hdet0
    have hlu := lookupAssoc_of_nodup_mem hndF hkv
    change mkHashModelFn p seed skSeed Y_pub Y_sec wctr st.signed vr.tblFinal kv.1 = kv.2
    unfold mkHashModelFn
    rw [hhon, hsig0, hlu]
  · rw [hok, hH_eq, hroot]
  · intro e he
    obtain ⟨hctx, hr, hctr, hz, hparts, hlu⟩ := hent e he
    let u := msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) e.record.r e.record.ctx e.record.msg e.record.ctr
    have hluF : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr st.signed) vr.tblFinal u = some e.digest :=
      hext u e.digest hlu
    have hsha : H.sha256 u = e.digest := by
      rw [← hH_eq]
      change (totalLookup (detReal p seed skSeed Y_pub Y_sec wctr st.signed) vr.tblFinal u).getD defaultVec32 = e.digest
      rw [hluF]; rfl
    have hsign_eq : @sign H p seed skSeed e.record.r e.record.ctr wctr e.record.ctx e.record.msg = e.parts := by
      rw [hparts]
      exact sign_mkHashModel hv hseed hsha
    refine ⟨hsign_eq.symm, ?_⟩
    rw [← hsign_eq]
    have hp_val : p.valid = true := (Params.valid_iff p).mpr hv
    have hzeroH : zeroOK p (@hash H (msgInput (@boundSeed H p seed) (@pkRoot H p seed skSeed)
        e.record.r e.record.ctx e.record.msg e.record.ctr)).val = true := by
      rw [hbound, hroot]
      change zeroOK p (H.sha256 u).toList = true
      rw [hsha]
      exact hz
    have hidx_eq : leafIndex p (@hash H (msgInput (@boundSeed H p seed) (@pkRoot H p seed skSeed)
        e.record.r e.record.ctx e.record.msg e.record.ctr)).val = leafIndex p e.digest.toList := by
      rw [hbound, hroot]
      change leafIndex p (H.sha256 u).toList = _
      rw [hsha]
    have hg_lt : ∀ j < p.d,
        leafIndex p e.digest.toList / 2 ^ (p.heights.take j).sum < 2 ^ (p.h - (p.heights.take j).sum) := by
      intro j hj
      have hs_le : (p.heights.take j).sum ≤ p.h := by
        unfold Params.h
        have := congrArg List.sum (List.take_append_drop j p.heights)
        rw [List.sum_append] at this; omega
      apply Nat.div_lt_of_lt_mul
      rw [← Nat.pow_add, Nat.add_sub_of_le hs_le]
      exact leafIndex_lt p e.digest.toList
    refine @sign_complete_honest H p hp_val seed skSeed e.record.r e.record.ctr e.record.ctx e.record.msg wctr
      hseed hr hctr hctx hzeroH ?_ ?_
    · intro j hj
      dsimp only
      rw [hidx_eq, hbound, layerHonestP_eq_honestP, honestP_mkHashModel hv hseed hj (hg_lt j hj)]
      exact (hpub j hj _ (hg_lt j hj)).1
    · intro j hj
      dsimp only
      rw [hidx_eq, hbound, layerHonestP_eq_honestP, honestP_mkHashModel hv hseed hj (hg_lt j hj)]
      have hdom : IsKeyDomain p (.wotsDigest j (leafIndex p e.digest.toList / 2 ^ (p.heights.take j).sum)) :=
        ⟨⟨hj, hg_lt j hj⟩, fun h => by cases h⟩
      have hwd : (@hash H (wotsDigestInput (boundSeedY Y_pub) j
          (leafIndex p e.digest.toList / 2 ^ (p.heights.take j).sum)
          (honestPY p Y_pub j (leafIndex p e.digest.toList / 2 ^ (p.heights.take j).sum))
          (wctr j (leafIndex p e.digest.toList / 2 ^ (p.heights.take j).sum)
            (honestPY p Y_pub j (leafIndex p e.digest.toList / 2 ^ (p.heights.take j).sum))))).val =
          (Y_pub (.wotsDigest j (leafIndex p e.digest.toList / 2 ^ (p.heights.take j).sum))).toList := by
        have h1 := mkHashModel_honestInputY hv hseed skSeed Y_pub Y_sec wctr st.signed vr.tblFinal hdom
        simpa [H, hash, wotsDigestInput, honestInputY, honestPayloadY, combineY, isSecAdrs] using
          congrArg Vector.toList h1
      rw [hwd]
      exact (hpub j hj _ (hg_lt j hj)).2

/-! ## Active verification and replay resistance sanity checks -/

/-- Simple replay adversary: queries `signQuery ctx msg` once and outputs the returned signature. -/
def replayAdv (ctx msg : Bytes) : Adv 0 1 :=
  .signQuery ctx msg fun
    | some parts => .output ctx msg parts.bytes
    | none => .output [] [] []

/-- When `ctx.length ≤ 255`, the signing oracle answers `replayAdv ctx msg` with an accepting
signature with probability `1` inside `sufCmaGameFull` (ruling out vacuous verifier rejection). -/
theorem replayAdv_verifies_in_game {p : Params} (hv : p.Valid) {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable p Y_pub wctr) {ctx msg : Bytes} (hctx : ctx.length ≤ 255) :
    prob (sufCmaGameFull p seed Y_pub wctr 0 1 (fun _ => replayAdv ctx msg))
      (fun r => r.2.2.2.ok = true ∧ isFreshForgery r.2.2.1.entries r.2.2.1.ctx r.2.2.1.msg r.2.2.1.sig = false) = 1 := by
  have hfc := sufCmaGame_faithful_complete hv hseed hpub 0 1 (fun _ => replayAdv ctx msg)
  have hshape : prob (sufCmaGameFull p seed Y_pub wctr 0 1 (fun _ => replayAdv ctx msg))
      (fun r => ∃ e ∈ r.2.2.1.entries,
        r.2.2.1.ctx = e.record.ctx ∧ r.2.2.1.msg = e.record.msg ∧ r.2.2.1.sig = e.parts.bytes) = 1 := by
    unfold sufCmaGameFull
    refine prob_bind_eq_one_of (prob_unifValidDigests_zeroOK hv 1) fun Ds ⟨hlen, _⟩ => ?_
    cases Ds with
    | nil => simp at hlen
    | cons d rest =>
      rw [prob_bind, ← expect_const unifSecret 1]
      refine expect_congr unifSecret fun skSeed => ?_
      rw [prob_bind, ← expect_const (sampleMap (secDomainAdrs p)) 1]
      refine expect_congr (sampleMap (secDomainAdrs p)) fun Y_sec => ?_
      rw [prob_bind_pure]
      unfold realInnerFull replayAdv runAdvReal
      simp only [hctx, ↓reduceIte, lookupEntry, List.find?_nil, lookupAssoc, prob_bind]
      rw [← expect_const unifSecret 1]
      refine expect_congr unifSecret fun r => ?_
      simp only [runAdvReal, expect_pure]
      rw [← expect_const _ 1]
      refine expect_congr _ fun vr => ?_
      exact ite_eq_left ⟨_, List.mem_cons_self .., rfl, rfl, rfl⟩
  refine prob_eq_one_imp' (prob_and_eq_one' hfc hshape) fun r ⟨hcomp, ⟨e, he, hceq, hmeq, hseq⟩⟩ => ?_
  obtain ⟨_, _, _, _, _, hok, hent⟩ := hcomp
  obtain ⟨_, hver⟩ := hent e he
  refine ⟨?_, ?_⟩
  · rw [hok, hceq, hmeq, hseq, hver]
  · unfold isFreshForgery
    rw [List.all_eq_false]
    exact ⟨e, he, by simp [hceq, hmeq, hseq]⟩

/-- Replaying a queried signature wins `sufCmaGame` with probability `0` (for every `ctx, msg`). -/
theorem replayAdv_loses {p : Params} (hv : p.Valid) {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable p Y_pub wctr) (ctx msg : Bytes) :
    prob (sufCmaGame p seed Y_pub wctr 0 1 (fun _ => replayAdv ctx msg)) (· = true) = 0 := by
  by_cases hctx : ctx.length ≤ 255
  · rw [sufCmaGame_eq_full]
    have h1 := replayAdv_verifies_in_game (msg := msg) hv hseed hpub hctx
    have hle : prob (sufCmaGameFull p seed Y_pub wctr 0 1 (fun _ => replayAdv ctx msg))
          (fun r => r.2.2.2.ok = true ∧ isFreshForgery r.2.2.1.entries r.2.2.1.ctx r.2.2.1.msg r.2.2.1.sig = true) ≤
        prob (sufCmaGameFull p seed Y_pub wctr 0 1 (fun _ => replayAdv ctx msg))
          (fun r => ¬ (r.2.2.2.ok = true ∧ isFreshForgery r.2.2.1.entries r.2.2.1.ctx r.2.2.1.msg r.2.2.1.sig = false)) :=
      prob_mono _ fun r ⟨_, htrue⟩ ⟨_, hfalse⟩ => by rw [htrue] at hfalse; cases hfalse
    rw [prob_not_eq_zero' h1] at hle
    exact nnq_le_antisymm' hle (zero_le _)
  · unfold sufCmaGame realInner replayAdv
    simp only [prob_bind]
    rw [← expect_zero (unifValidDigests p 1)]
    refine expect_congr _ fun Ds => ?_
    rw [← expect_zero unifSecret]
    refine expect_congr _ fun skSeed => ?_
    rw [← expect_zero (sampleMap (secDomainAdrs p))]
    refine expect_congr _ fun Y_sec => ?_
    unfold runAdvReal
    dsimp only
    rw [ite_eq_right hctx]
    simp only [runAdvReal, expect_pure]
    have hsig_ne : 0 ≠ p.sigLen := by
      simp only [Params.sigLen]
      omega
    have hguard : verifyGuard p (seed ++ pkRootY p Y_pub) [] [] = false := by
      simp [verifyGuard, hsig_ne]
    unfold finishVerify
    dsimp only
    rw [hguard]
    simp only [Bool.false_eq_true, ↓reduceIte, prob_pure]
    exact ite_eq_right (by decide)

/-! ## Non-vacuity of `ValidPubTable` for `B34_37C` and `B32_37` -/

/-- A concrete 32-byte digest accepted by WOTS+C (`digits`) for `lgw = 4, l = 32, T = 136`
(22 nibbles of `15`, 1 nibble of `14`, 9 nibbles of `0`: `Σ (15 − c_i) = 136`). -/
def validWotsDigest32 : Vector UInt8 32 :=
  ⟨#[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
     0xff, 0xff, 0xff, 0xe0, 0x00, 0x00, 0x00, 0x00,
     0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], by decide⟩

theorem B34_37C_validPubTable_nonempty :
    ∃ Y_pub wctr, ValidPubTable B34_37C Y_pub wctr := by
  refine ⟨fun _ => validWotsDigest32, fun _ _ _ => be 0 4, fun _ _ _ _ => ⟨be_length 0 4, ?_⟩⟩
  dsimp only
  decide

theorem B32_37_validPubTable_nonempty :
    ∃ Y_pub wctr, ValidPubTable B32_37 Y_pub wctr := by
  refine ⟨fun _ => validWotsDigest32, fun _ _ _ => be 0 4, fun _ _ _ _ => ⟨be_length 0 4, ?_⟩⟩
  dsimp only
  decide

end Security
end Fv
