import Fv.Security.UniformOracle
import Fv.Security.Correctness

/-! # In-game completeness, oracle faithfulness, and non-vacuity for `sufCmaGameUniformPub`

Counterpart of `Fv.Security.Correctness` for the uniform-oracle SUF-CMA game (`sufCmaGameUniformPub`
and `sufCmaGameRealMsgCtrWithRej`):

1. **Full-outcome uniform game (`sufCmaGameUniformPubFull`, `sufCmaGameUniformPub_eq_full`)**:
   returns `none` when a WOTS+C counter search exhausts `maxWotsCtr`, and
   `some (Y_pub, wctr, skSeed, Y_sec, st, vr)` otherwise, with `sufCmaGameUniformPub` as its exact
   win-bit projection.
2. **In-game completeness and oracle faithfulness (`sufCmaGameRealMsgCtrWithRej_faithful_complete`,
   `sufCmaGameUniformPub_faithful_complete`)**: with probability `1`, whenever key generation succeeds,
   there is one total `Fv.HashModel`
   `H := mkHashModel p seed skSeed Y_pub Y_sec wctr st.signed vr.tblFinal` under which `pkRoot`, every
   honest key-domain input, every recorded counter-search digest in `st.signed` (both rejected WOTS+C
   and message-digest trials and accepted digests), every lazy oracle answer in `vr.tblFinal`,
   `vr.ok = @Fv.verify H ...`, and both `e.parts = @Fv.sign H ...` and `@Fv.verify H ... e.parts.bytes = true`
   for every signature returned by the signing oracle all hold.
3. **Active verification and replay resistance (`replayAdv_uniformPub_verifies_eq`,
   `B34_37C_replayAdv_uniformPub_verifies_pos`, `B32_37_replayAdv_uniformPub_verifies_pos`,
   `replayAdv_uniformPub_loses`)**: on `ctx.length ≤ 255`, `replayAdv ctx msg` receives an accepting
   signature (`vr.ok = true`, `isFreshForgery = false`) with exact probability
   `Pr[samplePubWithWotsCtr succeeds] · Pr[sampleCtrTrace succeeds]` (strictly positive for `B34_37C`
   and `B32_37` whenever `1 ≤ maxWotsCtr, maxMsgCtr ≤ 2^32`), and wins `sufCmaGameUniformPub` with
   probability `0`. -/

namespace Fv
namespace Security

open NNQ Dist Fv.Sets

/-! ## Small probability-1 helpers -/

private theorem prob_and_eq_one {α : Type} {d : Dist α} {P Q : α → Prop}
    (hP : prob d P = 1) (hQ : prob d Q = 1) : prob d (fun a => P a ∧ Q a) = 1 := by
  have h1 := prob_and_of_prob_one (Q := Q) hP
  exact h1.symm.trans hQ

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
  exact nnq_le_antisymm (prob_le_one _ _) hle

/-! ## Full-outcome uniform game -/

/-- Full-outcome version of `sufCmaGameRealMsgCtrWithRej`, returning `(skSeed, Y_sec, st, vr)`. -/
def sufCmaGameRealMsgCtrWithRejFull (p : Params) (seed : Bytes) (Y_pub : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (rejWots : List (Bytes × Vector UInt8 32))
    (maxCtr Q q : Nat) (A : Bytes → Adv Q q) :
    Dist (Bytes × (Adrs → Vector UInt8 32) × CtrGameState × VerifyOutcome) :=
  let pk := seed ++ pkRootY p Y_pub
  .bind unifSecret fun skSeed =>
  .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
  .bind (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (A pk) [] [] rejWots [] []) fun st =>
  .bind (finishVerify p seed (pkRootY p Y_pub)
      (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
  .pure (skSeed, Y_sec, st, vr)

/-- Full-outcome version of `sufCmaGameUniformPub`, returning `none` if a WOTS+C counter search
exhausts `maxWotsCtr`, and `some (Y_pub, wctr, skSeed, Y_sec, st, vr)` otherwise. -/
def sufCmaGameUniformPubFull (p : Params) (seed : Bytes) (maxWotsCtr maxMsgCtr Q q : Nat)
    (A : Bytes → Adv Q q) :
    Dist (Option ((Adrs → Vector UInt8 32) × (Nat → Nat → Bytes → Bytes) ×
      Bytes × (Adrs → Vector UInt8 32) × CtrGameState × VerifyOutcome)) :=
  .bind (samplePubWithWotsCtr p maxWotsCtr) fun
    | none => .pure none
    | some (Y_pub, wctr, rejWots) =>
      .bind (sufCmaGameRealMsgCtrWithRejFull p seed Y_pub wctr rejWots maxMsgCtr Q q A) fun r =>
      .pure (some (Y_pub, wctr, r.1, r.2.1, r.2.2.1, r.2.2.2))

/-- `sufCmaGameUniformPub` is the exact win-bit projection of `sufCmaGameUniformPubFull`. -/
theorem sufCmaGameUniformPub_eq_full (p : Params) (seed : Bytes) (maxWotsCtr maxMsgCtr Q q : Nat)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPub p seed maxWotsCtr maxMsgCtr Q q A) (· = true) =
      prob (sufCmaGameUniformPubFull p seed maxWotsCtr maxMsgCtr Q q A)
        (fun
          | none => False
          | some (_, _, _, _, st, vr) =>
            vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = true) := by
  unfold sufCmaGameUniformPub sufCmaGameUniformPubFull
  rw [prob_bind, prob_bind]
  refine expect_congr (samplePubWithWotsCtr p maxWotsCtr) fun opt => ?_
  cases opt with
  | none =>
    simp only [prob_pure]
    rw [ite_eq_right (by decide), ite_eq_right (fun h : False => h)]
  | some triple =>
    rcases triple with ⟨Y_pub, wctr, rejWots⟩
    unfold sufCmaGameRealMsgCtrWithRej sufCmaGameRealMsgCtrWithRejFull
    simp only [prob_bind]
    refine expect_congr unifSecret fun skSeed =>
      expect_congr (sampleMap (secDomainAdrs p)) fun Y_sec =>
      expect_congr _ fun st =>
      expect_congr _ fun vr => ?_
    simp only [prob_pure, expect_pure]
    by_cases h : vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = true
    · have h' : (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig) = true := by
        simp [h.1, h.2]
      rw [ite_eq_left h', ite_eq_left h]
    · have h' : ¬ ((vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig) = true) := by
        rw [Bool.and_eq_true]; exact h
      rw [ite_eq_right h', ite_eq_right h]

/-! ## State invariant of `searchMsgCtr` and `runAdvRealMsgCtr` -/

/-- Structural invariant maintained with probability `1` throughout `runAdvRealMsgCtr`. -/
def CtrStateInv (p : Params) (seed skSeed : Bytes) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes)
    (entries : List SignedEntry) (signed tbl : List (Bytes × Vector UInt8 32)) : Prop :=
  (signed.map Prod.fst).Nodup ∧
  (tbl.map Prod.fst).Nodup ∧
  (∀ kv ∈ signed, lookupHonest p seed skSeed Y_pub Y_sec wctr kv.1 = none) ∧
  (∀ kv ∈ tbl, detReal p seed skSeed Y_pub Y_sec wctr signed kv.1 = none) ∧
  (∀ e ∈ entries,
    e.record.ctx.length ≤ 255 ∧ e.record.r.length = 16 ∧ e.record.ctr.length = 4 ∧
    zeroOK p e.digest.toList = true ∧
    e.parts = signY p Y_pub Y_sec wctr e.record.r e.record.ctr e.digest.toList ∧
    totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl
      (msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) e.record.r e.record.ctx e.record.msg e.record.ctr) =
      some e.digest)

private theorem searchMsgCtr_inv {p : Params} {seed skSeed r ctx msg : Bytes}
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (entries : List SignedEntry) (tbl : List (Bytes × Vector UInt8 32)) :
    ∀ (rem c : Nat) (signed : List (Bytes × Vector UInt8 32)),
      CtrStateInv p seed skSeed Y_pub Y_sec wctr entries signed tbl →
      prob (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
          (detReal p seed skSeed Y_pub Y_sec wctr) tbl c rem signed)
        (fun res =>
          CtrStateInv p seed skSeed Y_pub Y_sec wctr entries res.2 tbl ∧
          ∀ ctr v, res.1 = some (ctr, v) →
            ctr.length = 4 ∧ zeroOK p v.toList = true ∧
            totalLookup (detReal p seed skSeed Y_pub Y_sec wctr res.2) tbl
              (msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg ctr) = some v) = 1
  | 0, _, signed, hinv => by
    simp only [searchMsgCtr, prob_pure]
    exact ite_eq_left ⟨hinv, fun _ _ h => by cases h⟩
  | rem + 1, c, signed, hinv => by
    unfold searchMsgCtr
    dsimp only
    cases hl : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl
        (msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg (be c 4)) with
    | some v =>
      dsimp only
      cases hz : zeroOK p v.toList with
      | true =>
        simp only [↓reduceIte, prob_pure]
        refine ite_eq_left ⟨hinv, fun ctr' v' heq => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨be_length c 4, hz, hl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact searchMsgCtr_inv entries tbl rem (c + 1) signed hinv
    | none =>
      let u := msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg (be c 4)
      change totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl u = none at hl
      have hdet0 : detReal p seed skSeed Y_pub Y_sec wctr signed u = none := by
        unfold totalLookup at hl
        cases hd : detReal p seed skSeed Y_pub Y_sec wctr signed u with
        | none => rfl | some _ => rw [hd] at hl; cases hl
      have hhon0 : lookupHonest p seed skSeed Y_pub Y_sec wctr u = none := by
        unfold detReal at hdet0
        cases hh : lookupHonest p seed skSeed Y_pub Y_sec wctr u with
        | none => rfl | some _ => rw [hh] at hdet0; cases hdet0
      have hsig0 : lookupAssoc signed u = none := by
        unfold detReal at hdet0
        rwa [hhon0] at hdet0
      have htbl0 : lookupAssoc tbl u = none := by
        unfold totalLookup at hl
        rwa [hdet0] at hl
      have hu_notS : u ∉ signed.map Prod.fst := by
        rw [List.mem_map]
        rintro ⟨kv, hkv, heq⟩
        exact lookupAssoc_eq_none_iff.mp hsig0 kv hkv heq
      rw [prob_bind, ← expect_const unifDigestVec 1]
      refine expect_congr unifDigestVec fun v => ?_
      obtain ⟨hndS, hndT, hShon, hTdet, hent⟩ := hinv
      have hinv' : CtrStateInv p seed skSeed Y_pub Y_sec wctr entries ((u, v) :: signed) tbl := by
        refine ⟨by simp only [List.map_cons, List.nodup_cons]; exact ⟨hu_notS, hndS⟩, hndT, ?_, ?_, ?_⟩
        · intro kv hkv
          rcases List.mem_cons.mp hkv with rfl | hrest
          · exact hhon0
          · exact hShon kv hrest
        · intro kv hkv
          have hprev := hTdet kv hkv
          have hne : u ≠ kv.1 := fun heq => lookupAssoc_eq_none_iff.mp htbl0 kv hkv heq.symm
          unfold detReal at hprev ⊢
          cases hh : lookupHonest p seed skSeed Y_pub Y_sec wctr kv.1 with
          | some _ => rw [hh] at hprev; cases hprev
          | none =>
            rw [hh] at hprev
            rw [lookupAssoc_cons_ne hne v signed]
            exact hprev
        · intro e he
          obtain ⟨hctx, hr, hctr, hz, hparts, hlu⟩ := hent e he
          refine ⟨hctx, hr, hctr, hz, hparts, ?_⟩
          let ue := msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) e.record.r e.record.ctx e.record.msg e.record.ctr
          have hne : u ≠ ue := fun heq => by rw [heq] at hl; rw [hl] at hlu; cases hlu
          unfold totalLookup detReal at hlu ⊢
          cases hh : lookupHonest p seed skSeed Y_pub Y_sec wctr ue with
          | some _ => rw [hh] at hlu; exact hlu
          | none =>
            rw [hh] at hlu
            rw [lookupAssoc_cons_ne hne v signed]
            exact hlu
      cases hz : zeroOK p v.toList with
      | true =>
        simp only [↓reduceIte, prob_pure]
        refine ite_eq_left ⟨hinv', fun ctr' v' heq => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        refine ⟨be_length c 4, hz, ?_⟩
        change totalLookup (detReal p seed skSeed Y_pub Y_sec wctr ((u, v) :: signed)) tbl u = some v
        simp [totalLookup, detReal, hhon0, lookupAssoc_cons_eq]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact searchMsgCtr_inv entries tbl rem (c + 1) ((u, v) :: signed) hinv'

private theorem runAdvRealMsgCtr_inv {p : Params} {seed skSeed : Bytes}
    (Y_pub Y_sec : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes) (maxCtr : Nat) :
    ∀ {Q q : Nat} (A : Adv Q q) (entries : List SignedEntry)
      (cache : List (Bytes × Bytes × Option SigParts))
      (signed tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes),
      CtrStateInv p seed skSeed Y_pub Y_sec wctr entries signed tbl →
      prob (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr A entries cache signed tbl advQs)
        (fun st => CtrStateInv p seed skSeed Y_pub Y_sec wctr st.entries st.signed st.tbl) = 1
  | _, _, .output .., _, _, _, _, _, hinv => by
    simp only [runAdvRealMsgCtr, prob_pure]
    exact ite_eq_left hinv
  | _, _, .hashQuery u k, entries, cache, signed, tbl, advQs, hinv => by
    unfold runAdvRealMsgCtr
    cases hl : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl u with
    | some v =>
      exact runAdvRealMsgCtr_inv Y_pub Y_sec wctr maxCtr (k v) entries cache signed tbl (u :: advQs) hinv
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
      rw [prob_bind, ← expect_const unifDigestVec 1]
      refine expect_congr unifDigestVec fun v => ?_
      obtain ⟨hndS, hndT, hShon, hTdet, hent⟩ := hinv
      refine runAdvRealMsgCtr_inv Y_pub Y_sec wctr maxCtr (k v) entries cache signed ((u, v) :: tbl)
        (u :: advQs) ⟨hndS, ?_, hShon, ?_, ?_⟩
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
  | _, _, .signQuery ctx msg k, entries, cache, signed, tbl, advQs, hinv => by
    unfold runAdvRealMsgCtr
    by_cases hctx : ctx.length ≤ 255
    · rw [ite_eq_left hctx]
      cases lookupCache cache ctx msg with
      | some res =>
        exact runAdvRealMsgCtr_inv Y_pub Y_sec wctr maxCtr (k res) entries cache signed tbl advQs hinv
      | none =>
        unfold unifSecret
        rw [prob_bind, expect_bind, ← expect_const (.unif (2 ^ 128) (Nat.two_pow_pos 128)) 1]
        refine expect_congr _ fun N => ?_
        rw [expect_pure]
        let r := be N.val 16
        have hr_len : r.length = 16 := be_length N.val 16
        have hsearch := searchMsgCtr_inv (seed := seed) (skSeed := skSeed) (r := r) (ctx := ctx) (msg := msg)
          (Y_pub := Y_pub) (Y_sec := Y_sec) (wctr := wctr) entries tbl maxCtr 0 signed hinv
        refine prob_bind_eq_one_of hsearch fun res ⟨hinv', hres⟩ => ?_
        cases hopt : res.1 with
        | none =>
          exact runAdvRealMsgCtr_inv Y_pub Y_sec wctr maxCtr (k none) entries _ res.2 tbl advQs hinv'
        | some cv =>
          rcases cv with ⟨ctr, v⟩
          obtain ⟨hctr, hz, hlu⟩ := hres ctr v hopt
          obtain ⟨hndS, hndT, hShon, hTdet, hent⟩ := hinv'
          have hinv'' : CtrStateInv p seed skSeed Y_pub Y_sec wctr
              (⟨⟨ctx, msg, r, ctr⟩, signY p Y_pub Y_sec wctr r ctr v.toList, v⟩ :: entries) res.2 tbl :=
            ⟨hndS, hndT, hShon, hTdet, fun e he => by
              rcases List.mem_cons.mp he with rfl | hrest
              · exact ⟨hctx, hr_len, hctr, hz, rfl, hlu⟩
              · exact hent e hrest⟩
          exact runAdvRealMsgCtr_inv Y_pub Y_sec wctr maxCtr (k (some _)) _ _ res.2 tbl advQs hinv''
    · rw [ite_eq_right hctx]
      exact runAdvRealMsgCtr_inv Y_pub Y_sec wctr maxCtr (k none) entries cache signed tbl advQs hinv

/-! ## In-game completeness and oracle faithfulness -/

/-- Full consistency, oracle faithfulness, and in-game completeness predicate for an outcome
`(Y_pub, wctr, skSeed, Y_sec, st, vr)` of `sufCmaGameUniformPubFull` (and
`sufCmaGameRealMsgCtrWithRejFull`). -/
def UniformGameFaithfulAndComplete (p : Params) (seed : Bytes) (Y_pub : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (skSeed : Bytes) (Y_sec : Adrs → Vector UInt8 32)
    (st : CtrGameState) (vr : VerifyOutcome) : Prop :=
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

private theorem layerHonestP_eq_honestP' [HashModel] (p : Params) (seed' skSeed : Bytes) (j g : Nat) :
    layerHonestP p seed' skSeed j g = honestP p seed' skSeed j g := by
  cases j <;> rfl

/-- **In-game completeness and oracle faithfulness for `sufCmaGameRealMsgCtrWithRejFull`**:
for any `ValidPubTable p Y_pub wctr` and `ValidRejWots p Y_pub wctr rejWots`, with probability `1`
there is one total `HashModel` `H := mkHashModel p seed skSeed Y_pub Y_sec wctr st.signed vr.tblFinal`
agreeing with all honest key-domain inputs, all counter-search digests (`st.signed`), all lazy oracle
answers (`vr.tblFinal`), `vr.ok = @Fv.verify H ...`, and both `@Fv.sign H ...` and
`@Fv.verify H ... = true` on every signature returned by the signing oracle. -/
theorem sufCmaGameRealMsgCtrWithRej_faithful_complete {p : Params} (hv : p.Valid) {seed : Bytes}
    (hseed : seed.length = 16) {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable p Y_pub wctr) {rejWots : List (Bytes × Vector UInt8 32)}
    (hrej : ValidRejWots p Y_pub wctr rejWots) (maxCtr Q q : Nat) (A : Bytes → Adv Q q) :
    prob (sufCmaGameRealMsgCtrWithRejFull p seed Y_pub wctr rejWots maxCtr Q q A)
      (fun r => UniformGameFaithfulAndComplete p seed Y_pub wctr r.1 r.2.1 r.2.2.1 r.2.2.2) = 1 := by
  unfold sufCmaGameRealMsgCtrWithRejFull
  rw [prob_bind, ← expect_const unifSecret 1]
  refine expect_congr unifSecret fun skSeed => ?_
  rw [prob_bind, ← expect_const (sampleMap (secDomainAdrs p)) 1]
  refine expect_congr (sampleMap (secDomainAdrs p)) fun Y_sec => ?_
  have hinit : CtrStateInv p seed skSeed Y_pub Y_sec wctr [] rejWots [] := by
    refine ⟨hrej.1, List.nodup_nil, ?_, by simp, by simp⟩
    intro kv hkv
    exact lookupHonest_eq_none_iff.mpr fun a ha =>
      validRejWots_not_honest hv hseed hpub hrej hkv a ha
  have hst := runAdvRealMsgCtr_inv (seed := seed) (skSeed := skSeed) Y_pub Y_sec wctr maxCtr
    (A (seed ++ pkRootY p Y_pub)) [] [] rejWots [] [] hinit
  refine prob_bind_eq_one_of hst fun st hstInv => ?_
  obtain ⟨hndS, hndT, hShon, hTdet, hent⟩ := hstInv
  rw [prob_bind_pure]
  have hfin := finishVerify_real_faithful hv hseed st.signed st.ctx st.msg st.sig st.tbl hndT hTdet
  refine prob_eq_one_imp hfin fun vr hvr => ?_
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
      rw [hidx_eq, hbound, layerHonestP_eq_honestP', honestP_mkHashModel hv hseed hj (hg_lt j hj)]
      exact (hpub j hj _ (hg_lt j hj)).1
    · intro j hj
      dsimp only
      rw [hidx_eq, hbound, layerHonestP_eq_honestP', honestP_mkHashModel hv hseed hj (hg_lt j hj)]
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

/-- **In-game completeness and oracle faithfulness for `sufCmaGameUniformPub`**:
with probability `1` in `sufCmaGameUniformPubFull`, whenever key generation succeeds (`some`),
there is one total `HashModel` agreeing with the entire key, all counter searches, and all lazy
oracle answers under which every returned signature matches `Fv.sign` and is accepted by `Fv.verify`.
This specification allows arbitrary message lengths. Rust slices require `msg.length ≤ Usize.max`. -/
theorem sufCmaGameUniformPub_faithful_complete {p : Params} (hv : p.Valid) {seed : Bytes}
    (hseed : seed.length = 16) {maxWotsCtr : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32)
    (maxMsgCtr Q q : Nat) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubFull p seed maxWotsCtr maxMsgCtr Q q A)
      (fun
        | none => True
        | some (Y_pub, wctr, skSeed, Y_sec, st, vr) =>
          UniformGameFaithfulAndComplete p seed Y_pub wctr skSeed Y_sec st vr) = 1 := by
  unfold sufCmaGameUniformPubFull
  refine prob_bind_eq_one_of (prob_samplePubWithWotsCtr_valid hv hmaxW) fun opt hopt => ?_
  cases opt with
  | none => simp [prob_pure]
  | some triple =>
    rcases triple with ⟨Y_pub, wctr, rejWots⟩
    obtain ⟨hpub, hrej⟩ := hopt
    rw [prob_bind_pure]
    exact sufCmaGameRealMsgCtrWithRej_faithful_complete hv hseed hpub hrej maxMsgCtr Q q A

/-! ## Active verification and replay resistance in `sufCmaGameUniformPub` -/

private theorem be4_inj' {c1 c2 : Nat} (h1 : c1 < 2 ^ 32) (h2 : c2 < 2 ^ 32)
    (heq : be c1 4 = be c2 4) : c1 = c2 := by
  have hpow : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
  have ht := congrArg toNat heq
  rw [toNat_be, toNat_be, hpow, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at ht
  exact ht

private theorem prob_searchMsgCtr_some_eq {p : Params} {seed skSeed root r ctx msg : Bytes}
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hroot : root.length = 16) (hr : r.length = 16) (hctx : ctx.length ≤ 255) :
    ∀ (rem c : Nat) (signed : List (Bytes × Vector UInt8 32)),
      c + rem ≤ 2 ^ 32 →
      (∀ c', c ≤ c' → c' < c + rem →
        totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) []
          (msgInput (boundSeedY Y_pub) root r ctx msg (be c' 4)) = none) →
      prob (searchMsgCtr p (boundSeedY Y_pub) root r ctx msg
          (detReal p seed skSeed Y_pub Y_sec wctr) [] c rem signed)
        (fun res => res.1.isSome = true) =
        prob (sampleCtrTrace p rem) (fun tr => tr.acc.isSome = true)
  | 0, _, _, _, _ => by simp [searchMsgCtr, sampleCtrTrace, prob_pure]
  | rem + 1, c, signed, hbound, hfresh => by
    have hlu0 := hfresh c (Nat.le_refl c) (by omega)
    rw [searchMsgCtr, sampleCtrTrace]
    dsimp only
    rw [hlu0, prob_bind, prob_bind]
    refine expect_congr unifDigestVec fun v => ?_
    cases hz : zeroOK p v.toList with
    | true => simp [prob_pure]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, prob_bind_pure]
      have hfresh' : ∀ c', c + 1 ≤ c' → c' < (c + 1) + rem →
          totalLookup (detReal p seed skSeed Y_pub Y_sec wctr
            ((msgInput (boundSeedY Y_pub) root r ctx msg (be c 4), v) :: signed)) []
            (msgInput (boundSeedY Y_pub) root r ctx msg (be c' 4)) = none := by
        intro c' hc1 hc2
        have hprev := hfresh c' (by omega) (by omega)
        have hne : msgInput (boundSeedY Y_pub) root r ctx msg (be c 4) ≠
            msgInput (boundSeedY Y_pub) root r ctx msg (be c' 4) := by
          intro heq
          have hinj := msgInput_inj (boundSeedY_length Y_pub) (boundSeedY_length Y_pub)
            hroot hroot hr hr hctx hctx (be_length c 4) (be_length c' 4) heq
          have := be4_inj' (by omega) (by omega) hinj.2.2.2.2.2
          omega
        unfold totalLookup detReal at hprev ⊢
        cases hlh : lookupHonest p seed skSeed Y_pub Y_sec wctr
            (msgInput (boundSeedY Y_pub) root r ctx msg (be c' 4)) with
        | some _ => rw [hlh] at hprev; cases hprev
        | none =>
          rw [hlh] at hprev
          rw [lookupAssoc_cons_ne hne v signed]
          exact hprev
      exact prob_searchMsgCtr_some_eq hroot hr hctx rem (c + 1) _ (by omega) hfresh'

/-- Exact acceptance probability of `replayAdv ctx msg` (`ctx.length ≤ 255`) in
`sufCmaGameUniformPubFull`: equals `Pr[samplePubWithWotsCtr succeeds] · Pr[sampleCtrTrace succeeds]`. -/
theorem replayAdv_uniformPub_verifies_eq {p : Params} (hv : p.Valid) {seed : Bytes}
    (hseed : seed.length = 16) {maxWotsCtr maxMsgCtr : Nat}
    (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    {ctx msg : Bytes} (hctx : ctx.length ≤ 255) :
    prob (sufCmaGameUniformPubFull p seed maxWotsCtr maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
      (fun
        | none => False
        | some (_, _, _, _, st, vr) =>
          vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) =
      prob (samplePubWithWotsCtr p maxWotsCtr) (·.isSome = true) *
        prob (sampleCtrTrace p maxMsgCtr) (fun tr => tr.acc.isSome = true) := by
  have hfc := sufCmaGameUniformPub_faithful_complete hv hseed hmaxW maxMsgCtr 0 1 (fun _ => replayAdv ctx msg)
  rw [prob_and_of_prob_one hfc]
  unfold sufCmaGameUniformPubFull
  rw [prob_bind]
  -- Evaluate the inner conditional probability for every valid `(Y_pub, wctr, rejWots)`
  have hpubVal := prob_samplePubWithWotsCtr_valid hv hmaxW
  have hinner : ∀ (Y_pub : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
      (rejWots : List (Bytes × Vector UInt8 32)),
      ValidPubTable p Y_pub wctr → ValidRejWots p Y_pub wctr rejWots →
      prob (sufCmaGameRealMsgCtrWithRejFull p seed Y_pub wctr rejWots maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
        (fun r =>
          UniformGameFaithfulAndComplete p seed Y_pub wctr r.1 r.2.1 r.2.2.1 r.2.2.2 ∧
          r.2.2.2.ok = true ∧ isFreshForgery r.2.2.1.entries r.2.2.1.ctx r.2.2.1.msg r.2.2.1.sig = false) =
        prob (sampleCtrTrace p maxMsgCtr) (fun tr => tr.acc.isSome = true) := by
    intro Y_pub wctr rejWots hpub hrej
    have hfcIn := sufCmaGameRealMsgCtrWithRej_faithful_complete hv hseed hpub hrej maxMsgCtr 0 1 (fun _ => replayAdv ctx msg)
    rw [← prob_and_of_prob_one hfcIn]
    -- Show the event `vr.ok = true ∧ isFreshForgery = false` coincides with `searchMsgCtr` returning `some`
    have heq_sub : prob (sufCmaGameRealMsgCtrWithRejFull p seed Y_pub wctr rejWots maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
          (fun r => r.2.2.2.ok = true ∧ isFreshForgery r.2.2.1.entries r.2.2.1.ctx r.2.2.1.msg r.2.2.1.sig = false) =
        prob (sufCmaGameRealMsgCtrWithRejFull p seed Y_pub wctr rejWots maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
          (fun r => r.2.2.1.entries ≠ []) := by
      rw [prob_and_of_prob_one hfcIn]
      symm
      rw [prob_and_of_prob_one hfcIn]
      -- Also note that for `replayAdv`, `entries` is either `[]` (with `sig = []`) or `[e]` (with `ctx = e.ctx, msg = e.msg, sig = e.parts.bytes`)
      have hshape : prob (sufCmaGameRealMsgCtrWithRejFull p seed Y_pub wctr rejWots maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
          (fun r =>
            (r.2.2.1.entries = [] ∧ r.2.2.1.sig = []) ∨
            (∃ e ∈ r.2.2.1.entries,
              r.2.2.1.ctx = e.record.ctx ∧ r.2.2.1.msg = e.record.msg ∧ r.2.2.1.sig = e.parts.bytes)) = 1 := by
        unfold sufCmaGameRealMsgCtrWithRejFull
        rw [prob_bind, ← expect_const unifSecret 1]
        refine expect_congr unifSecret fun skSeed => ?_
        rw [prob_bind, ← expect_const (sampleMap (secDomainAdrs p)) 1]
        refine expect_congr (sampleMap (secDomainAdrs p)) fun Y_sec => ?_
        unfold replayAdv runAdvRealMsgCtr
        simp only [hctx, ↓reduceIte, lookupCache, List.find?_nil, prob_bind, expect_bind]
        rw [← expect_const unifSecret 1]
        refine expect_congr unifSecret fun r => ?_
        rw [← expect_const _ 1]
        refine expect_congr _ fun res => ?_
        cases res.1 with
        | none =>
          simp only [runAdvRealMsgCtr, expect_pure]
          rw [← expect_const _ 1]
          refine expect_congr _ fun vr => ?_
          simp only [prob_pure]
          exact ite_eq_left (by simp)
        | some cv =>
          simp only [runAdvRealMsgCtr, expect_pure]
          rw [← expect_const _ 1]
          refine expect_congr _ fun vr => ?_
          simp only [prob_pure]
          exact ite_eq_left (Or.inr ⟨_, List.mem_cons_self .., rfl, rfl, rfl⟩)
      rw [prob_and_of_prob_one hshape]
      symm
      rw [prob_and_of_prob_one hshape]
      refine nnq_le_antisymm (prob_mono _ fun r ⟨hsh, hcomp, hok, hnf⟩ => ?_)
        (prob_mono _ fun r ⟨hsh, hcomp, hne⟩ => ?_)
      · refine ⟨hsh, hcomp, ?_⟩
        intro hempty
        rw [hempty] at hnf
        simp [isFreshForgery] at hnf
      · refine ⟨hsh, hcomp, ?_⟩
        rcases hsh with ⟨hempty, _⟩ | ⟨e, he, hceq, hmeq, hseq⟩
        · exact absurd hempty hne
        · obtain ⟨_, _, _, _, _, hok, hent⟩ := hcomp
          obtain ⟨_, hver⟩ := hent e he
          refine ⟨by rw [hok, hceq, hmeq, hseq, hver], ?_⟩
          unfold isFreshForgery
          rw [List.all_eq_false]
          exact ⟨e, he, by simp [hceq, hmeq, hseq]⟩
    rw [heq_sub]
    unfold sufCmaGameRealMsgCtrWithRejFull
    simp only [prob_bind]
    rw [← expect_const unifSecret (prob (sampleCtrTrace p maxMsgCtr) (fun tr => tr.acc.isSome = true))]
    refine expect_congr unifSecret fun skSeed => ?_
    rw [← expect_const (sampleMap (secDomainAdrs p)) (prob (sampleCtrTrace p maxMsgCtr) (fun tr => tr.acc.isSome = true))]
    refine expect_congr (sampleMap (secDomainAdrs p)) fun Y_sec => ?_
    unfold replayAdv runAdvRealMsgCtr
    simp only [hctx, ↓reduceIte, lookupCache, List.find?_nil, expect_bind]
    unfold unifSecret
    rw [expect_bind, ← expect_const (.unif (2 ^ 128) (Nat.two_pow_pos 128))
      (prob (sampleCtrTrace p maxMsgCtr) (fun tr => tr.acc.isSome = true))]
    refine expect_congr _ fun N => ?_
    rw [expect_pure]
    let r := be N.val 16
    have hr_len : r.length = 16 := be_length N.val 16
    have hfresh0 : ∀ c', 0 ≤ c' → c' < 0 + maxMsgCtr →
        totalLookup (detReal p seed skSeed Y_pub Y_sec wctr rejWots) []
          (msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg (be c' 4)) = none := by
      intro c' _ _
      have hhon : lookupHonest p seed skSeed Y_pub Y_sec wctr
          (msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg (be c' 4)) = none :=
        lookupHonest_eq_none_iff.mpr fun a ha => msgInput_ne_honestInputY hseed ha
      have hrej0 : lookupAssoc rejWots
          (msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg (be c' 4)) = none :=
        lookupAssoc_eq_none_iff.mpr fun kv hkv => validRejWots_ne_msgInput hrej hkv _ _ _ _ _
      unfold totalLookup detReal
      rw [hhon, hrej0]
      rfl
    have hstep : expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
          (detReal p seed skSeed Y_pub Y_sec wctr) [] 0 maxMsgCtr rejWots)
        (fun a => expect (match a.1 with
            | some (ctr, v) =>
              runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxMsgCtr
                (@Adv.output 0 0 ctx msg (signY p Y_pub Y_sec wctr r ctr v.toList).bytes)
                [⟨⟨ctx, msg, r, ctr⟩, signY p Y_pub Y_sec wctr r ctr v.toList, v⟩]
                [(ctx, msg, some (signY p Y_pub Y_sec wctr r ctr v.toList))] a.2 [] []
            | none =>
              runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxMsgCtr
                (@Adv.output 0 0 [] [] []) [] [(ctx, msg, none)] a.2 [] [])
          (fun st => expect (finishVerify p seed (pkRootY p Y_pub)
              (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl)
            (fun vr => prob (.pure (skSeed, Y_sec, st, vr)) (fun r => r.2.2.1.entries ≠ [])))) =
        prob (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
          (detReal p seed skSeed Y_pub Y_sec wctr) [] 0 maxMsgCtr rejWots)
          (fun res => res.1.isSome = true) := by
      unfold prob
      refine expect_congr _ fun res => ?_
      cases h1 : res.1 with
      | none =>
        simp only [h1, runAdvRealMsgCtr, expect_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        have h0 : ∀ vr : VerifyOutcome,
            @ite NNQ (([] : List SignedEntry) ≠ []) (Classical.propDecidable _) 1 0 = 0 :=
          fun _ => ite_eq_right (fun h => h rfl)
        exact (expect_congr _ h0).trans (expect_zero _)
      | some cv =>
        simp only [h1, runAdvRealMsgCtr, expect_pure, Option.isSome_some, ↓reduceIte]
        exact (expect_congr _ fun _ => ite_eq_left (by simp)).trans (expect_const _ 1)
    exact hstep.trans (prob_searchMsgCtr_some_eq (pkRootY_length p Y_pub) hr_len hctx maxMsgCtr 0 rejWots (by omega) hfresh0)
  -- Combine outer `samplePubWithWotsCtr` with constant inner probability on valid outcomes
  have houter : expect (samplePubWithWotsCtr p maxWotsCtr) (fun opt =>
      prob (match opt with
        | none => .pure none
        | some (Y_pub, wctr, rejWots) =>
          .bind (sufCmaGameRealMsgCtrWithRejFull p seed Y_pub wctr rejWots maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
            fun r => .pure (some (Y_pub, wctr, r.1, r.2.1, r.2.2.1, r.2.2.2)))
        (fun opt' =>
          (match opt' with
            | none => True
            | some (Y_pub, wctr, skSeed, Y_sec, st, vr) =>
              UniformGameFaithfulAndComplete p seed Y_pub wctr skSeed Y_sec st vr) ∧
          (match opt' with
            | none => False
            | some (_, _, _, _, st, vr) =>
              vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false))) =
      expect (samplePubWithWotsCtr p maxWotsCtr) (fun opt =>
        @ite NNQ (opt.isSome = true) (Classical.propDecidable _) 1 0 *
          prob (sampleCtrTrace p maxMsgCtr) (fun tr => tr.acc.isSome = true)) := by
    let Ppub : Option ((Adrs → Vector UInt8 32) × (Nat → Nat → Bytes → Bytes) × List (Bytes × Vector UInt8 32)) → Prop :=
      fun opt => match opt with
        | none => True
        | some (Y_pub, wctr, rejWots) =>
          ValidPubTable p Y_pub wctr ∧ ValidRejWots p Y_pub wctr rejWots
    have hnot0 : prob (samplePubWithWotsCtr p maxWotsCtr) (fun a => ¬ Ppub a) = 0 :=
      prob_not_eq_zero hpubVal
    have hle : ∀ (f g : Option ((Adrs → Vector UInt8 32) × (Nat → Nat → Bytes → Bytes) × List (Bytes × Vector UInt8 32)) → NNQ),
        (∀ a, f a ≤ 1) →
        (∀ a, Ppub a → f a = g a) →
        expect (samplePubWithWotsCtr p maxWotsCtr) f ≤ expect (samplePubWithWotsCtr p maxWotsCtr) g := by
      intro f g hf hfg
      have h1 := expect_le (samplePubWithWotsCtr p maxWotsCtr) fun a =>
        show f a ≤ g a + @ite NNQ (¬ Ppub a) (Classical.propDecidable _) 1 0 by
          by_cases hp : Ppub a
          · rw [hfg a hp, ite_eq_right (fun hn => hn hp), add_zero]; exact le_refl _
          · rw [ite_eq_left hp]
            have := add_le_add (zero_le (g a)) (hf a)
            rwa [zero_add] at this
      rw [expect_add] at h1
      change expect _ f ≤ expect _ g + prob (samplePubWithWotsCtr p maxWotsCtr) (fun a => ¬ Ppub a) at h1
      rwa [hnot0, add_zero] at h1
    have hagree : ∀ opt, Ppub opt →
        prob (match opt with
          | none => .pure none
          | some (Y_pub, wctr, rejWots) =>
            .bind (sufCmaGameRealMsgCtrWithRejFull p seed Y_pub wctr rejWots maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
              fun r => .pure (some (Y_pub, wctr, r.1, r.2.1, r.2.2.1, r.2.2.2)))
          (fun opt' =>
            (match opt' with
              | none => True
              | some (Y_pub, wctr, skSeed, Y_sec, st, vr) =>
                UniformGameFaithfulAndComplete p seed Y_pub wctr skSeed Y_sec st vr) ∧
            (match opt' with
              | none => False
              | some (_, _, _, _, st, vr) =>
                vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false)) =
          @ite NNQ (opt.isSome = true) (Classical.propDecidable _) 1 0 *
            prob (sampleCtrTrace p maxMsgCtr) (fun tr => tr.acc.isSome = true) := by
      intro opt hopt
      cases opt with
      | none =>
        simp only [prob_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, zero_mul]
        exact ite_eq_right (fun h => h.2)
      | some triple =>
        rcases triple with ⟨Y_pub, wctr, rejWots⟩
        simp only [prob_bind_pure, Option.isSome_some, ↓reduceIte, one_mul]
        exact hinner Y_pub wctr rejWots hopt.1 hopt.2
    refine nnq_le_antisymm (hle _ _ (fun _ => prob_le_one _ _) hagree)
      (hle _ _ (fun opt => by
        by_cases h : opt.isSome = true
        · rw [ite_eq_left h, one_mul]; exact prob_le_one _ _
        · rw [ite_eq_right h, zero_mul]; exact zero_le _)
        (fun opt hopt => (hagree opt hopt).symm))
  rw [houter, expect_mul_right]
  rfl

/-- Replaying a queried signature wins `sufCmaGameUniformPub` with probability `0` (for every `ctx, msg`). -/
theorem replayAdv_uniformPub_loses {p : Params} (hv : p.Valid) {seed : Bytes}
    (hseed : seed.length = 16) {maxWotsCtr : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32)
    (maxMsgCtr : Nat) (ctx msg : Bytes) :
    prob (sufCmaGameUniformPub p seed maxWotsCtr maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
      (· = true) = 0 := by
  rw [sufCmaGameUniformPub_eq_full]
  have hfc := sufCmaGameUniformPub_faithful_complete hv hseed hmaxW maxMsgCtr 0 1 (fun _ => replayAdv ctx msg)
  have hshape : prob (sufCmaGameUniformPubFull p seed maxWotsCtr maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
      (fun
        | none => True
        | some (_, _, _, _, st, _) =>
          (st.entries = [] ∧ st.sig = []) ∨
          (∃ e ∈ st.entries, st.ctx = e.record.ctx ∧ st.msg = e.record.msg ∧ st.sig = e.parts.bytes)) = 1 := by
    unfold sufCmaGameUniformPubFull
    rw [prob_bind, ← expect_const (samplePubWithWotsCtr p maxWotsCtr) 1]
    refine expect_congr _ fun opt => ?_
    cases opt with
    | none => simp [prob_pure]
    | some triple =>
      rcases triple with ⟨Y_pub, wctr, rejWots⟩
      rw [prob_bind_pure]
      unfold sufCmaGameRealMsgCtrWithRejFull
      rw [prob_bind, ← expect_const unifSecret 1]
      refine expect_congr unifSecret fun skSeed => ?_
      rw [prob_bind, ← expect_const (sampleMap (secDomainAdrs p)) 1]
      refine expect_congr (sampleMap (secDomainAdrs p)) fun Y_sec => ?_
      unfold replayAdv runAdvRealMsgCtr
      by_cases hctx : ctx.length ≤ 255
      · simp only [hctx, ↓reduceIte, lookupCache, List.find?_nil, prob_bind, expect_bind]
        rw [← expect_const unifSecret 1]
        refine expect_congr unifSecret fun r => ?_
        rw [← expect_const _ 1]
        refine expect_congr _ fun res => ?_
        cases res.1 with
        | none =>
          simp only [runAdvRealMsgCtr, expect_pure]
          rw [← expect_const _ 1]
          refine expect_congr _ fun vr => ?_
          simp only [prob_pure]
          exact ite_eq_left (by simp)
        | some cv =>
          simp only [runAdvRealMsgCtr, expect_pure]
          rw [← expect_const _ 1]
          refine expect_congr _ fun vr => ?_
          simp only [prob_pure]
          exact ite_eq_left (Or.inr ⟨_, List.mem_cons_self .., rfl, rfl, rfl⟩)
      · simp only [hctx, ↓reduceIte, runAdvRealMsgCtr, prob_bind, expect_pure]
        rw [← expect_const _ 1]
        refine expect_congr _ fun vr => ?_
        simp only [prob_pure]
        exact ite_eq_left (by simp)
  have hnot : prob (sufCmaGameUniformPubFull p seed maxWotsCtr maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
      (fun r => ¬ (match r with
        | none => False
        | some (_, _, _, _, st, vr) =>
          vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = true)) = 1 := by
    refine prob_eq_one_imp (prob_and_eq_one hfc hshape) fun r ⟨hcomp, hsh⟩ => ?_
    cases r with
    | none => exact fun h => h
    | some tup =>
      rcases tup with ⟨Y_pub, wctr, skSeed, Y_sec, st, vr⟩
      rintro ⟨hok, hfresh⟩
      rcases hsh with ⟨_, hsig⟩ | ⟨e, he, hceq, hmeq, hseq⟩
      · obtain ⟨_, _, _, _, _, hokEq, _⟩ := hcomp
        rw [hokEq, hsig] at hok
        have hne : (0 : Nat) ≠ p.sigLen := by simp [Params.sigLen]; omega
        unfold verify verifyT at hok
        rw [ite_eq_right (fun hc => hne hc.2.2.2)] at hok
        cases hok
      · unfold isFreshForgery at hfresh
        have hfalse := List.all_eq_true.mp hfresh e he
        simp [hceq, hmeq, hseq] at hfalse
  have hle : prob (sufCmaGameUniformPubFull p seed maxWotsCtr maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
        (fun r => match r with
          | none => False
          | some (_, _, _, _, st, vr) =>
            vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = true) ≤
      prob (sufCmaGameUniformPubFull p seed maxWotsCtr maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
        (fun r => ¬ ¬ (match r with
          | none => False
          | some (_, _, _, _, st, vr) =>
            vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = true)) :=
    prob_mono _ fun _ h hn => hn h
  rw [prob_not_eq_zero hnot] at hle
  exact nnq_le_antisymm hle (zero_le _)

/-! ## Strict positivity of replay acceptance (non-vacuity of `sufCmaGameUniformPub`) -/

private theorem nnq_pos_of_pos_le {a b : NNQ} (hpos : (0 : NNQ) < a) (hle : a ≤ b) : (0 : NNQ) < b := by
  refine ⟨le_trans hpos.1 hle, fun heq => ?_⟩
  rw [← heq] at hle
  exact hpos.2 (nnq_le_antisymm hpos.1 hle)

private theorem ofFrac_pos {num den : Nat} (hnum : 0 < num) (hden : 0 < den) :
    (0 : NNQ) < ofFrac num den hden := by
  change ofFrac 0 1 (by decide) < ofFrac num den hden
  rw [NNQ.lt_iff]
  omega

private theorem mul_pos_nnq {a b : NNQ} (ha : (0 : NNQ) < a) (hb : (0 : NNQ) < b) : (0 : NNQ) < a * b := by
  refine Quotient.inductionOn₂ a b (fun x y ha hb => ?_) ha hb
  have hx : 0 < x.num := by
    have hlt : ofFrac 0 1 (by decide) < ofFrac x.num x.den x.den_pos := ha
    rw [NNQ.lt_iff] at hlt; omega
  have hy : 0 < y.num := by
    have hlt : ofFrac 0 1 (by decide) < ofFrac y.num y.den y.den_pos := hb
    rw [NNQ.lt_iff] at hlt; omega
  exact ofFrac_pos (Nat.mul_pos hx hy) (Nat.mul_pos x.den_pos y.den_pos)

private theorem prob_unif_singleton (n : Nat) (hn : 0 < n) (k : Nat) (hk : k < n) :
    prob (.unif n hn) (fun i => i.val = k) = ofFrac 1 n hn := by
  have hiff : ∀ i : Fin n, i.val = k ↔ (i.val == k) = true := fun i => by simp
  rw [prob_congr _ hiff, prob_unif_eq hn (fun i => i == k)]
  have hsum : ∀ m, k < m → natSum m (fun i => if (i == k) then 1 else 0) = 1 := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro hm
      rw [natSum]
      by_cases heq : m = k
      · subst heq
        have hz : ∀ j ≤ m, natSum j (fun i => if (i == m) then 1 else 0) = 0 := by
          intro j
          induction j with
          | zero => intro _; rfl
          | succ j ihj =>
            intro hj
            rw [natSum, ihj (by omega)]
            have hne : (j == m) = false := beq_false_of_ne (by omega)
            simp [hne]
        rw [hz m (Nat.le_refl m)]
        simp
      · have hne : (m == k) = false := beq_false_of_ne heq
        rw [ih (by omega), hne]; rfl
  rw [hsum n hk]

private theorem toNat_inj_len : ∀ {xs ys : Bytes}, xs.length = ys.length → toNat xs = toNat ys → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => absurd hl (by simp)
  | _ :: _, [], hl, _ => absurd hl (by simp)
  | a :: xs, b :: ys, hl, hteq => by
    have hl' : xs.length = ys.length := by simpa using hl
    simp only [toNat, hl'] at hteq
    have hxs : toNat xs < 256 ^ ys.length := hl' ▸ toNat_lt xs
    have hys := toNat_lt ys
    have hpos : 0 < 256 ^ ys.length := Nat.pow_pos (by decide)
    have hxy : a.toNat = b.toNat := by
      have ha : (a.toNat * 256 ^ ys.length + toNat xs) / 256 ^ ys.length = a.toNat := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hxs, Nat.zero_add]
      have hb : (b.toNat * 256 ^ ys.length + toNat ys) / 256 ^ ys.length = b.toNat := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hys, Nat.zero_add]
      rw [← ha, hteq, hb]
    have hbyte : a = b := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hxy)
    rw [hxy] at hteq
    rw [hbyte, toNat_inj_len hl' (by omega)]

private theorem vec32_eq_of_toList_eq {a b : Vector UInt8 32} (h : a.toList = b.toList) : a = b := by
  cases a with | mk xa ha =>
  cases b with | mk xb hb =>
  have heq : xa = xb := Array.toList_inj.mp h
  subst heq
  rfl

private theorem prob_unifDigestVec_pos_of_witness {P : Vector UInt8 32 → Prop}
    (v0 : Vector UInt8 32) (hv0 : P v0) :
    (0 : NNQ) < prob unifDigestVec P := by
  let N0 := toNat v0.toList
  have hpow : (256 : Nat) ^ 32 = 2 ^ 256 := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
  have hlt : N0 < 2 ^ 256 := by
    have h1 := toNat_lt v0.toList
    have h2 : v0.toList.length = 32 := by simp
    rw [h2, hpow] at h1; exact h1
  have hbe : beVec32 N0 = v0 := by
    apply vec32_eq_of_toList_eq
    rw [beVec32_toList]
    have hlen : v0.toList.length = 32 := by simp
    apply toNat_inj_len (by rw [be_length, hlen])
    rw [toNat_be]
    exact Nat.mod_eq_of_lt (hpow ▸ hlt)
  have hle : prob unifDigestVec (fun v => v = v0) ≤ prob unifDigestVec P :=
    prob_mono _ fun v h => h ▸ hv0
  have heq : prob unifDigestVec (fun v => v = v0) = ofFrac 1 (2 ^ 256) (Nat.two_pow_pos 256) := by
    unfold unifDigestVec
    rw [prob_bind_pure]
    have hiff : ∀ i : Fin (2 ^ 256), beVec32 i.val = v0 ↔ i.val = N0 := fun i => by
      constructor
      · intro heq
        have h1 := congrArg (fun x : Vector UInt8 32 => toNat x.toList) heq
        rw [beVec32_toList, toNat_be] at h1
        have hilt : i.val < 256 ^ 32 := Nat.lt_of_lt_of_eq i.isLt hpow.symm
        rw [Nat.mod_eq_of_lt hilt] at h1
        exact h1
      · intro hi; rw [hi, hbe]
    rw [prob_congr _ hiff]
    exact prob_unif_singleton (2 ^ 256) (Nat.two_pow_pos 256) N0 hlt
  exact nnq_pos_of_pos_le (ofFrac_pos (Nat.zero_lt_one) (Nat.two_pow_pos 256)) (heq ▸ hle)

/-- Exact `n`-th power in `NNQ`. -/
def nnqPow (x : NNQ) : Nat → NNQ
  | 0 => 1
  | n + 1 => x * nnqPow x n

private theorem nnqPow_pos {x : NNQ} (hx : (0 : NNQ) < x) : ∀ n, (0 : NNQ) < nnqPow x n
  | 0 => ofFrac_pos Nat.zero_lt_one Nat.zero_lt_one
  | n + 1 => mul_pos_nnq hx (nnqPow_pos hx n)

private theorem prob_searchWotsCtr_some_indep (p : Params) :
    ∀ (rem c1 c2 : Nat) (s1 s2 P1 P2 : Bytes) (j1 g1 j2 g2 : Nat)
      (r1 r2 : List (Bytes × Vector UInt8 32)),
      prob (searchWotsCtr p s1 j1 g1 P1 c1 rem r1) (·.isSome = true) =
      prob (searchWotsCtr p s2 j2 g2 P2 c2 rem r2) (·.isSome = true)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [searchWotsCtr, prob_pure]
  | rem + 1, c1, c2, s1, s2, P1, P2, j1, g1, j2, g2, r1, r2 => by
    rw [searchWotsCtr, searchWotsCtr, prob_bind, prob_bind]
    refine expect_congr unifDigestVec fun v => ?_
    cases (digits p v.toList).isSome with
    | true => simp [prob_pure]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact prob_searchWotsCtr_some_indep p rem (c1 + 1) (c2 + 1) s1 s2 P1 P2 j1 g1 j2 g2 _ _

/-- Exact factorization of `sampleWotsKeys` success probability: each of the `ks.length` independent
WOTS+C counter searches succeeds with the same probability `prob (searchWotsCtr p [] 0 0 [] 0 maxWotsCtr []) (·.isSome = true)`. -/
theorem prob_sampleWotsKeys_some_eq (p : Params) (maxWotsCtr : Nat) (Y_base : Adrs → Vector UInt8 32) :
    ∀ (ks : List (Nat × Nat))
      (Y_cur : Adrs → Vector UInt8 32) (wctr_cur : Nat → Nat → Bytes → Bytes)
      (rej : List (Bytes × Vector UInt8 32)),
      prob (sampleWotsKeys p maxWotsCtr Y_base ks Y_cur wctr_cur rej) (·.isSome = true) =
        nnqPow (prob (searchWotsCtr p [] 0 0 [] 0 maxWotsCtr []) (·.isSome = true)) ks.length
  | [], _, _, _ => by simp [sampleWotsKeys, prob_pure, nnqPow]
  | (j, g) :: ks, Y_cur, wctr_cur, rej => by
    rw [sampleWotsKeys, prob_bind, List.length_cons, nnqPow]
    dsimp only
    calc expect (searchWotsCtr p (boundSeedY Y_base) j g (honestPY p Y_base j g) 0 maxWotsCtr rej) _
        = expect (searchWotsCtr p (boundSeedY Y_base) j g (honestPY p Y_base j g) 0 maxWotsCtr rej)
            (fun opt => @ite NNQ (opt.isSome = true) (Classical.propDecidable _) 1 0 *
              nnqPow (prob (searchWotsCtr p [] 0 0 [] 0 maxWotsCtr []) (·.isSome = true)) ks.length) := by
          refine expect_congr _ fun opt => ?_
          cases opt with
          | none => simp [prob_pure, zero_mul]
          | some triple =>
            simp only [Option.isSome_some, ↓reduceIte, one_mul]
            exact prob_sampleWotsKeys_some_eq p maxWotsCtr Y_base ks _ _ _
      _ = prob (searchWotsCtr p (boundSeedY Y_base) j g (honestPY p Y_base j g) 0 maxWotsCtr rej) (·.isSome = true) *
            nnqPow (prob (searchWotsCtr p [] 0 0 [] 0 maxWotsCtr []) (·.isSome = true)) ks.length :=
          expect_mul_right ..
      _ = prob (searchWotsCtr p [] 0 0 [] 0 maxWotsCtr []) (·.isSome = true) *
            nnqPow (prob (searchWotsCtr p [] 0 0 [] 0 maxWotsCtr []) (·.isSome = true)) ks.length := by
          rw [prob_searchWotsCtr_some_indep p maxWotsCtr 0 0 (boundSeedY Y_base) [] (honestPY p Y_base j g) [] j g 0 0 rej []]

/-- Exact success probability of `samplePubWithWotsCtr p maxWotsCtr`:
equals `(Pr[one WOTS+C search succeeds]) ^ (wotsKeyPairs p).length`. -/
theorem prob_samplePubWithWotsCtr_some_eq (p : Params) (maxWotsCtr : Nat) :
    prob (samplePubWithWotsCtr p maxWotsCtr) (·.isSome = true) =
      nnqPow (prob (searchWotsCtr p [] 0 0 [] 0 maxWotsCtr []) (·.isSome = true)) (wotsKeyPairs p).length := by
  unfold samplePubWithWotsCtr
  rw [prob_bind]
  refine (expect_congr _ fun Y_base =>
    prob_sampleWotsKeys_some_eq p maxWotsCtr Y_base (wotsKeyPairs p) Y_base (fun _ _ _ => be 0 4) []).trans ?_
  exact expect_const _ _

private theorem prob_searchWotsCtr_some_pos {p : Params} {v0 : Vector UInt8 32}
    (hv0 : (digits p v0.toList).isSome = true) (seed' : Bytes) (j g : Nat) (P : Bytes)
    {c rem : Nat} (hrem : 1 ≤ rem) (rej : List (Bytes × Vector UInt8 32)) :
    (0 : NNQ) < prob (searchWotsCtr p seed' j g P c rem rej) (·.isSome = true) := by
  cases rem with
  | zero => omega
  | succ rem' =>
    rw [searchWotsCtr, prob_bind]
    have hle : prob unifDigestVec (fun v => (digits p v.toList).isSome = true) ≤
        expect unifDigestVec (fun v =>
          prob (if (digits p v.toList).isSome then .pure (some (be c 4, v, rej))
            else searchWotsCtr p seed' j g P (c + 1) rem' ((wotsDigestInput seed' j g P (be c 4), v) :: rej))
            (·.isSome = true)) := by
      unfold prob
      refine expect_le unifDigestVec fun v => ?_
      cases hdig : (digits p v.toList).isSome with
      | true =>
        simp only [hdig, ↓reduceIte, expect_pure, Option.isSome_some]
        exact le_refl 1
      | false =>
        simp only [hdig, Bool.false_eq_true, ↓reduceIte]
        exact zero_le _
    exact nnq_pos_of_pos_le (prob_unifDigestVec_pos_of_witness v0 hv0) hle

private theorem prob_sampleCtrTrace_some_pos {p : Params} (hv : p.Valid) {m : Nat} (hm : 1 ≤ m) :
    (0 : NNQ) < prob (sampleCtrTrace p m) (fun tr => tr.acc.isSome = true) := by
  cases m with
  | zero => omega
  | succ m' =>
    rw [sampleCtrTrace, prob_bind]
    have hle : prob unifDigestVec (fun v => zeroOK p v.toList = true) ≤
        expect unifDigestVec (fun v =>
          prob (if zeroOK p v.toList then .pure (CtrTrace.mk [] (some v))
            else .bind (sampleCtrTrace p m') fun tr => .pure (CtrTrace.mk (v :: tr.rej) tr.acc))
            (fun tr => tr.acc.isSome = true)) := by
      unfold prob
      refine expect_le unifDigestVec fun v => ?_
      cases hz : zeroOK p v.toList with
      | true =>
        simp only [hz, ↓reduceIte, expect_pure, Option.isSome_some]
        exact le_refl 1
      | false =>
        simp only [hz, Bool.false_eq_true, ↓reduceIte]
        exact zero_le _
    have hzero0 : zeroOK p (beVec32 0).toList = true := by
      have h1 : (beVec32 0).toList = be 0 32 := beVec32_toList 0
      have hrep : be 0 32 = List.replicate 32 (0 : UInt8) := by decide
      rw [h1, hrep, zeroOK_iff hv (by simp)]
      intro i _
      unfold bit
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> simp
    exact nnq_pos_of_pos_le (prob_unifDigestVec_pos_of_witness (beVec32 0) hzero0) hle

private theorem replayAdv_uniformPub_verifies_pos {p : Params} (hv : p.Valid)
    {v0 : Vector UInt8 32} (hv0 : (digits p v0.toList).isSome = true)
    {seed : Bytes} (hseed : seed.length = 16)
    {maxWotsCtr maxMsgCtr : Nat} (hmaxW1 : 1 ≤ maxWotsCtr) (hmaxW : maxWotsCtr ≤ 2 ^ 32)
    (hmaxM1 : 1 ≤ maxMsgCtr) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    {ctx msg : Bytes} (hctx : ctx.length ≤ 255) :
    (0 : NNQ) < prob (sufCmaGameUniformPubFull p seed maxWotsCtr maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
      (fun
        | none => False
        | some (_, _, _, _, st, vr) =>
          vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) := by
  rw [replayAdv_uniformPub_verifies_eq hv hseed hmaxW hmaxM hctx, prob_samplePubWithWotsCtr_some_eq]
  exact mul_pos_nnq (nnqPow_pos (prob_searchWotsCtr_some_pos hv0 [] 0 0 [] hmaxW1 []) _)
    (prob_sampleCtrTrace_some_pos hv hmaxM1)

/-- For `B34_37C`, `replayAdv ctx msg` makes one signing query with `ctx.length ≤ 255` and no hash
queries. It receives a signature accepted by `Fv.verify` in
`sufCmaGameUniformPubFull` with strictly positive probability whenever `1 ≤ maxWotsCtr, maxMsgCtr ≤ 2^32`. -/
theorem B34_37C_replayAdv_uniformPub_verifies_pos {seed : Bytes} (hseed : seed.length = 16)
    {maxWotsCtr maxMsgCtr : Nat} (hmaxW1 : 1 ≤ maxWotsCtr) (hmaxW : maxWotsCtr ≤ 2 ^ 32)
    (hmaxM1 : 1 ≤ maxMsgCtr) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    {ctx msg : Bytes} (hctx : ctx.length ≤ 255) :
    (0 : NNQ) < prob (sufCmaGameUniformPubFull B34_37C seed maxWotsCtr maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
      (fun
        | none => False
        | some (_, _, _, _, st, vr) =>
          vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) :=
  replayAdv_uniformPub_verifies_pos ((Params.valid_iff B34_37C).mp (by decide))
    (v0 := validWotsDigest32) (by decide) hseed hmaxW1 hmaxW hmaxM1 hmaxM hctx

/-- For `B32_37`, `replayAdv ctx msg` makes one signing query with `ctx.length ≤ 255` and no hash
queries. It receives a signature accepted by `Fv.verify` in
`sufCmaGameUniformPubFull` with strictly positive probability whenever `1 ≤ maxWotsCtr, maxMsgCtr ≤ 2^32`. -/
theorem B32_37_replayAdv_uniformPub_verifies_pos {seed : Bytes} (hseed : seed.length = 16)
    {maxWotsCtr maxMsgCtr : Nat} (hmaxW1 : 1 ≤ maxWotsCtr) (hmaxW : maxWotsCtr ≤ 2 ^ 32)
    (hmaxM1 : 1 ≤ maxMsgCtr) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    {ctx msg : Bytes} (hctx : ctx.length ≤ 255) :
    (0 : NNQ) < prob (sufCmaGameUniformPubFull B32_37 seed maxWotsCtr maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
      (fun
        | none => False
        | some (_, _, _, _, st, vr) =>
          vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) :=
  replayAdv_uniformPub_verifies_pos ((Params.valid_iff B32_37).mp (by decide))
    (v0 := validWotsDigest32) (by decide) hseed hmaxW1 hmaxW hmaxM1 hmaxM hctx

end Security
end Fv
