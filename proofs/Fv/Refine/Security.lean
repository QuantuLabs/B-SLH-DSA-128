import Fv.Refine.Verify
import Fv.Security.UniformOracle
import Fv.Security.Correctness

/-! # End-to-end SUF-CMA security for the extracted Rust verifier

Connects the functional refinement of the extracted Rust verifier (`Fv.Refine.verify_refines_B34_37C`,
`Fv.Refine.verify_refines_B32_37`) directly to the uniform-oracle SUF-CMA security theorem
(`Fv.Security.B34_37C_suf_cma_uniform_pub_tight`, `Fv.Security.B32_37_suf_cma_uniform_pub_tight`) in
one kernel-checked theorem per production parameter set:

- `runRustVerify`: runs `(do let rp ← rustSet; slh_dsa_fv.verify rp pk ctx msg sig)` under `[HashModel]`
  when `pk` has 32 bytes and `ctx`, `msg`, `sig` fit in Rust slices (`≤ Usize.max`).
- `sufCmaGameUniformPubRust`: the same game as `Fv.Security.sufCmaGameUniformPub`, except that the
  final win check runs the extracted Rust verifier `slh_dsa_fv.verify` with `rustSet` on the game's
  realized oracle `mkHashModel p seed skSeed Y_pub Y_sec wctr st.signed vr.tblFinal`.
- `sufCmaGameUniformPubRust_eq`: for either production set with its matching Rust constant and a
  16-byte seed, winning probabilities agree when the final message fits in a Rust slice for every
  public-key byte string and every answer branch, including unreachable ones. Signing queries may
  still use arbitrary messages.
- With both search limits at most `2^32`, the winning probability is at most
  `(13·Q + 3441) / 2^130` for `B34_37C` at `q ≤ 2^34` (about 17.2 billion) and
  `(13·Q + 3409) / 2^130` for `B32_37` at `q ≤ 2^32` (about 4.3 billion). -/

open Aeneas Aeneas.Std Result WP
open Fv.Security Fv.Security.NNQ Fv.Security.Dist

set_option linter.concreteInstances false

namespace Fv.Refine

/-! ### 1. Running the extracted Rust verifier on byte strings -/

/-- Run the extracted Rust verifier `rustSet >>= slh_dsa_fv.verify` on byte strings `(pk, ctx, msg, sig)`
under `[HashModel]`. If any byte string cannot be represented as the Rust input type (`pk.length ≠ 32` or
a slice length exceeds `Usize.max`), returns `.ok false`. In particular, transferring acceptance of
a signing reply from the specification requires the signed message to fit in a Rust slice. -/
def runRustVerify [HashModel] (rustSet : Result slh_dsa_fv.Params)
    (pk ctx msg sig : Bytes) : Result Bool :=
  if h : pk.length = 32 ∧ ctx.length ≤ Usize.max ∧ msg.length ≤ Usize.max ∧ sig.length ≤ Usize.max then
    let pkA : Array U8 32#usize := Array.from (slh_dsa_fv.ofBytes pk) (by simp [h.1])
    let ctxS : Slice U8 := Slice.from (slh_dsa_fv.ofBytes ctx) (by simp [h.2.1])
    let msgS : Slice U8 := Slice.from (slh_dsa_fv.ofBytes msg) (by simp [h.2.2.1])
    let sigS : Slice U8 := Slice.from (slh_dsa_fv.ofBytes sig) (by simp [h.2.2.2])
    do
      let rp ← rustSet
      slh_dsa_fv.verify rp pkA ctxS msgS sigS
  else
    .ok false

private theorem usize_max_ge_u32_max : 2 ^ 32 - 1 ≤ Usize.max := by
  scalar_tac

private theorem spec_eq_ok {α : Type _} {m : Result α} {a : α} (h : m ⦃ x => x = a ⦄) :
    m = Result.ok a := by
  cases m with
  | ret x => rw [spec_ok] at h; rw [h]
  | vis e k => simp [spec_vis] at h
  | div => simp [spec_div] at h

/-- Generic evaluation of `runRustVerify` for any canonical Rust parameter constant encoding `p`. -/
theorem runRustVerify_spec [HashModel] {p : Params} {rustSet : Result slh_dsa_fv.Params}
    (hset : rustSet ⦃ rp => canonical rp = true ∧ toSpec rp = p ⦄)
    (pk ctx msg sig : Bytes) :
    runRustVerify rustSet pk ctx msg sig =
      .ok (decide (pk.length = 32 ∧ ctx.length ≤ Usize.max ∧
          msg.length ≤ Usize.max ∧ sig.length ≤ Usize.max) &&
        Fv.verify p pk ctx msg sig) := by
  unfold runRustVerify
  split
  · rename_i h
    have hspec : (do
        let rp ← rustSet
        slh_dsa_fv.verify rp
          (Array.from (slh_dsa_fv.ofBytes pk) (by simp [h.1]))
          (Slice.from (slh_dsa_fv.ofBytes ctx) (by simp [h.2.1]))
          (Slice.from (slh_dsa_fv.ofBytes msg) (by simp [h.2.2.1]))
          (Slice.from (slh_dsa_fv.ofBytes sig) (by simp [h.2.2.2]))) ⦃ b => b = Fv.verify p pk ctx msg sig ⦄ := by
      apply spec_bind hset
      intro rp ⟨hc, hs⟩
      apply spec_mono (verify_refines_valid rp _ _ _ _ hc)
      intro b hb
      rw [hb, hs]
      simp [Array.from_val, Slice.from_val, slh_dsa_fv.toBytes_ofBytes]
    rw [spec_eq_ok hspec, decide_eq_true h, Bool.true_and]
  · rename_i h
    rw [decide_eq_false h, Bool.false_and]

/-- Exact equality between `runRustVerify` and `Fv.verify` whenever `msg.length ≤ Usize.max` and
`p.sigLen ≤ Usize.max` (since `Fv.verify` already enforces `pk.length = 32`, `ctx.length ≤ 255`,
and `sig.length = p.sigLen`). -/
theorem runRustVerify_eq_of_msg_le [HashModel] {p : Params} {rustSet : Result slh_dsa_fv.Params}
    (hset : rustSet ⦃ rp => canonical rp = true ∧ toSpec rp = p ⦄)
    (hsigMax : p.sigLen ≤ Usize.max)
    {pk ctx msg sig : Bytes} (hmsg : msg.length ≤ Usize.max) :
    runRustVerify rustSet pk ctx msg sig = .ok (Fv.verify p pk ctx msg sig) := by
  rw [runRustVerify_spec hset pk ctx msg sig]
  cases hv : Fv.verify p pk ctx msg sig with
  | false => simp
  | true =>
    have hcond : p.valid = true ∧ pk.length = 32 ∧ ctx.length ≤ 255 ∧ sig.length = p.sigLen := by
      by_contra hnot
      unfold Fv.verify Fv.verifyT at hv
      rw [ite_eq_right hnot] at hv
      cases hv
    have hU : 2 ^ 32 - 1 ≤ Usize.max := usize_max_ge_u32_max
    have hfit : pk.length = 32 ∧ ctx.length ≤ Usize.max ∧ msg.length ≤ Usize.max ∧ sig.length ≤ Usize.max :=
      ⟨hcond.2.1, by omega, hmsg, by omega⟩
    simp [hfit]

/-- `runRustVerify` with `slh_dsa_fv.sets.B34_37C` never panics and agrees with `Fv.verify Fv.Sets.B34_37C`
on every Rust-representable input (`msg.length ≤ Usize.max`). -/
theorem runRustVerify_B34_37C [HashModel] {pk ctx msg sig : Bytes} (hmsg : msg.length ≤ Usize.max) :
    runRustVerify slh_dsa_fv.sets.B34_37C pk ctx msg sig =
      .ok (Fv.verify Fv.Sets.B34_37C pk ctx msg sig) := by
  have hU : 2 ^ 32 - 1 ≤ Usize.max := usize_max_ge_u32_max
  have hsl : Fv.Sets.B34_37C.sigLen = 3692 := by decide
  exact runRustVerify_eq_of_msg_le sets_B34_37C_spec (by omega) hmsg

/-- `runRustVerify` with `slh_dsa_fv.sets.B32_37` never panics and agrees with `Fv.verify Fv.Sets.B32_37`
on every Rust-representable input (`msg.length ≤ Usize.max`). -/
theorem runRustVerify_B32_37 [HashModel] {pk ctx msg sig : Bytes} (hmsg : msg.length ≤ Usize.max) :
    runRustVerify slh_dsa_fv.sets.B32_37 pk ctx msg sig =
      .ok (Fv.verify Fv.Sets.B32_37 pk ctx msg sig) := by
  have hU : 2 ^ 32 - 1 ≤ Usize.max := usize_max_ge_u32_max
  have hsl : Fv.Sets.B32_37.sigLen = 3692 := by decide
  exact runRustVerify_eq_of_msg_le sets_B32_37_spec (by omega) hmsg

/-! ### 2. Uniform-oracle SUF-CMA game whose win check runs the extracted Rust verifier -/

/-- Inner real message-digest counter-search game whose win check runs the extracted Rust verifier
`rustSet >>= slh_dsa_fv.verify` on the game's realized oracle
`mkHashModel p seed skSeed Y_pub Y_sec wctr st.signed vr.tblFinal`. -/
def sufCmaGameRealMsgCtrWithRejRust (p : Params) (rustSet : Result slh_dsa_fv.Params)
    (seed : Bytes) (Y_pub : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (rejWots : List (Bytes × Vector UInt8 32))
    (maxCtr Q q : Nat) (A : Bytes → Adv Q q) : Dist Bool :=
  let pk := seed ++ pkRootY p Y_pub
  .bind unifSecret fun skSeed =>
  .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
  .bind (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (A pk) [] [] rejWots [] []) fun st =>
  .bind (finishVerify p seed (pkRootY p Y_pub)
      (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
  let H : HashModel := mkHashModel p seed skSeed Y_pub Y_sec wctr st.signed vr.tblFinal
  let ok : Bool := (@runRustVerify H rustSet pk st.ctx st.msg st.sig).reducesTo true
  .pure (ok && isFreshForgery st.entries st.ctx st.msg st.sig)

/-- The same game as `Fv.Security.sufCmaGameUniformPub`, except the win check runs the extracted
Rust verifier `slh_dsa_fv.verify` with `rustSet` on the game's realized oracle. -/
def sufCmaGameUniformPubRust (p : Params) (rustSet : Result slh_dsa_fv.Params)
    (seed : Bytes) (maxWotsCtr maxMsgCtr Q q : Nat) (A : Bytes → Adv Q q) : Dist Bool :=
  .bind (samplePubWithWotsCtr p maxWotsCtr) fun
    | none => .pure false
    | some (Y_pub, wctr, rejWots) =>
      sufCmaGameRealMsgCtrWithRejRust p rustSet seed Y_pub wctr rejWots maxMsgCtr Q q A

/-! ### 3. Soundness of `finishVerify` for `mkHashModel` -/

private theorem detReal_bindInput_eq {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16) {Y_pub Y_sec : Adrs → Vector UInt8 32}
    {wctr : Nat → Nat → Bytes → Bytes} (signed : List (Bytes × Vector UInt8 32)) :
    detReal p seed skSeed Y_pub Y_sec wctr signed (bindInput p seed) = some (Y_pub .params) := by
  have hdom : IsKeyDomain p .params := ⟨trivial, fun h => by cases h⟩
  have hlh : lookupHonest p seed skSeed Y_pub Y_sec wctr (bindInput p seed) = some (Y_pub .params) :=
    lookupHonest_honestInputY hv hseed hdom
  simp [detReal, hlh]

private theorem finishVerify_ok_eq_verify {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16) {Y_pub Y_sec : Adrs → Vector UInt8 32}
    {wctr : Nat → Nat → Bytes → Bytes} (signed : List (Bytes × Vector UInt8 32))
    (ctx msg sig : Bytes) (tbl : List (Bytes × Vector UInt8 32)) :
    let det := detReal p seed skSeed Y_pub Y_sec wctr signed
    prob (finishVerify p seed (pkRootY p Y_pub) det ctx msg sig tbl)
      (fun vr =>
        vr.ok = @Fv.verify (mkHashModel p seed skSeed Y_pub Y_sec wctr signed vr.tblFinal)
          p (seed ++ pkRootY p Y_pub) ctx msg sig) = 1 := by
  dsimp only
  let det := detReal p seed skSeed Y_pub Y_sec wctr signed
  let pk := seed ++ pkRootY p Y_pub
  have hbound : ∀ t, @boundSeed (tmpHashModel det t) p seed = boundSeedY Y_pub := fun t => by
    rw [tmpHashModel_detReal_eq_mkHashModel]
    exact boundSeed_mkHashModel hv hseed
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
    have hvf : @Fv.verify (mkHashModel p seed skSeed Y_pub Y_sec wctr signed tbl) p pk ctx msg sig = false := by
      unfold Fv.verify Fv.verifyT
      rw [ite_eq_right hnot]; rfl
    exact ite_eq_left hvf.symm
  | true =>
    simp only [↓reduceIte]
    have hhc := hashCalls_ge_two hv
    have hbind : totalLookup det tbl (bindInput p seed) = some (Y_pub .params) := by
      simp [totalLookup, det, detReal_bindInput_eq hv hseed signed]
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
            rw [verifyT_log_head1 hseed hg, hbound tbl] at hget
            simp only [Option.some.injEq] at hget; subst hget; rw [hl0]; rfl)
      exact prob_eq_one_imp hsound fun r ⟨_, _, hvT⟩ => by
        rw [← tmpHashModel_detReal_eq_mkHashModel]
        unfold Fv.verify; rw [hvT]
    | none =>
      have hdet0 : det u0 = none := by
        unfold totalLookup at hl0
        cases hd : det u0 with
        | none => rfl | some _ => rw [hd] at hl0; cases hl0
      rw [prob_bind, ← expect_const unifDigestVec 1]
      refine expect_congr unifDigestVec fun v0 => ?_
      rw [prob_bind_pure]
      have hbind1 : totalLookup det ((u0, v0) :: tbl) (bindInput p seed) = some (Y_pub .params) := by
        simp [totalLookup, det, detReal_bindInput_eq hv hseed signed]
      have hl1 : totalLookup det ((u0, v0) :: tbl) u0 = some v0 := by
        simp [totalLookup, hdet0, lookupAssoc_cons_eq]
      have hsound := evalVerify_sound p pk ctx msg sig det (p.hashCalls - 2) 2 ((u0, v0) :: tbl) (by omega)
        (fun i hi u hget => by
          match i with
          | 0 =>
            rw [verifyT_log_head0 hseed hg] at hget
            simp only [Option.some.injEq] at hget; subst hget; rw [hbind1]; rfl
          | 1 =>
            rw [verifyT_log_head1 hseed hg, hbound ((u0, v0) :: tbl)] at hget
            simp only [Option.some.injEq] at hget; subst hget; rw [hl1]; rfl)
      exact prob_eq_one_imp hsound fun r ⟨_, _, hvT⟩ => by
        rw [← tmpHashModel_detReal_eq_mkHashModel]
        unfold Fv.verify; rw [hvT]

/-! ### 4. Equivalence and security bounds for `sufCmaGameUniformPubRust` -/

/-- Every final output message fits in a Rust slice, including on unreachable answer branches.
This imposes no length restriction on messages sent in signing queries. -/
def AdvMsgFitsUsize : ∀ {Q q : Nat}, Adv Q q → Prop
  | _, _, .output _ msg _ => msg.length ≤ Usize.max
  | _, _, .hashQuery _ k => ∀ v, AdvMsgFitsUsize (k v)
  | _, _, .signQuery _ _ k => ∀ r, AdvMsgFitsUsize (k r)

private theorem runAdvRealMsgCtr_msgFitsUsize {p : Params} {seed skSeed : Bytes}
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes} {maxCtr : Nat} :
    ∀ {Q q : Nat} (a : Adv Q q) (entries : List SignedEntry)
      (cache : List (Bytes × Bytes × Option SigParts))
      (signed tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes),
      AdvMsgFitsUsize a →
      prob (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr a entries cache signed tbl advQs)
        (fun st => st.msg.length ≤ Usize.max) = 1
  | _, _, .output _ msg _, _, _, _, _, _, hfit => by
    simp only [runAdvRealMsgCtr, prob_pure]
    exact ite_eq_left hfit
  | _, _, .hashQuery u k, entries, cache, signed, tbl, advQs, hfit => by
    unfold runAdvRealMsgCtr
    cases totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl u with
    | some v => exact runAdvRealMsgCtr_msgFitsUsize (k v) entries cache signed tbl (u :: advQs) (hfit v)
    | none =>
      rw [prob_bind, ← expect_const unifDigestVec 1]
      exact expect_congr unifDigestVec fun v =>
        runAdvRealMsgCtr_msgFitsUsize (k v) entries cache signed ((u, v) :: tbl) (u :: advQs) (hfit v)
  | _, _, .signQuery ctx msg k, entries, cache, signed, tbl, advQs, hfit => by
    unfold runAdvRealMsgCtr
    split
    · cases lookupCache cache ctx msg with
      | some res => exact runAdvRealMsgCtr_msgFitsUsize (k res) entries cache signed tbl advQs (hfit res)
      | none =>
        rw [prob_bind, ← expect_const unifSecret 1]
        refine expect_congr unifSecret fun r => ?_
        rw [prob_bind, ← expect_const _ 1]
        refine expect_congr _ fun res => ?_
        cases res.1 with
        | none => exact runAdvRealMsgCtr_msgFitsUsize (k none) entries _ res.2 tbl advQs (hfit none)
        | some cv => exact runAdvRealMsgCtr_msgFitsUsize (k (some _)) _ _ res.2 tbl advQs (hfit (some _))
    · exact runAdvRealMsgCtr_msgFitsUsize (k none) entries cache signed tbl advQs (hfit none)

private theorem reducesTo_ok_true (b : Bool) : (Result.ok b).reducesTo true = b := by
  simp [Result.reducesTo, Result.match.ok]

/-- Unconditionally (for every adversary `A`), winning `sufCmaGameUniformPubRust` has probability at most
winning `sufCmaGameUniformPub`. -/
theorem sufCmaGameUniformPubRust_le {p : Params} (hv : p.Valid) {rustSet : Result slh_dsa_fv.Params}
    (hset : rustSet ⦃ rp => canonical rp = true ∧ toSpec rp = p ⦄)
    {seed : Bytes} (hseed : seed.length = 16)
    (maxWotsCtr maxMsgCtr Q q : Nat) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubRust p rustSet seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      prob (sufCmaGameUniformPub p seed maxWotsCtr maxMsgCtr Q q A) (· = true) := by
  unfold sufCmaGameUniformPubRust sufCmaGameUniformPub
  rw [prob_bind, prob_bind]
  refine expect_le (samplePubWithWotsCtr p maxWotsCtr) fun opt => ?_
  cases opt with
  | none => exact le_refl _
  | some triple =>
    rcases triple with ⟨Y_pub, wctr, rejWots⟩
    unfold sufCmaGameRealMsgCtrWithRejRust sufCmaGameRealMsgCtrWithRej
    simp only [prob_bind]
    refine expect_le unifSecret fun skSeed =>
      expect_le (sampleMap (secDomainAdrs p)) fun Y_sec =>
      expect_le _ fun st => ?_
    have hfin := finishVerify_ok_eq_verify hv (skSeed := skSeed) hseed
      (Y_pub := Y_pub) (Y_sec := Y_sec) (wctr := wctr)
      st.signed st.ctx st.msg st.sig st.tbl
    simp only [prob_pure]
    change prob (finishVerify p seed (pkRootY p Y_pub)
        (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) _ ≤
      prob (finishVerify p seed (pkRootY p Y_pub)
        (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) _
    rw [prob_and_of_prob_one hfin]
    refine prob_mono _ fun vr ⟨hvr, hrust⟩ => ?_
    rw [@runRustVerify_spec (mkHashModel p seed skSeed Y_pub Y_sec wctr st.signed vr.tblFinal) _ _ hset,
      reducesTo_ok_true] at hrust
    simp only [Bool.and_eq_true] at hrust
    rw [← hvr] at hrust
    simp [hrust.1.2, hrust.2]

private theorem expect_eq_of_prob_one_le_one {α : Type} {d : Dist α} {P : α → Prop}
    (hP : prob d P = 1) (f g : α → NNQ) (hf : ∀ a, f a ≤ 1) (hg : ∀ a, g a ≤ 1)
    (hfg : ∀ a, P a → f a = g a) :
    expect d f = expect d g := by
  have hn0 : prob d (fun a => ¬ P a) = 0 := prob_not_eq_zero hP
  have hle : ∀ (u v : α → NNQ), (∀ a, u a ≤ 1) → (∀ a, P a → u a = v a) → expect d u ≤ expect d v := by
    intro u v hu huv
    have h1 : expect d u ≤ expect d (fun a => v a + @ite NNQ (¬ P a) (Classical.propDecidable _) 1 0) :=
      expect_le d fun a => by
        by_cases hp : P a
        · rw [huv a hp, ite_eq_right (fun hn : ¬ P a => hn hp), add_zero]; exact le_refl _
        · rw [ite_eq_left hp]
          have := add_le_add (zero_le (v a)) (hu a)
          rwa [zero_add] at this
    rw [expect_add] at h1
    change expect d u ≤ expect d v + prob d (fun a => ¬ P a) at h1
    rwa [hn0, add_zero] at h1
  exact nnq_le_antisymm (hle f g hf hfg) (hle g f hg fun a hp => (hfg a hp).symm)

/-- Assume `p.Valid`, `p.sigLen ≤ Usize.max`, a 16-byte seed and a Rust set constant that returns
a canonical `rp` with `toSpec rp = p`. The two games have equal winning probabilities if the output
message fits in a Rust slice for every public-key byte string and every branch of the answer tree,
including unreachable ones. -/
theorem sufCmaGameUniformPubRust_eq {p : Params} (hv : p.Valid) {rustSet : Result slh_dsa_fv.Params}
    (hset : rustSet ⦃ rp => canonical rp = true ∧ toSpec rp = p ⦄)
    (hsigMax : p.sigLen ≤ Usize.max)
    {seed : Bytes} (hseed : seed.length = 16)
    (maxWotsCtr maxMsgCtr Q q : Nat) (A : Bytes → Adv Q q)
    (hfit : ∀ pk, AdvMsgFitsUsize (A pk)) :
    prob (sufCmaGameUniformPubRust p rustSet seed maxWotsCtr maxMsgCtr Q q A) (· = true) =
      prob (sufCmaGameUniformPub p seed maxWotsCtr maxMsgCtr Q q A) (· = true) := by
  unfold sufCmaGameUniformPubRust sufCmaGameUniformPub
  rw [prob_bind, prob_bind]
  refine expect_congr (samplePubWithWotsCtr p maxWotsCtr) fun opt => ?_
  cases opt with
  | none => rfl
  | some triple =>
    rcases triple with ⟨Y_pub, wctr, rejWots⟩
    unfold sufCmaGameRealMsgCtrWithRejRust sufCmaGameRealMsgCtrWithRej
    simp only [prob_bind]
    refine expect_congr unifSecret fun skSeed =>
      expect_congr (sampleMap (secDomainAdrs p)) fun Y_sec => ?_
    have hstFit : prob (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxMsgCtr
        (A (seed ++ pkRootY p Y_pub)) [] [] rejWots [] []) (fun st => st.msg.length ≤ Usize.max) = 1 :=
      runAdvRealMsgCtr_msgFitsUsize (A _) [] [] rejWots [] [] (hfit _)
    refine expect_eq_of_prob_one_le_one hstFit _ _ (fun _ => prob_le_one _ _) (fun _ => prob_le_one _ _) fun st hmsg => ?_
    have hfin := finishVerify_ok_eq_verify hv (skSeed := skSeed) hseed
      (Y_pub := Y_pub) (Y_sec := Y_sec) (wctr := wctr)
      st.signed st.ctx st.msg st.sig st.tbl
    simp only [prob_pure]
    change prob (finishVerify p seed (pkRootY p Y_pub)
        (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) _ =
      prob (finishVerify p seed (pkRootY p Y_pub)
        (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) _
    rw [prob_and_of_prob_one hfin]
    symm
    rw [prob_and_of_prob_one hfin]
    refine nnq_le_antisymm ?_ ?_
    · refine prob_mono _ fun vr ⟨hvr, hok⟩ => ?_
      refine ⟨hvr, ?_⟩
      rw [@runRustVerify_eq_of_msg_le (mkHashModel p seed skSeed Y_pub Y_sec wctr st.signed vr.tblFinal)
        _ _ hset hsigMax _ _ _ _ hmsg, reducesTo_ok_true, ← hvr]
      exact hok
    · refine prob_mono _ fun vr ⟨hvr, hok⟩ => ?_
      refine ⟨hvr, ?_⟩
      rw [@runRustVerify_eq_of_msg_le (mkHashModel p seed skSeed Y_pub Y_sec wctr st.signed vr.tblFinal)
        _ _ hset hsigMax _ _ _ _ hmsg, reducesTo_ok_true, ← hvr] at hok
      exact hok

/-- For `B34_37C`, the Rust and specification games have equal winning probabilities
when `AdvMsgFitsUsize` holds for every public-key byte string. -/
theorem B34_37C_rust_suf_cma_uniform_pub_eq {seed : Bytes} (hseed : seed.length = 16)
    (maxWotsCtr maxMsgCtr Q q : Nat) (A : Bytes → Adv Q q) (hfit : ∀ pk, AdvMsgFitsUsize (A pk)) :
    prob (sufCmaGameUniformPubRust Fv.Sets.B34_37C slh_dsa_fv.sets.B34_37C
        seed maxWotsCtr maxMsgCtr Q q A) (· = true) =
      prob (sufCmaGameUniformPub Fv.Sets.B34_37C seed maxWotsCtr maxMsgCtr Q q A) (· = true) := by
  have hU : 2 ^ 32 - 1 ≤ Usize.max := usize_max_ge_u32_max
  have hsl : Fv.Sets.B34_37C.sigLen = 3692 := by decide
  exact sufCmaGameUniformPubRust_eq ((Params.valid_iff _).mp (by decide))
    sets_B34_37C_spec (by omega) hseed maxWotsCtr maxMsgCtr Q q A hfit

/-- For `B32_37`, the Rust and specification games have equal winning probabilities
when `AdvMsgFitsUsize` holds for every public-key byte string. -/
theorem B32_37_rust_suf_cma_uniform_pub_eq {seed : Bytes} (hseed : seed.length = 16)
    (maxWotsCtr maxMsgCtr Q q : Nat) (A : Bytes → Adv Q q) (hfit : ∀ pk, AdvMsgFitsUsize (A pk)) :
    prob (sufCmaGameUniformPubRust Fv.Sets.B32_37 slh_dsa_fv.sets.B32_37
        seed maxWotsCtr maxMsgCtr Q q A) (· = true) =
      prob (sufCmaGameUniformPub Fv.Sets.B32_37 seed maxWotsCtr maxMsgCtr Q q A) (· = true) := by
  have hU : 2 ^ 32 - 1 ≤ Usize.max := usize_max_ge_u32_max
  have hsl : Fv.Sets.B32_37.sigLen = 3692 := by decide
  exact sufCmaGameUniformPubRust_eq ((Params.valid_iff _).mp (by decide))
    sets_B32_37_spec (by omega) hseed maxWotsCtr maxMsgCtr Q q A hfit

/-- **End-to-end SUF-CMA bound for the extracted Rust verifier (`B34_37C`)**:
in `sufCmaGameUniformPubRust` (where the win check runs the extracted `slh_dsa_fv.verify` with
`slh_dsa_fv.sets.B34_37C` on the game's realized random oracle), any adversary making at most `Q` hash
queries and `q ≤ 2^34` signing queries wins with probability at most `(13·Q + 3441) / 2^130`. -/
theorem B34_37C_rust_suf_cma_uniform_pub_tight {seed : Bytes} (hseed : seed.length = 16)
    {maxWotsCtr maxMsgCtr Q q : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (hq : q ≤ 2 ^ 34) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubRust Fv.Sets.B34_37C slh_dsa_fv.sets.B34_37C
        seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (13 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) :=
  le_trans
    (sufCmaGameUniformPubRust_le ((Params.valid_iff _).mp (by decide))
      sets_B34_37C_spec hseed maxWotsCtr maxMsgCtr Q q A)
    (B34_37C_suf_cma_uniform_pub_tight hseed hmaxW hmaxM hq A)

/-- **End-to-end SUF-CMA bound for the extracted Rust verifier (`B32_37`)**:
in `sufCmaGameUniformPubRust` (where the win check runs the extracted `slh_dsa_fv.verify` with
`slh_dsa_fv.sets.B32_37` on the game's realized random oracle), any adversary making at most `Q` hash
queries and `q ≤ 2^32` signing queries wins with probability at most `(13·Q + 3409) / 2^130`. -/
theorem B32_37_rust_suf_cma_uniform_pub_tight {seed : Bytes} (hseed : seed.length = 16)
    {maxWotsCtr maxMsgCtr Q q : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (hq : q ≤ 2 ^ 32) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubRust Fv.Sets.B32_37 slh_dsa_fv.sets.B32_37
        seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (13 * Q + 3409) (2 ^ 130) (Nat.two_pow_pos 130) :=
  le_trans
    (sufCmaGameUniformPubRust_le ((Params.valid_iff _).mp (by decide))
      sets_B32_37_spec hseed maxWotsCtr maxMsgCtr Q q A)
    (B32_37_suf_cma_uniform_pub_tight hseed hmaxW hmaxM hq A)

end Fv.Refine
