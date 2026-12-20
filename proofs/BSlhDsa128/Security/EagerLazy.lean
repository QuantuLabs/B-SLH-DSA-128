import BSlhDsa128.Security.Rom

/-! # Eager-vs-lazy random oracle equivalence and unconditioned digest decomposition

Three probabilistic lemmas. The real-counter games of `BSlhDsa128.Security.UniformOracle` use the third, which
rests on the second; the first is proved for any finite query universe and is applied to no game:

1. **Eager-vs-lazy uniform random oracle equivalence** (`eager_eq_lazy_oracle`,
   `prob_eager_eq_lazy_oracle`): on any finite duplicate-free query universe `U : List Bytes`,
   pre-sampling an entire uniform function `H ← sampleOracle U` produces the exact same output
   distribution as lazy on-demand sampling (`runTreeLazy`) for every adaptive query tree
   `T : QueryTree α` whose queries lie in `U`.
2. **Exact decomposition of `unifDigestVec` by the `z` zero-bits field** (`expect_unifDigestVec_split_z`):
   for every valid parameter set `p`, drawing an unconditioned 32-byte digest `v ← unifDigestVec`
   has the exact same distribution as drawing `zb ← .unif (2 ^ p.z)` followed by
   `v ← unifDigestFixedZ p zb.val`, where `unifDigestFixedZ p 0 = unifValidDigest p` and every
   digest in the support of `unifDigestFixedZ p zb` (`0 < zb < 2 ^ p.z`) satisfies
   `zeroOK p v.toList = false`.
3. **Exact counter-search factorization** (`sampleCtrTrace_eq_rej_valid`): a real bounded counter
   search of up to `maxCtr` attempts against unconditioned `unifDigestVec` has the exact same
   joint distribution as drawing a rejected-prefix trace `(rej, ok) ← sampleRejTrace p maxCtr`
   and an independent valid digest `d ← unifValidDigest p`. -/

namespace BSlhDsa128
namespace Security

open NNQ Dist

/-! ## Eager-vs-lazy uniform random oracle equivalence -/

/-- Sample an independent uniform 32-byte digest for each byte string in `U`. -/
def sampleOracle : List Bytes → Dist (Bytes → Vector UInt8 32)
  | [] => .pure (fun _ => defaultVec32)
  | u :: us =>
    .bind unifDigestVec fun v =>
    .bind (sampleOracle us) fun H =>
    .pure (fun x => if x = u then v else H x)

/-- Splitting `sampleOracle U` along any boolean predicate `P : Bytes → Bool` preserves all
expectations (independent partition via Fubini). -/
theorem sampleOracle_split (P : Bytes → Bool) :
    ∀ (U : List Bytes) (g : (Bytes → Vector UInt8 32) → NNQ),
      expect (sampleOracle U) g =
        expect (sampleOracle (U.filter P)) fun H1 =>
        expect (sampleOracle (U.filter fun x => !P x)) fun H2 =>
          g (fun x => if P x then H1 x else H2 x)
  | [], g => by
    simp only [List.filter_nil, sampleOracle, expect_pure]
    have hfun : (fun _ : Bytes => defaultVec32) =
        fun x => if P x then defaultVec32 else defaultVec32 := funext fun x => by
      cases P x <;> rfl
    rw [← hfun]
  | u :: us, g => by
    simp only [sampleOracle, expect_bind, expect_pure, List.filter_cons]
    cases hPu : P u
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, sampleOracle, expect_bind, expect_pure]
      have h1 : expect unifDigestVec (fun v => expect (sampleOracle us) fun H =>
            g (fun x => if x = u then v else H x)) =
          expect unifDigestVec (fun v =>
            expect (sampleOracle (us.filter P)) fun H1 =>
            expect (sampleOracle (us.filter fun y => !P y)) fun H2 =>
              g (fun x => if x = u then v else if P x then H1 x else H2 x)) :=
        expect_congr unifDigestVec fun v => sampleOracle_split P us _
      rw [h1, expect_swap]
      refine expect_congr _ fun H1 => expect_congr unifDigestVec fun v => expect_congr _ fun H2 => ?_
      exact congrArg g (funext fun x => by
        by_cases hxu : x = u
        · subst hxu; simp [hPu]
        · simp [hxu])
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, sampleOracle, expect_bind, expect_pure]
      refine expect_congr unifDigestVec fun v => ?_
      rw [sampleOracle_split P us (fun H => g (fun x => if x = u then v else H x))]
      refine expect_congr _ fun H1 => expect_congr _ fun H2 => ?_
      exact congrArg g (funext fun x => by
        by_cases hxu : x = u
        · subst hxu; simp [hPu]
        · simp [hxu])

private theorem filter_beq_of_nodup_mem {α : Type} [DecidableEq α] :
    ∀ {xs : List α}, xs.Nodup → ∀ {u : α}, u ∈ xs → xs.filter (fun x => decide (x = u)) = [u]
  | [], _, _, hmem => by simp at hmem
  | x :: xs, hnd, u, hmem => by
    simp only [List.nodup_cons, List.filter_cons] at hnd ⊢
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp only [decide_true, ↓reduceIte]
      have hnil : xs.filter (fun y => decide (y = u)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp only [decide_eq_true_eq]
        exact fun heq => hnd.1 (heq ▸ hy)
      rw [hnil]
    · have hne : x ≠ u := fun heq => hnd.1 (heq ▸ hrest)
      simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
      exact filter_beq_of_nodup_mem hnd.2 hrest

/-- Pulling a single element `u ∈ U` (`U.Nodup`) to the front of `sampleOracle U`. -/
theorem sampleOracle_extract {U : List Bytes} (hnd : U.Nodup) {u : Bytes} (hu : u ∈ U)
    (g : (Bytes → Vector UInt8 32) → NNQ) :
    expect (sampleOracle U) g =
      expect unifDigestVec fun v =>
      expect (sampleOracle (U.filter (fun x => !decide (x = u)))) fun H =>
        g (fun x => if x = u then v else H x) := by
  rw [sampleOracle_split (fun x => decide (x = u)) U g]
  rw [filter_beq_of_nodup_mem hnd hu]
  simp only [sampleOracle, expect_bind, expect_pure]
  refine expect_congr unifDigestVec fun v => expect_congr _ fun H => ?_
  exact congrArg g (funext fun x => by
    by_cases hxu : x = u
    · subst hxu; simp
    · simp [hxu])

/-- Adaptive oracle query tree making finitely many queries to a 32-byte random oracle. -/
inductive QueryTree (α : Type) : Type where
  | done : α → QueryTree α
  | query (u : Bytes) (k : Vector UInt8 32 → QueryTree α) : QueryTree α

/-- Every query made along any execution path of `T` belongs to `U`. -/
def QueryTree.InUniverse {α : Type} (U : List Bytes) : QueryTree α → Prop
  | .done _ => True
  | .query u k => u ∈ U ∧ ∀ v, (k v).InUniverse U

/-- Eager execution of `T` against a pre-sampled total oracle function `H`. -/
def runTreeEager {α : Type} (H : Bytes → Vector UInt8 32) : QueryTree α → α
  | .done a => a
  | .query u k => runTreeEager H (k (H u))

/-- Lazy on-demand execution of `T` with an association-list cache `tbl`. -/
def runTreeLazy {α : Type} : QueryTree α → List (Bytes × Vector UInt8 32) → Dist α
  | .done a, _ => .pure a
  | .query u k, tbl =>
    match lookupAssoc tbl u with
    | some v => runTreeLazy (k v) tbl
    | none =>
      .bind unifDigestVec fun v =>
      runTreeLazy (k v) ((u, v) :: tbl)

private theorem runTreeEager_eq_lazy_gen {α : Type} :
    ∀ (T : QueryTree α) (rem : List Bytes) (tbl : List (Bytes × Vector UInt8 32))
      (f : α → NNQ),
      rem.Nodup →
      (tbl.map Prod.fst).Nodup →
      (∀ kv ∈ tbl, kv.1 ∉ rem) →
      T.InUniverse (rem ++ tbl.map Prod.fst) →
      expect (sampleOracle rem) (fun H => f (runTreeEager (fun x => (lookupAssoc tbl x).getD (H x)) T)) =
        expect (runTreeLazy T tbl) f
  | .done a, rem, _, f, _, _, _, _ => by
    simp only [runTreeEager, runTreeLazy, expect_pure]
    exact expect_const (sampleOracle rem) (f a)
  | .query u k, rem, tbl, f, hndR, hndT, hdisj, ⟨hu_mem, hk_in⟩ => by
    simp only [runTreeEager, runTreeLazy]
    cases hl : lookupAssoc tbl u with
    | some v =>
      simp only [Option.getD_some]
      exact runTreeEager_eq_lazy_gen (k v) rem tbl f hndR hndT hdisj (hk_in v)
    | none =>
      have hu_not_tbl : u ∉ tbl.map Prod.fst := by
        rw [List.mem_map]
        rintro ⟨kv, hkv, heq⟩
        exact lookupAssoc_eq_none_iff.mp hl kv hkv heq
      have hu_rem : u ∈ rem := by
        rw [List.mem_append] at hu_mem
        exact hu_mem.resolve_right hu_not_tbl
      simp only [Option.getD_none, expect_bind]
      rw [sampleOracle_extract hndR hu_rem]
      refine expect_congr unifDigestVec fun v => ?_
      dsimp only
      simp only [↓reduceIte]
      have hfun : ∀ H : Bytes → Vector UInt8 32,
          (fun x => (lookupAssoc tbl x).getD (if x = u then v else H x)) =
          fun x => (lookupAssoc ((u, v) :: tbl) x).getD (H x) := fun H => funext fun x => by
        by_cases hxu : x = u
        · subst hxu
          rw [hl, lookupAssoc_cons_eq]
          simp
        · rw [lookupAssoc_cons_ne (Ne.symm hxu) v tbl]
          simp [hxu]
      have hcongr : expect (sampleOracle (rem.filter fun x => !decide (x = u))) (fun H =>
            f (runTreeEager (fun x => (lookupAssoc tbl x).getD (if x = u then v else H x)) (k v))) =
          expect (sampleOracle (rem.filter fun x => !decide (x = u))) (fun H =>
            f (runTreeEager (fun x => (lookupAssoc ((u, v) :: tbl) x).getD (H x)) (k v))) :=
        expect_congr _ fun H => by rw [hfun H]
      rw [hcongr]
      have hndR' : (rem.filter fun x => !decide (x = u)).Nodup := hndR.filter _
      have hndT' : (((u, v) :: tbl).map Prod.fst).Nodup := by
        simp only [List.map_cons, List.nodup_cons]; exact ⟨hu_not_tbl, hndT⟩
      have hdisj' : ∀ kv ∈ (u, v) :: tbl, kv.1 ∉ rem.filter fun x => !decide (x = u) := by
        intro kv hkv hmem
        rw [List.mem_filter] at hmem
        rcases List.mem_cons.mp hkv with rfl | hrest
        · simp at hmem
        · exact hdisj kv hrest hmem.1
      have hin' : (k v).InUniverse ((rem.filter fun x => !decide (x = u)) ++ ((u, v) :: tbl).map Prod.fst) := by
        have hmono : ∀ (T' : QueryTree α) {U1 U2 : List Bytes}, (∀ x ∈ U1, x ∈ U2) →
            T'.InUniverse U1 → T'.InUniverse U2 := by
          intro T'
          induction T' with
          | done _ => intro _ _ _ _; trivial
          | query w k' ih =>
            intro U1 U2 hsub ⟨hw, hk'⟩
            exact ⟨hsub w hw, fun v' => ih v' hsub (hk' v')⟩
        refine hmono (k v) ?_ (hk_in v)
        intro x hx
        rw [List.mem_append, List.map_cons, List.mem_cons]
        by_cases hxu : x = u
        · exact Or.inr (Or.inl hxu)
        · rw [List.mem_append] at hx
          rcases hx with hxr | hxt
          · exact Or.inl (List.mem_filter.mpr ⟨hxr, by simp [hxu]⟩)
          · exact Or.inr (Or.inr hxt)
      exact runTreeEager_eq_lazy_gen (k v) (rem.filter fun x => !decide (x = u)) ((u, v) :: tbl) f
        hndR' hndT' hdisj' hin'

/-- **Eager-vs-lazy uniform random oracle equivalence (expectations)**: on any finite duplicate-free
query universe `U`, pre-sampling `H ← sampleOracle U` produces the exact same expectation as lazy
sampling (`runTreeLazy T []`) for every adaptive query tree `T` with queries in `U`. -/
theorem eager_eq_lazy_oracle {α : Type} {U : List Bytes} (hnd : U.Nodup) (T : QueryTree α)
    (hin : T.InUniverse U) (f : α → NNQ) :
    expect (sampleOracle U) (fun H => f (runTreeEager H T)) = expect (runTreeLazy T []) f := by
  have h := runTreeEager_eq_lazy_gen T U [] f hnd List.nodup_nil (by simp) (by simpa using hin)
  have hfun : ∀ H : Bytes → Vector UInt8 32,
      (fun x => (lookupAssoc [] x).getD (H x)) = H := fun _ => funext fun _ => rfl
  simpa [hfun] using h

/-- **Eager-vs-lazy uniform random oracle equivalence (event probabilities)**. -/
theorem prob_eager_eq_lazy_oracle {α : Type} {U : List Bytes} (hnd : U.Nodup) (T : QueryTree α)
    (hin : T.InUniverse U) (E : α → Prop) :
    prob (sampleOracle U) (fun H => E (runTreeEager H T)) = prob (runTreeLazy T []) E :=
  eager_eq_lazy_oracle hnd T hin fun a => @ite NNQ (E a) (Classical.propDecidable (E a)) 1 0

/-! ## Exact splitting of `unifDigestVec` by the `z` zero-bits field -/

private theorem sumFin_add_split (a b : Nat) (f : Nat → NNQ) :
    sumFin (a + b) f = sumFin a f + sumFin b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [sumFin, add_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, sumFin, sumFin, ih, add_assoc]

private theorem sumFin_mul_split (a b : Nat) (f : Nat → NNQ) :
    sumFin (a * b) f = sumFin a (fun i => sumFin b (fun j => f (i * b + j))) := by
  induction a with
  | zero => simp [sumFin]
  | succ a ih =>
    rw [Nat.succ_mul, sumFin_add_split, ih, sumFin]

private theorem expect_unif_mul_split {A B : Nat} (hA : 0 < A) (hB : 0 < B) (f : Nat → NNQ) :
    expect (.unif (A * B) (Nat.mul_pos hA hB)) (fun N => f N.val) =
      expect (.unif A hA) (fun q => expect (.unif B hB) (fun r => f (q.val * B + r.val))) := by
  simp only [expect]
  have hL : sumFin (A * B) (fun i => if _ : i < A * B then f i else 0) =
      sumFin (A * B) f := sumFin_congr fun i hi => by simp only [dite_eq_left hi]
  have hR : sumFin A (fun i => if _ : i < A then
        divNat (sumFin B fun j => if _ : j < B then f (i * B + j) else 0) B hB else 0) =
      divNat (sumFin A fun i => sumFin B fun j => f (i * B + j)) B hB := by
    unfold divNat
    rw [← sumFin_mul_right]
    refine sumFin_congr fun i hi => ?_
    simp only [dite_eq_left hi]
    congr 1
    exact sumFin_congr fun j hj => by simp only [dite_eq_left hj]
  rw [hL, hR, sumFin_mul_split]
  unfold divNat
  rw [mul_assoc, mul_ofFrac, Nat.mul_one]
  congr 1
  rw [eq_iff]
  grind

private theorem expect_unif_eq_of_eq {m n : Nat} (hm : 0 < m) (hn : 0 < n) (heq : m = n)
    (f : Nat → NNQ) :
    expect (.unif m hm) (fun i => f i.val) = expect (.unif n hn) (fun i => f i.val) := by
  subst heq; rfl

private theorem expect_unif_pow_eq_tuple (a : Nat) :
    ∀ (k : Nat) (f : Nat → NNQ),
      expect (.unif (2 ^ (k * a)) (Nat.two_pow_pos _)) (fun N => f N.val) =
        expect (unifTuple (2 ^ a) (Nat.two_pow_pos a) k) (fun xs => f (packFors a k xs))
  | 0, f => by
    simp only [Nat.zero_mul, Nat.pow_zero, unifTuple, expect_pure, packFors, expect, sumFin,
      zero_add, Nat.zero_lt_one, ↓reduceDIte]
    unfold divNat
    have h1 : ofFrac 1 1 (by decide) = 1 := rfl
    rw [h1, mul_one]
  | k + 1, f => by
    have hpow : 2 ^ ((k + 1) * a) = 2 ^ (k * a) * 2 ^ a := by
      rw [Nat.add_mul, Nat.one_mul, Nat.pow_add]
    have hrew := expect_unif_eq_of_eq (Nat.two_pow_pos ((k + 1) * a))
      (Nat.mul_pos (Nat.two_pow_pos (k * a)) (Nat.two_pow_pos a)) hpow f
    rw [hrew, expect_unif_mul_split (Nat.two_pow_pos _) (Nat.two_pow_pos a) f]
    rw [expect_unif_pow_eq_tuple a k (fun q => expect (.unif (2 ^ a) (Nat.two_pow_pos a)) fun r => f (q * 2 ^ a + r.val))]
    simp only [unifTuple, expect_bind, expect_pure, packFors]
    refine expect_congr _ fun xs => expect_congr _ fun x => ?_
    have hpack : ∀ m, m ≤ k → packFors a m (fun i => if i = k then x.val else xs i) = packFors a m xs := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro hm
        have hne : m ≠ k := by omega
        simp only [packFors, ihm (by omega), ite_eq_right hne]
    rw [hpack k (Nat.le_refl k)]
    simp

/-- Pack FORS indices `xs`, hypertree leaf `idx`, `z`-bit value `zb`, and tail bits `tail` into a
256-bit integer `< 2^256`. -/
def packDigestWithZ (p : Params) (idx : Nat) (xs : Nat → Nat) (zb tail : Nat) : Nat :=
  ((packFors p.a p.k xs * 2 ^ p.h + idx) * 2 ^ p.z + zb) *
    2 ^ (256 - (p.k * p.a + p.h + p.z)) + tail

theorem packDigestWithZ_zero (p : Params) (idx : Nat) (xs : Nat → Nat) (tail : Nat) :
    packDigestWithZ p idx xs 0 tail = packDigestNat p idx xs tail := by
  simp [packDigestWithZ, packDigestNat]

private theorem packFors_lt' (a : Nat) :
    ∀ (k : Nat) (xs : Nat → Nat), (∀ i < k, xs i < 2 ^ a) → packFors a k xs < 2 ^ (k * a)
  | 0, _, _ => by simp [packFors]
  | k + 1, xs, hxs => by
    have ih := packFors_lt' a k xs (fun i hi => hxs i (Nat.lt_succ_of_lt hi))
    have hk := hxs k (Nat.lt_succ_self k)
    simp only [packFors, Nat.add_mul, Nat.one_mul, Nat.pow_add]
    have hmul : (packFors a k xs + 1) * 2 ^ a ≤ 2 ^ (k * a) * 2 ^ a := Nat.mul_le_mul_right _ ih
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

private theorem packDigestWithZ_lt {p : Params} (hv : p.Valid) {idx zb tail : Nat} {xs : Nat → Nat}
    (hidx : idx < 2 ^ p.h) (hxs : ∀ i < p.k, xs i < 2 ^ p.a) (hzb : zb < 2 ^ p.z)
    (htail : tail < 2 ^ (256 - (p.k * p.a + p.h + p.z))) :
    packDigestWithZ p idx xs zb tail < 2 ^ 256 := by
  have hbits := hv.bits_le
  have h1 : packFors p.a p.k xs * 2 ^ p.h + idx < 2 ^ (p.k * p.a + p.h) := by
    have hp := packFors_lt' p.a p.k xs hxs
    rw [Nat.pow_add]
    have hmul : (packFors p.a p.k xs + 1) * 2 ^ p.h ≤ 2 ^ (p.k * p.a) * 2 ^ p.h :=
      Nat.mul_le_mul_right _ hp
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have h2 : (packFors p.a p.k xs * 2 ^ p.h + idx) * 2 ^ p.z + zb < 2 ^ (p.k * p.a + p.h + p.z) := by
    rw [Nat.pow_add]
    have hmul : (packFors p.a p.k xs * 2 ^ p.h + idx + 1) * 2 ^ p.z ≤
        2 ^ (p.k * p.a + p.h) * 2 ^ p.z := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  unfold packDigestWithZ
  have hsplit : 2 ^ 256 = 2 ^ (p.k * p.a + p.h + p.z) * 2 ^ (256 - (p.k * p.a + p.h + p.z)) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hbits]
  rw [hsplit]
  have hmul : ((packFors p.a p.k xs * 2 ^ p.h + idx) * 2 ^ p.z + zb + 1) *
      2 ^ (256 - (p.k * p.a + p.h + p.z)) ≤
      2 ^ (p.k * p.a + p.h + p.z) * 2 ^ (256 - (p.k * p.a + p.h + p.z)) :=
    Nat.mul_le_mul_right _ h2
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

private theorem pow256_32'' : (256 : Nat) ^ 32 = 2 ^ 256 := by
  rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]

/-- The `zeroOK` test on `packDigestWithZ p idx xs zb tail` evaluates to `decide (zb = 0)`. -/
theorem packDigestWithZ_zeroOK {p : Params} (hv : p.Valid) {idx zb tail : Nat} {xs : Nat → Nat}
    (hidx : idx < 2 ^ p.h) (hxs : ∀ i < p.k, xs i < 2 ^ p.a) (hzb : zb < 2 ^ p.z)
    (htail : tail < 2 ^ (256 - (p.k * p.a + p.h + p.z))) :
    zeroOK p (beVec32 (packDigestWithZ p idx xs zb tail)).toList = decide (zb = 0) := by
  have hbits := hv.bits_le
  have hlt := packDigestWithZ_lt hv hidx hxs hzb htail
  have htoN : toNat (be (packDigestWithZ p idx xs zb tail) 32) = packDigestWithZ p idx xs zb tail := by
    rw [toNat_be, pow256_32'', Nat.mod_eq_of_lt hlt]
  have hlen : (be (packDigestWithZ p idx xs zb tail) 32).length = 32 := be_length _ 32
  let rem := 256 - (p.k * p.a + p.h + p.z)
  simp only [beVec32_toList, zeroOK, bitsAt, hlen, htoN]
  have hshift : 8 * 32 - (p.k * p.a + p.h) - p.z = rem := by omega
  rw [hshift]
  unfold packDigestWithZ
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos rem),
    Nat.div_eq_of_lt htail, Nat.zero_add, Nat.mul_add_mod_of_lt hzb]
  by_cases hz : zb = 0
  · subst hz; decide
  · simp [hz]

/-- Uniform distribution over all `2^(256 − z)` 32-byte digests with fixed `z`-bit value `zb`. -/
def unifDigestFixedZ (p : Params) (zb : Nat) : Dist (Vector UInt8 32) :=
  .bind (.unif (2 ^ p.h) (Nat.two_pow_pos p.h)) fun idx =>
  .bind (unifTuple (2 ^ p.a) (Nat.two_pow_pos p.a) p.k) fun xs =>
  .bind (.unif (2 ^ (256 - (p.k * p.a + p.h + p.z))) (Nat.two_pow_pos _)) fun tail =>
  .pure (beVec32 (packDigestWithZ p idx.val xs zb tail.val))

theorem unifDigestFixedZ_zero (p : Params) : unifDigestFixedZ p 0 = unifValidDigest p := by
  unfold unifDigestFixedZ unifValidDigest
  simp only [packDigestWithZ_zero]

private theorem unifTuple_support' (T : Nat) (hT : 0 < T) :
    ∀ (k : Nat) (f g : (Nat → Nat) → NNQ),
      (∀ xs, (∀ i < k, xs i < T) → f xs = g xs) →
      expect (unifTuple T hT k) f = expect (unifTuple T hT k) g
  | 0, f, g, h => h _ (fun _ hi => absurd hi (by omega))
  | k + 1, f, g, h => by
    simp only [unifTuple, expect_bind, expect_pure]
    refine unifTuple_support' T hT k _ _ fun xs hxs => ?_
    refine expect_congr _ fun x => ?_
    refine h _ fun i hi => ?_
    by_cases hik : i = k
    · subst hik; simp [x.isLt]
    · simp only [ite_eq_right hik]; exact hxs i (by omega)

/-- Support invariant of `unifDigestFixedZ p zb`: every digest in its support has
`zeroOK p v.toList = decide (zb = 0)`. -/
theorem expect_unifDigestFixedZ_support {p : Params} (hv : p.Valid) {zb : Nat} (hzb : zb < 2 ^ p.z)
    (f g : Vector UInt8 32 → NNQ)
    (h : ∀ v, zeroOK p v.toList = decide (zb = 0) → f v = g v) :
    expect (unifDigestFixedZ p zb) f = expect (unifDigestFixedZ p zb) g := by
  unfold unifDigestFixedZ
  simp only [expect_bind, expect_pure]
  refine expect_congr _ fun idx => ?_
  refine unifTuple_support' (2 ^ p.a) (Nat.two_pow_pos p.a) p.k _ _ fun xs hxs => ?_
  refine expect_congr _ fun tail => ?_
  exact h _ (packDigestWithZ_zeroOK hv idx.isLt hxs hzb tail.isLt)

/-- **Exact splitting of `unifDigestVec` by the `z` zero-bits field**: for every valid parameter
set `p`, drawing an unconditioned 32-byte digest from `unifDigestVec` is identically distributed to
drawing `zb ← .unif (2 ^ p.z)` followed by `v ← unifDigestFixedZ p zb.val`. -/
theorem expect_unifDigestVec_split_z {p : Params} (hv : p.Valid) (f : Vector UInt8 32 → NNQ) :
    expect unifDigestVec f =
      expect (.unif (2 ^ p.z) (Nat.two_pow_pos p.z)) fun zb =>
      expect (unifDigestFixedZ p zb.val) f := by
  have hbits := hv.bits_le
  let rem := 256 - (p.k * p.a + p.h + p.z)
  have h256 : 2 ^ 256 = 2 ^ (p.k * p.a + p.h + p.z) * 2 ^ rem := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hbits]
  have hstep1 : expect unifDigestVec f =
      expect (.unif (2 ^ (p.k * p.a + p.h + p.z)) (Nat.two_pow_pos _)) fun q1 =>
      expect (.unif (2 ^ rem) (Nat.two_pow_pos rem)) fun tail =>
        f (beVec32 (q1.val * 2 ^ rem + tail.val)) := by
    unfold unifDigestVec
    simp only [expect_bind, expect_pure]
    have hrew := expect_unif_eq_of_eq (Nat.two_pow_pos 256)
      (Nat.mul_pos (Nat.two_pow_pos (p.k * p.a + p.h + p.z)) (Nat.two_pow_pos rem)) h256
      (fun N => f (beVec32 N))
    rw [hrew, expect_unif_mul_split (Nat.two_pow_pos _) (Nat.two_pow_pos rem) (fun N => f (beVec32 N))]
  have hstep2 : ∀ g : Nat → NNQ,
      expect (.unif (2 ^ (p.k * p.a + p.h + p.z)) (Nat.two_pow_pos _)) (fun q1 => g q1.val) =
        expect (.unif (2 ^ (p.k * p.a + p.h)) (Nat.two_pow_pos _)) fun q2 =>
        expect (.unif (2 ^ p.z) (Nat.two_pow_pos p.z)) fun zb =>
          g (q2.val * 2 ^ p.z + zb.val) := fun g => by
    have hpow : 2 ^ (p.k * p.a + p.h + p.z) = 2 ^ (p.k * p.a + p.h) * 2 ^ p.z := Nat.pow_add ..
    have hrew := expect_unif_eq_of_eq (Nat.two_pow_pos (p.k * p.a + p.h + p.z))
      (Nat.mul_pos (Nat.two_pow_pos (p.k * p.a + p.h)) (Nat.two_pow_pos p.z)) hpow g
    rw [hrew, expect_unif_mul_split (Nat.two_pow_pos _) (Nat.two_pow_pos p.z) g]
  have hstep3 : ∀ g : Nat → NNQ,
      expect (.unif (2 ^ (p.k * p.a + p.h)) (Nat.two_pow_pos _)) (fun q2 => g q2.val) =
        expect (unifTuple (2 ^ p.a) (Nat.two_pow_pos p.a) p.k) fun xs =>
        expect (.unif (2 ^ p.h) (Nat.two_pow_pos p.h)) fun idx =>
          g (packFors p.a p.k xs * 2 ^ p.h + idx.val) := fun g => by
    have hpow : 2 ^ (p.k * p.a + p.h) = 2 ^ (p.k * p.a) * 2 ^ p.h := Nat.pow_add ..
    have hrew := expect_unif_eq_of_eq (Nat.two_pow_pos (p.k * p.a + p.h))
      (Nat.mul_pos (Nat.two_pow_pos (p.k * p.a)) (Nat.two_pow_pos p.h)) hpow g
    rw [hrew, expect_unif_mul_split (Nat.two_pow_pos _) (Nat.two_pow_pos p.h) g]
    exact expect_unif_pow_eq_tuple p.a p.k
      (fun q => expect (.unif (2 ^ p.h) (Nat.two_pow_pos p.h)) fun idx => g (q * 2 ^ p.h + idx.val))
  rw [hstep1,
    hstep2 (fun q1 => expect (.unif (2 ^ rem) (Nat.two_pow_pos rem)) fun tail => f (beVec32 (q1 * 2 ^ rem + tail.val))),
    hstep3 (fun q2 => expect (.unif (2 ^ p.z) (Nat.two_pow_pos p.z)) fun zb =>
      expect (.unif (2 ^ rem) (Nat.two_pow_pos rem)) fun tail =>
        f (beVec32 ((q2 * 2 ^ p.z + zb.val) * 2 ^ rem + tail.val)))]
  -- Reorder: pull `zb` to outermost, then `idx`, then `xs`, then `tail`
  rw [expect_swap (unifTuple (2 ^ p.a) (Nat.two_pow_pos p.a) p.k) (.unif (2 ^ p.h) (Nat.two_pow_pos p.h))]
  have hswap1 : expect (.unif (2 ^ p.h) (Nat.two_pow_pos p.h)) (fun idx =>
        expect (unifTuple (2 ^ p.a) (Nat.two_pow_pos p.a) p.k) fun xs =>
        expect (.unif (2 ^ p.z) (Nat.two_pow_pos p.z)) fun zb =>
        expect (.unif (2 ^ rem) (Nat.two_pow_pos rem)) fun tail =>
          f (beVec32 (((packFors p.a p.k xs * 2 ^ p.h + idx.val) * 2 ^ p.z + zb.val) * 2 ^ rem + tail.val))) =
      expect (.unif (2 ^ p.h) (Nat.two_pow_pos p.h)) (fun idx =>
        expect (.unif (2 ^ p.z) (Nat.two_pow_pos p.z)) fun zb =>
        expect (unifTuple (2 ^ p.a) (Nat.two_pow_pos p.a) p.k) fun xs =>
        expect (.unif (2 ^ rem) (Nat.two_pow_pos rem)) fun tail =>
          f (beVec32 (((packFors p.a p.k xs * 2 ^ p.h + idx.val) * 2 ^ p.z + zb.val) * 2 ^ rem + tail.val))) :=
    expect_congr _ fun idx => expect_swap ..
  rw [hswap1, expect_swap (.unif (2 ^ p.h) (Nat.two_pow_pos p.h)) (.unif (2 ^ p.z) (Nat.two_pow_pos p.z))]
  simp only [unifDigestFixedZ, expect_bind, expect_pure, packDigestWithZ, rem]

/-! ## Real bounded message-digest counter search factorization -/

/-- Outcome of one bounded counter search: rejected digests for counters `0 .. rej.length − 1`,
and the accepted digest at counter `rej.length` if one succeeded within the budget. -/
structure CtrTrace where
  rej : List (Vector UInt8 32)
  acc : Option (Vector UInt8 32)

/-- Real counter search drawing up to `m` independent unconditioned 32-byte digests `unifDigestVec`,
stopping at the first digest with `zeroOK p v.toList = true`. -/
def sampleCtrTrace (p : Params) : Nat → Dist CtrTrace
  | 0 => .pure ⟨[], none⟩
  | m + 1 =>
    .bind unifDigestVec fun v =>
      if zeroOK p v.toList then
        .pure ⟨[], some v⟩
      else
        .bind (sampleCtrTrace p m) fun tr =>
        .pure ⟨v :: tr.rej, tr.acc⟩

/-- Rejected-prefix-only trace distribution: draws the stopping coins and rejected digests
(`zeroOK = false`) without drawing the accepted digest, returning `(rej, succeeded)`. -/
def sampleRejTrace (p : Params) : Nat → Dist (List (Vector UInt8 32) × Bool)
  | 0 => .pure ([], false)
  | m + 1 =>
    .bind (.unif (2 ^ p.z) (Nat.two_pow_pos p.z)) fun zb =>
      if zb.val = 0 then
        .pure ([], true)
      else
        .bind (unifDigestFixedZ p zb.val) fun v =>
        .bind (sampleRejTrace p m) fun r =>
        .pure (v :: r.1, r.2)

/-- `q` independent rejected-prefix counter-search traces. -/
def sampleRejTraces (p : Params) (maxCtr : Nat) : Nat → Dist (List (List (Vector UInt8 32) × Bool))
  | 0 => .pure []
  | q + 1 =>
    .bind (sampleRejTrace p maxCtr) fun r =>
    .bind (sampleRejTraces p maxCtr q) fun rs =>
    .pure (r :: rs)

/-- Support invariant of `sampleRejTrace p m`: every rejected prefix has length `≤ m`, every
digest in it satisfies `zeroOK p v.toList = false`, and if `succeeded = true` then length `< m`. -/
theorem expect_sampleRejTrace_support {p : Params} (hv : p.Valid) :
    ∀ (m : Nat) (f g : List (Vector UInt8 32) × Bool → NNQ),
      (∀ r, r.1.length ≤ m → (r.2 = true → r.1.length < m) →
        (∀ v ∈ r.1, zeroOK p v.toList = false) → f r = g r) →
      expect (sampleRejTrace p m) f = expect (sampleRejTrace p m) g
  | 0, f, g, h =>
    h ([], false) (Nat.le_refl 0) (fun hc => by cases hc) (by simp)
  | m + 1, f, g, h => by
    simp only [sampleRejTrace, expect_bind]
    refine expect_congr _ fun zb => ?_
    by_cases hz : zb.val = 0
    · simp only [hz, ↓reduceIte, expect_pure]
      exact h ([], true) (Nat.zero_le _) (fun _ => Nat.zero_lt_succ m) (by simp)
    · simp only [hz, ↓reduceIte, expect_bind, expect_pure]
      refine expect_unifDigestFixedZ_support hv zb.isLt _ _ fun v hvz => ?_
      have hv_false : zeroOK p v.toList = false := by simp [hvz, hz]
      refine expect_sampleRejTrace_support hv m _ _ fun r hlen hok hrej => ?_
      refine h (v :: r.1, r.2) (by simp; omega) (fun hr => by simp; have := hok hr; omega) ?_
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hrest
      · exact hv_false
      · exact hrej w hrest

/-- Support invariant of `sampleRejTraces p maxCtr q`. -/
theorem expect_sampleRejTraces_support {p : Params} (hv : p.Valid) (maxCtr : Nat) :
    ∀ (q : Nat) (f g : List (List (Vector UInt8 32) × Bool) → NNQ),
      (∀ rs, rs.length = q →
        (∀ r ∈ rs, r.1.length ≤ maxCtr ∧ (r.2 = true → r.1.length < maxCtr) ∧
          ∀ v ∈ r.1, zeroOK p v.toList = false) → f rs = g rs) →
      expect (sampleRejTraces p maxCtr q) f = expect (sampleRejTraces p maxCtr q) g
  | 0, f, g, h => h [] rfl (by simp)
  | q + 1, f, g, h => by
    simp only [sampleRejTraces, expect_bind, expect_pure]
    refine expect_sampleRejTrace_support hv maxCtr _ _ fun r hlen hok hrej => ?_
    refine expect_sampleRejTraces_support hv maxCtr q _ _ fun rs hrslen hrs => ?_
    refine h (r :: rs) (by simp [hrslen]) fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact ⟨hlen, hok, hrej⟩
    · exact hrs x hrest

/-- **Exact counter-search factorization**: running a real bounded counter search `sampleCtrTrace p m`
against unconditioned `unifDigestVec` is identically distributed to independently drawing a
rejected-prefix trace `r ← sampleRejTrace p m` and a valid digest `d ← unifValidDigest p`. -/
theorem sampleCtrTrace_eq_rej_valid {p : Params} (hv : p.Valid) (m : Nat) :
    ∀ (f : CtrTrace → NNQ),
      expect (sampleCtrTrace p m) f =
        expect (sampleRejTrace p m) fun r =>
        expect (unifValidDigest p) fun d =>
          f ⟨r.1, if r.2 then some d else none⟩ := by
  induction m with
  | zero =>
    intro f
    simp only [sampleCtrTrace, sampleRejTrace, expect_pure, Bool.false_eq_true, ↓reduceIte]
    exact (expect_const (unifValidDigest p) _).symm
  | succ m ih =>
    intro f
    have hL : expect (sampleCtrTrace p (m + 1)) f =
        expect unifDigestVec (fun v =>
          if zeroOK p v.toList = true then f ⟨[], some v⟩
          else expect (sampleCtrTrace p m) fun tr => f ⟨v :: tr.rej, tr.acc⟩) := by
      rw [sampleCtrTrace, expect_bind]
      refine expect_congr unifDigestVec fun v => ?_
      cases zeroOK p v.toList <;> simp [expect_pure, expect_bind]
    have hR : (expect (sampleRejTrace p (m + 1)) fun r =>
          expect (unifValidDigest p) fun d => f ⟨r.1, if r.2 then some d else none⟩) =
        expect (.unif (2 ^ p.z) (Nat.two_pow_pos p.z)) fun zb =>
          if zb.val = 0 then
            expect (unifValidDigest p) fun d => f ⟨[], some d⟩
          else
            expect (unifDigestFixedZ p zb.val) fun v =>
            expect (sampleRejTrace p m) fun r =>
            expect (unifValidDigest p) fun d => f ⟨v :: r.1, if r.2 then some d else none⟩ := by
      rw [sampleRejTrace, expect_bind]
      refine expect_congr _ fun zb => ?_
      by_cases hz : zb.val = 0
      · simp only [hz, ↓reduceIte, expect_pure]
      · simp only [hz, ↓reduceIte, expect_bind, expect_pure]
    rw [hL, hR, expect_unifDigestVec_split_z hv]
    refine expect_congr _ fun zb => ?_
    by_cases hz : zb.val = 0
    · rw [ite_eq_left hz]
      have hsup := expect_unifDigestFixedZ_support hv zb.isLt
        (fun v => if zeroOK p v.toList = true then f ⟨[], some v⟩
          else expect (sampleCtrTrace p m) fun tr => f ⟨v :: tr.rej, tr.acc⟩)
        (fun v => f ⟨[], some v⟩)
        (fun v hvz => by
          have hv_true : zeroOK p v.toList = true := by simp [hvz, hz]
          rw [ite_eq_left hv_true])
      rw [hsup, hz, unifDigestFixedZ_zero]
    · rw [ite_eq_right hz]
      refine expect_unifDigestFixedZ_support hv zb.isLt _ _ fun v hvz => ?_
      have hv_false : zeroOK p v.toList = false := by simp [hvz, hz]
      rw [ite_eq_right (by simp [hv_false])]
      exact ih (fun tr => f ⟨v :: tr.rej, tr.acc⟩)

end Security
end BSlhDsa128
