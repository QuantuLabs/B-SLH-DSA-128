import BSlhDsa128.Extracted.Funs
import BSlhDsa128.Refine.Adrs
import BSlhDsa128.Spec.Params
import BSlhDsa128.Theorems.Sets

/-! # Refinement: the parameter functions of the verifier

The extracted `layer_ok`, `Params::is_valid`, `signature_len`, `hash_calls`, `height` and `encode`
against `BSlhDsa128.Params`. A
verifier parameter set stands for the specification set `toSpec rp` (its first `layers` trees); the
encoding is `canonical` when it has at most two layers and a one-layer set leaves the second tree zero.
Every statement `f ⦃ r => P r ⦄` says that `f` returns (no panic: every index is in bounds and no
arithmetic overflows) a value `r` with `P r`, for all inputs. -/

open Aeneas Aeneas.Std Result WP

namespace BSlhDsa128.Refine

/-- Height of the tree of layer `j` in the verifier's parameters. -/
def hgt (rp : b_slh_dsa_128.Params) (j : Nat) : Nat := (rp.tree_heights.val[j]!).val
/-- Quaternary levels of the tree of layer `j` in the verifier's parameters. -/
def qt (rp : b_slh_dsa_128.Params) (j : Nat) : Nat := (rp.tree_quat.val[j]!).val

/-- The parameters of the specification that the verifier's parameters stand for: the first `layers`
trees, layer 0 first. -/
def toSpec (rp : b_slh_dsa_128.Params) : Params where
  heights := [hgt rp 0, hgt rp 1].take rp.layers.val
  quats := [qt rp 0, qt rp 1].take rp.layers.val
  k := rp.fors_trees.val
  a := rp.fors_height.val
  fq := rp.fors_quat.val
  z := rp.zero_bits.val
  lgw := rp.wots_bits.val
  l := rp.wots_chains.val
  T := rp.wots_steps.val

/-- The verifier's encoding is canonical: at most two layers, and the unused tree of a one-layer set
is zero. -/
def canonical (rp : b_slh_dsa_128.Params) : Bool :=
  rp.layers.val ≤ 2 && (rp.layers.val != 1 || (hgt rp 1 == 0 && qt rp 1 == 0))

theorem height_spec (rp : b_slh_dsa_128.Params) : rp.height ⦃ h => h.val = hgt rp 0 + hgt rp 1 ⦄ := by
  unfold b_slh_dsa_128.Params.height
  step*
  simp_all [hgt]

theorem hgt_eq (rp : b_slh_dsa_128.Params) (j : Nat) (hj : j < 2) :
    hgt rp j = ((↑rp.tree_heights : List U8)[j]'(by simpa using hj)).val := by
  simp [hgt, getElem!_pos, hj]

theorem qt_eq (rp : b_slh_dsa_128.Params) (j : Nat) (hj : j < 2) :
    qt rp j = ((↑rp.tree_quat : List U8)[j]'(by simpa using hj)).val := by
  simp [qt, getElem!_pos, hj]

theorem layer_ok_spec (h q : U8) (top : Bool) :
    b_slh_dsa_128.layer_ok h q top ⦃ b => b = (decide (1 ≤ h.val) && decide (h.val ≤ 32) &&
      if top then decide (2 * q.val ≤ h.val) else decide (2 * q.val < h.val)) ⦄ := by
  unfold b_slh_dsa_128.layer_ok
  step*
  all_goals subst_vars
  all_goals (rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; scalar_tac)

attribute [local step] layer_ok_spec

/-- The layer checks of `Params::is_valid`, on numbers. -/
def layersOK (rp : b_slh_dsa_128.Params) : Bool :=
  (rp.layers.val == 1 && 1 ≤ hgt rp 0 && hgt rp 0 ≤ 32 && 2 * qt rp 0 ≤ hgt rp 0 && hgt rp 1 == 0 &&
      qt rp 1 == 0) ||
    (rp.layers.val == 2 && 1 ≤ hgt rp 0 && hgt rp 0 ≤ 32 && 2 * qt rp 0 < hgt rp 0 && 1 ≤ hgt rp 1 &&
      hgt rp 1 ≤ 32 && 2 * qt rp 1 ≤ hgt rp 1)

/-- The checks of `Params::is_valid` in its order, on numbers. -/
def checks (rp : b_slh_dsa_128.Params) : Bool :=
  let k := rp.fors_trees.val; let a := rp.fors_height.val; let fq := rp.fors_quat.val
  let z := rp.zero_bits.val; let lgw := rp.wots_bits.val; let l := rp.wots_chains.val
  let t := rp.wots_steps.val; let h := hgt rp 0 + hgt rp 1
  layersOK rp && h ≤ 40 && 1 ≤ k && k ≤ 16 && 1 ≤ a && a ≤ 32 && k * 2 ^ a ≤ 2 ^ 32 && 2 * fq < a &&
  z ≤ 24 && k * a + h + z ≤ 256 && 1 ≤ lgw && lgw ≤ 8 && l ≤ 128 && 128 ≤ l * lgw && l * lgw ≤ 256 &&
  0 < t && t < l * (2 ^ lgw - 1)

theorem shl_u64 (i : U64) (a : U32) (hi : i.val ≤ 16) (ha : a.val ≤ 32) :
    i.val <<< a.val % U64.size = i.val * 2 ^ a.val := by
  have h1 : i.val * 2 ^ a.val ≤ 16 * 2 ^ 32 := Nat.mul_le_mul hi (Nat.pow_le_pow_right (by decide) ha)
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.U64_numBits_eq]; omega)]

theorem shl_u32 (a : U32) (ha : a.val ≤ 8) : 1 <<< a.val % U32.size = 2 ^ a.val := by
  have h1 : 2 ^ a.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) ha
  rw [Nat.shiftLeft_eq, Nat.one_mul,
    Nat.mod_eq_of_lt (by simp only [U32.size, U32.numBits, UScalarTy.U32_numBits_eq]; omega)]

theorem shl_32 : 1 <<< 32 % U64.size = 2 ^ 32 := by
  simp only [U64.size, U64.numBits, UScalarTy.U64_numBits_eq]; decide

theorem checks_of_not (rp : b_slh_dsa_128.Params) (h : layersOK rp = false) : checks rp = false := by
  unfold checks
  rw [h]
  rfl

private theorem true_eq_iff (b : Bool) : (true = b) ↔ (b = true) := ⟨Eq.symm, Eq.symm⟩

theorem shl_k_spec (i : U64) (a : U32) (hi : i.val ≤ 16) (ha : a.val ≤ 32) :
    (i <<< a) ⦃ r => r.val = i.val * 2 ^ a.val ⦄ := by
  step*
  rw [shl_u64 i a hi ha] at *
  assumption

theorem shl_one_spec (a : U32) (ha : a.val ≤ 8) :
    (1#u32 <<< a) ⦃ r => r.val = 2 ^ a.val ∧ 1 ≤ r.val ∧ r.val ≤ 256 ⦄ := by
  have h1 : 2 ^ a.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) ha
  have h2 := Nat.one_le_two_pow (n := a.val)
  step*
  rw [shl_u32 a ha] at r_post
  omega

theorem shl_32_spec : (1#u64 <<< 32#i32) ⦃ r => r.val = 2 ^ 32 ⦄ := by
  step*

attribute [local step] shl_k_spec shl_one_spec shl_32_spec

set_option maxHeartbeats 1000000 in
theorem is_valid_checks (rp : b_slh_dsa_128.Params) : rp.is_valid ⦃ b => b = checks rp ⦄ := by
  unfold b_slh_dsa_128.Params.is_valid b_slh_dsa_128.Params.height
  step*
  refine spec_bind (Pₘ := fun b => b = layersOK rp) ?_ ?_
  · step*
    all_goals
      subst_vars
      rw [Bool.eq_iff_iff]
      simp only [layersOK, hgt_eq rp 0 (by decide), hgt_eq rp 1 (by decide), qt_eq rp 0 (by decide),
        qt_eq rp 1 (by decide), Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
        ite_true, ite_false, Bool.false_eq_true, true_eq_iff] at *
      scalar_tac
  · intro layers hl
    subst hl
    cases hL : layersOK rp
    · step*
      exact (checks_of_not rp hL).symm
    · step*
      all_goals
        try have p3 : l.val * i9.val ≤ 128 * 255 := Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
        try simp only [i9_post, i8_post] at i10_post
        subst_vars
        first
        | rw [Bool.eq_iff_iff]
          simp only [checks, hL, hgt_eq rp 0 (by decide), hgt_eq rp 1 (by decide), Bool.true_and,
            Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, false_iff]
          scalar_tac
        | scalar_tac

private theorem a_le (k a : Nat) : ¬ 1 ≤ k ∨ ¬ k * 2 ^ a ≤ 2 ^ 32 ∨ a ≤ 32 := by
  by_cases hk : 1 ≤ k
  · by_cases h : k * 2 ^ a ≤ 2 ^ 32
    · have : 2 ^ a ≤ 2 ^ 32 := Nat.le_trans (Nat.le_mul_of_pos_left _ hk) h
      exact Or.inr (Or.inr ((Nat.pow_le_pow_iff_right (by decide)).mp this))
    · exact Or.inr (Or.inl h)
  · exact Or.inl hk

theorem checks_eq (rp : b_slh_dsa_128.Params) : checks rp = (canonical rp && (toSpec rp).valid) := by
  have ha := a_le rp.fors_trees.val rp.fors_height.val
  rw [Bool.eq_iff_iff]
  rcases (show rp.layers.val = 0 ∨ rp.layers.val = 1 ∨ rp.layers.val = 2 ∨ 3 ≤ rp.layers.val by omega)
    with hL | hL | hL | hL
  all_goals
    simp only [checks, layersOK, canonical, toSpec, Params.valid, Params.d, Params.h, Params.trees,
      Params.w, hL, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
  · simp
  · simp [treesOK]
    omega
  · simp [treesOK]
    omega
  · have h1 : rp.layers.val ≠ 1 := by omega
    have h2 : rp.layers.val ≠ 2 := by omega
    have h3 : ¬ rp.layers.val ≤ 2 := by omega
    simp [h1, h2, h3]

theorem is_valid_spec (rp : b_slh_dsa_128.Params) :
    rp.is_valid ⦃ b => b = (canonical rp && (toSpec rp).valid) ⦄ := by
  rw [← checks_eq]
  exact is_valid_checks rp

theorem sigLen_rust (rp : b_slh_dsa_128.Params) (hv : (toSpec rp).valid = true)
    (hL : (rp.layers.val = 1 ∧ hgt rp 1 = 0 ∧ qt rp 1 = 0) ∨ rp.layers.val = 2) :
    (toSpec rp).sigLen = 20 + 16 * rp.fors_trees.val * (1 + rp.fors_height.val + rp.fors_quat.val) +
      rp.layers.val * (4 + 16 * rp.wots_chains.val) + 16 * (hgt rp 0 + hgt rp 1 + (qt rp 0 + qt rp 1)) := by
  rw [Params.sigLen_eq hv]
  rcases hL with ⟨h1, h2, h3⟩ | h1
  · simp [toSpec, Params.trees, h1, h2, h3]
    ring
  · simp [toSpec, Params.trees, h1]
    ring

theorem mul_small (x y : Usize) (hx : x.val ≤ 2 ^ 8) (hy : y.val ≤ 2 ^ 16) :
    (x * y) ⦃ z => z.val = x.val * y.val ∧ z.val ≤ 2 ^ 24 ⦄ := by
  have := Nat.mul_le_mul hx hy
  step*

attribute [local step] mul_small

theorem signature_len_spec (rp : b_slh_dsa_128.Params) :
    rp.signature_len ⦃ n => n.val = if checks rp then (toSpec rp).sigLen else 0 ⦄ := by
  unfold b_slh_dsa_128.Params.signature_len
  apply spec_bind (is_valid_checks rp)
  intro b hb
  subst hb
  cases hc : checks rp
  · simp
  · have hv : (toSpec rp).valid = true := by
      have := checks_eq rp
      rw [hc] at this
      simp_all
    simp only [checks, layersOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    have hL : (rp.layers.val = 1 ∧ hgt rp 1 = 0 ∧ qt rp 1 = 0) ∨ rp.layers.val = 2 := by omega
    obtain ⟨hk, ha, hfq, hl, hd, hh, hq⟩ : rp.fors_trees.val ≤ 16 ∧ rp.fors_height.val ≤ 32 ∧
        rp.fors_quat.val ≤ 16 ∧ rp.wots_chains.val ≤ 128 ∧ rp.layers.val ≤ 2 ∧ hgt rp 0 + hgt rp 1 ≤ 40 ∧
        qt rp 0 + qt rp 1 ≤ 40 := by omega
    clear hc
    simp only [hgt_eq rp 0 (by decide), hgt_eq rp 1 (by decide), qt_eq rp 0 (by decide),
      qt_eq rp 1 (by decide)] at hh hq
    have hN : b_slh_dsa_128.hash.N = 16#usize := by unfold b_slh_dsa_128.hash.N; rfl
    unfold b_slh_dsa_128.Params.height
    simp only [hN]
    step*
    show _ = (toSpec rp).sigLen
    rw [sigLen_rust rp hv hL, n_post, i13_post, i15_post, i9_post, i12_post, i8_post, i14_post,
      i5_post, i7_post, i6_post, i11_post, i10_post, q_post]
    subst_vars
    simp only [U8.cast_Usize_val_eq, U32.cast_Usize_val_eq, i_post, U8.cast_U32_val_eq,
      hgt_eq rp 0 (by decide), hgt_eq rp 1 (by decide), qt_eq rp 0 (by decide), qt_eq rp 1 (by decide)]

theorem hashCalls_rust (rp : b_slh_dsa_128.Params) (hv : (toSpec rp).valid = true)
    (hL : (rp.layers.val = 1 ∧ hgt rp 1 = 0 ∧ qt rp 1 = 0) ∨ rp.layers.val = 2) :
    (toSpec rp).hashCalls = 2 + rp.fors_trees.val * (rp.fors_height.val - rp.fors_quat.val) +
      rp.layers.val * (rp.wots_steps.val + 2) + (hgt rp 0 + hgt rp 1) - (qt rp 0 + qt rp 1) -
      (rp.layers.val - 1) := by
  have hv' := (Params.valid_iff _).mp hv
  have ht := hv'.trees_ok
  rcases hL with ⟨h1, h2, h3⟩ | h1
  · simp [Params.hashCalls, toSpec, Params.trees, Params.d, h1, h2, h3, treesOK] at ht ⊢
    omega
  · simp [Params.hashCalls, toSpec, Params.trees, Params.d, h1, treesOK] at ht ⊢
    omega

theorem hash_calls_spec (rp : b_slh_dsa_128.Params) :
    rp.hash_calls ⦃ n => n.val = if checks rp then (toSpec rp).hashCalls else 0 ⦄ := by
  unfold b_slh_dsa_128.Params.hash_calls
  apply spec_bind (is_valid_checks rp)
  intro b hb
  subst hb
  cases hc : checks rp
  · simp
  · have hv : (toSpec rp).valid = true := by
      have := checks_eq rp
      rw [hc] at this
      simp_all
    simp only [checks, layersOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    have hL : (rp.layers.val = 1 ∧ hgt rp 1 = 0 ∧ qt rp 1 = 0) ∨ rp.layers.val = 2 := by omega
    have hw : rp.wots_chains.val * (2 ^ rp.wots_bits.val - 1) ≤ 128 * (2 ^ 8 - 1) :=
      Nat.mul_le_mul (by omega) (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) 1)
    obtain ⟨hk, ha, hfq, ht, hd1, hd2, hh, hq0, hq1⟩ : rp.fors_trees.val ≤ 16 ∧ rp.fors_height.val ≤ 32 ∧
        rp.fors_quat.val < rp.fors_height.val ∧ rp.wots_steps.val < 2 ^ 15 ∧ 1 ≤ rp.layers.val ∧
        rp.layers.val ≤ 2 ∧ hgt rp 0 + hgt rp 1 ≤ 40 ∧ 2 * qt rp 0 ≤ hgt rp 0 ∧ 2 * qt rp 1 ≤ hgt rp 1 := by
      omega
    clear hc hw
    simp only [hgt_eq rp 0 (by decide), hgt_eq rp 1 (by decide), qt_eq rp 0 (by decide),
      qt_eq rp 1 (by decide)] at hh hq0 hq1
    unfold b_slh_dsa_128.Params.height
    step*
    show _ = (toSpec rp).hashCalls
    rw [hashCalls_rust rp hv hL, n_post, i13_post, i14_post, i12_post, i11_post, i7_post, i10_post, i6_post,
      i5_post, i9_post, q_post]
    subst_vars
    simp only [U8.cast_Usize_val_eq, U16.cast_Usize_val_eq, U32.cast_Usize_val_eq, i_post, U8.cast_U32_val_eq,
      hgt_eq rp 0 (by decide), hgt_eq rp 1 (by decide), qt_eq rp 0 (by decide), qt_eq rp 1 (by decide)]

/-- `Params::is_valid` accepts exactly the canonical encodings of valid parameters. -/
theorem is_valid_refines (rp : b_slh_dsa_128.Params) :
    rp.is_valid ⦃ b => b = (canonical rp && (toSpec rp).valid) ⦄ := is_valid_spec rp

/-- `Params::signature_len` is `sigLen` of the parameters it encodes, 0 when they are not valid. -/
theorem signature_len_refines (rp : b_slh_dsa_128.Params) :
    rp.signature_len ⦃ n => n.val =
      if canonical rp && (toSpec rp).valid then (toSpec rp).sigLen else 0 ⦄ := by
  rw [← checks_eq]
  exact signature_len_spec rp

/-- `Params::hash_calls` is `hashCalls` of the parameters it encodes, 0 when they are not valid. -/
theorem hash_calls_refines (rp : b_slh_dsa_128.Params) :
    rp.hash_calls ⦃ n => n.val =
      if canonical rp && (toSpec rp).valid then (toSpec rp).hashCalls else 0 ⦄ := by
  rw [← checks_eq]
  exact hash_calls_spec rp

/-- `Params::height` is `h = Σ h_j` of the parameters it encodes, when they are canonical. -/
theorem height_refines (rp : b_slh_dsa_128.Params) (hc : canonical rp = true) (hd : 1 ≤ rp.layers.val) :
    rp.height ⦃ h => h.val = (toSpec rp).h ⦄ := by
  apply spec_mono (height_spec rp)
  intro h hh
  rw [hh]
  simp only [canonical, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq] at hc
  rcases (show rp.layers.val = 1 ∨ rp.layers.val = 2 by omega) with h1 | h1
  · simp [toSpec, Params.h, h1, show hgt rp 1 = 0 by omega]
  · simp [toSpec, Params.h, h1]

private theorem list2 {α} (l : List α) (h : l.length = 2) : l = [l[0], l[1]] := by
  match l, h with
  | [_, _], _ => rfl

/-- `Params::encode` never panics and returns the 13 big-endian bytes of all fields in declaration order. -/
theorem encode_spec (rp : b_slh_dsa_128.Params) :
    rp.encode ⦃ r => b_slh_dsa_128.toBytes r.val =
      be rp.layers.val 1 ++ be (hgt rp 0) 1 ++ be (hgt rp 1) 1 ++
      be (qt rp 0) 1 ++ be (qt rp 1) 1 ++
      be rp.fors_trees.val 1 ++ be rp.fors_height.val 1 ++ be rp.fors_quat.val 1 ++
      be rp.zero_bits.val 1 ++ be rp.wots_bits.val 1 ++ be rp.wots_chains.val 1 ++
      be rp.wots_steps.val 2 ⦄ := by
  unfold b_slh_dsa_128.Params.encode
  step*
  have ht2 : b_slh_dsa_128.toBytes [i4, i5] = be rp.wots_steps.val 2 := by
    have htv : (core.num.U16.to_be_bytes rp.wots_steps).val = t.val := by
      rw [t_post]; unfold core.num.U16.to_be_bytes; rw [Array.from_val]
    have hlen : t.val.length = 2 := by simp
    have hlist : t.val = [i4, i5] := by
      rw [list2 t.val hlen, i4_post, i5_post]
    rw [← hlist, ← htv, toBytes_u16]
  have h1 : ∀ x : U8, [UInt8.ofBitVec x.bv] = be x.val 1 := fun x => toBytes_one x
  change b_slh_dsa_128.toBytes [rp.layers, i, i1, i2, i3, rp.fors_trees, rp.fors_height,
    rp.fors_quat, rp.zero_bits, rp.wots_bits, rp.wots_chains, i4, i5] = _
  have hsplit : b_slh_dsa_128.toBytes [rp.layers, i, i1, i2, i3, rp.fors_trees, rp.fors_height,
      rp.fors_quat, rp.zero_bits, rp.wots_bits, rp.wots_chains, i4, i5] =
      [UInt8.ofBitVec rp.layers.bv] ++ [UInt8.ofBitVec i.bv] ++ [UInt8.ofBitVec i1.bv] ++
      [UInt8.ofBitVec i2.bv] ++ [UInt8.ofBitVec i3.bv] ++ [UInt8.ofBitVec rp.fors_trees.bv] ++
      [UInt8.ofBitVec rp.fors_height.bv] ++ [UInt8.ofBitVec rp.fors_quat.bv] ++
      [UInt8.ofBitVec rp.zero_bits.bv] ++ [UInt8.ofBitVec rp.wots_bits.bv] ++
      [UInt8.ofBitVec rp.wots_chains.bv] ++ b_slh_dsa_128.toBytes [i4, i5] := by
    simp [b_slh_dsa_128.toBytes]
  rw [hsplit, ht2, h1, h1, h1, h1, h1, h1, h1, h1, h1, h1, h1]
  simp [hgt_eq rp 0 (by decide), hgt_eq rp 1 (by decide), qt_eq rp 0 (by decide),
    qt_eq rp 1 (by decide), i_post, i1_post, i2_post, i3_post]

/-- `Params::encode` refines `BSlhDsa128.Params.enc` on every canonical parameter set with `d ≥ 1`. -/
theorem encode_refines (rp : b_slh_dsa_128.Params) (hc : canonical rp = true) (hd : 1 ≤ rp.layers.val) :
    rp.encode ⦃ r => b_slh_dsa_128.toBytes r.val = (toSpec rp).enc ⦄ := by
  apply spec_mono (encode_spec rp)
  intro r hr
  rw [hr]
  simp only [canonical, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq] at hc
  rcases (show rp.layers.val = 1 ∨ rp.layers.val = 2 by omega) with h1 | h1
  · have h10 : hgt rp 1 = 0 := by omega
    have q10 : qt rp 1 = 0 := by omega
    simp [Params.enc, toSpec, Params.d, h1, h10, q10]
  · simp [Params.enc, toSpec, Params.d, h1]

end BSlhDsa128.Refine
