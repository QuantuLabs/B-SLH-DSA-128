import Fv.Extracted.Funs
import Fv.Theorems.Basic
import Aeneas.Data.BitVec

/-! # Refinement: the digest words of the verifier

`words` reads a 32-byte digest as four big-endian 64-bit words followed by a zero word, and `bits` reads
`n` bits of those words from bit `off`, most significant first. `words_bits_refines`: for `1 ≤ n ≤ 64` and
`off + n ≤ 256`, neither panics and together they return `Fv.bitsAt` of the digest (SPEC step 1).
`words_wots_sum_refines`: when `lgw` does not divide 64, `wots_sum` returns the WOTS+C step count of
`Fv.digits`; the SWAR path of `word_digit_sum`, taken when `lgw` divides 64, is not covered here. -/

open Aeneas Aeneas.Std Result WP

namespace Fv.Refine

/-- Little-endian value of a list of bytes. -/
def leNat : List (BitVec 8) → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * leNat l

theorem leNat_lt : ∀ l : List (BitVec 8), leNat l < 2 ^ (8 * l.length)
  | [] => by simp [leNat]
  | b :: l => by
    have h := leNat_lt l
    have hb : b.toNat < 256 := b.isLt
    rw [leNat, List.length_cons, Nat.mul_succ, Nat.pow_add]
    omega

theorem leNat_append (xs : List (BitVec 8)) (b : BitVec 8) :
    leNat (xs ++ [b]) = leNat xs + 2 ^ (8 * xs.length) * b.toNat := by
  induction xs with
  | nil => simp [leNat]
  | cons x xs ih =>
    rw [List.cons_append, leNat, ih, leNat, List.length_cons, Nat.mul_succ, Nat.pow_add]
    ring

theorem leNat_reverse : ∀ l : List (BitVec 8), leNat l.reverse = Fv.toNat (l.map UInt8.ofBitVec)
  | [] => rfl
  | b :: l => by
    rw [List.reverse_cons, leNat_append, leNat_reverse l, List.length_reverse, List.map_cons, Fv.toNat,
      List.length_map, Nat.pow_mul]
    show _ = b.toNat * _ + _
    ring

theorem fromLEBytes_toNat : ∀ l : List (BitVec 8), (BitVec.fromLEBytes l).toNat = leNat l
  | [] => by simp [BitVec.fromLEBytes, leNat]
  | b :: l => by
    have h := leNat_lt l
    have hb : b.toNat < 2 ^ 8 := b.isLt
    have hP : 2 ^ (8 * (b :: l).length) = 2 ^ (8 * l.length) * 2 ^ 8 := by
      rw [List.length_cons, Nat.mul_succ, Nat.pow_add]
    have h1 : 1 ≤ 2 ^ (8 * l.length) := Nat.one_le_two_pow
    have m1 : b.toNat % (2 ^ (8 * l.length) * 2 ^ 8) = b.toNat := Nat.mod_eq_of_lt (by omega)
    have m2 : leNat l % (2 ^ (8 * l.length) * 2 ^ 8) = leNat l := Nat.mod_eq_of_lt (by omega)
    have m3 : leNat l * 2 ^ 8 % (2 ^ (8 * l.length) * 2 ^ 8) = leNat l * 2 ^ 8 := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth, fromLEBytes_toNat l, hP, m1, m2, Nat.shiftLeft_eq, m3, Nat.lor_comm,
      Nat.mul_comm (leNat l), ← Nat.two_pow_add_eq_or_of_lt hb, leNat]
    omega

/-- `u64::from_be_bytes` is the big-endian value of the 8 bytes. -/
theorem from_be_bytes_val (x : Array U8 8#usize) :
    (core.num.U64.from_be_bytes x).val = Fv.toNat (slh_dsa_fv.toBytes x.val) := by
  simp only [core.num.U64.from_be_bytes, UScalar.val, BitVec.fromBEBytes, BitVec.toNat_cast, fromLEBytes_toNat,
    leNat_reverse, List.map_map, slh_dsa_fv.toBytes]
  rfl

theorem toNat_replicate_zero : ∀ k : Nat, Fv.toNat (List.replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, Fv.toNat, toNat_replicate_zero k]

/-- `8·m` bits at bit `8·o` are the `m` bytes at byte `o`. -/
theorem toNat_slice (D : Fv.Bytes) (o m : Nat) (h : o + m ≤ D.length) :
    Fv.toNat (slice D o m) = bitsAt D (8 * o) (8 * m) := by
  have hU := toNat_lt (D.drop (o + m))
  have hS := toNat_lt (slice D o m)
  have hsl : (slice D o m).length = m := by simp [slice]; omega
  have hdl : (D.drop (o + m)).length = D.length - o - m := by simp; omega
  have hsplit : D = D.take o ++ (slice D o m ++ D.drop (o + m)) := by
    rw [slice, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hN : Fv.toNat D = Fv.toNat (D.take o) * 256 ^ (m + (D.length - o - m)) +
      (Fv.toNat (slice D o m) * 256 ^ (D.length - o - m) + Fv.toNat (D.drop (o + m))) := by
    conv_lhs => rw [hsplit]
    rw [toNat_append, toNat_append, List.length_append, hsl, hdl]
  rw [hsl] at hS
  rw [hdl] at hU
  unfold bitsAt
  rw [hN, show 8 * D.length - 8 * o - 8 * m = 8 * (D.length - o - m) by omega, Nat.pow_mul, Nat.pow_mul,
    show (2 : Nat) ^ 8 = 256 from rfl, Nat.pow_add,
    show Fv.toNat (D.take o) * (256 ^ m * 256 ^ (D.length - o - m)) +
        (Fv.toNat (slice D o m) * 256 ^ (D.length - o - m) + Fv.toNat (D.drop (o + m))) =
      256 ^ (D.length - o - m) * (Fv.toNat (D.take o) * 256 ^ m + Fv.toNat (slice D o m)) +
        Fv.toNat (D.drop (o + m)) by ring,
    Nat.mul_add_div (show 0 < 256 ^ (D.length - o - m) by positivity), Nat.div_eq_of_lt hU, Nat.add_zero, Nat.mul_comm (Fv.toNat (D.take o)),
    Nat.mul_add_mod, Nat.mod_eq_of_lt hS]

/-- Zero bytes appended after the bits read change nothing. -/
theorem bitsAt_append_zeros (d : Fv.Bytes) (k off n : Nat) (h : off + n ≤ 8 * d.length) :
    bitsAt (d ++ List.replicate k 0) off n = bitsAt d off n := by
  unfold bitsAt
  rw [toNat_append, toNat_replicate_zero, Nat.add_zero, List.length_append, List.length_replicate,
    show 8 * (d.length + k) - off - n = 8 * k + (8 * d.length - off - n) by omega, Nat.pow_add,
    show (256 : Nat) ^ k = 2 ^ (8 * k) by rw [Nat.pow_mul], Nat.mul_comm (Fv.toNat d),
    Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _)]

/-- The 64-bit window at bit `off = 64·i + sh` from the two words that hold it, as `bits` computes it. -/
theorem window_eq (D : Fv.Bytes) (i sh : Nat) (hsh : sh < 64) (hD : 64 * i + 128 ≤ 8 * D.length) :
    (bitsAt D (64 * i) 64 * 2 ^ sh % 2 ^ 64 |||
        if sh = 0 then 0 else bitsAt D (64 * i + 64) 64 / 2 ^ (64 - sh)) = bitsAt D (64 * i + sh) 64 := by
  by_cases h0 : sh = 0
  · subst h0
    simp only [Nat.pow_zero, Nat.mul_one, ↓reduceIte, Nat.or_zero, Nat.add_zero]
    exact Nat.mod_eq_of_lt (bitsAt_lt _ _ _)
  · rw [ite_eq_right h0]
    have hX := bitsAt_lt D (64 * i + sh) 64
    have hW := bitsAt_lt D (64 * i + 64) 64
    have e64 : 2 ^ 64 = 2 ^ (64 - sh) * 2 ^ sh := by rw [← Nat.pow_add]; congr 1; omega
    -- the high part
    have hhi : bitsAt D (64 * i) 64 * 2 ^ sh % 2 ^ 64 = bitsAt D (64 * i + sh) (64 - sh) * 2 ^ sh := by
      rw [e64, Nat.mul_mod_mul_right]
      congr 1
      have := bitsAt_window D (64 * i) 64 0 (64 - sh) (by omega) (by omega)
      rw [Nat.pow_zero, Nat.div_one] at this
      rw [this]
      congr 1
      omega
    -- the low part
    have hlo : bitsAt D (64 * i + 64) 64 / 2 ^ (64 - sh) = bitsAt D (64 * i + 64) sh := by
      have := bitsAt_window D (64 * i + 64) 64 (64 - sh) sh (by omega) (by omega)
      rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; convert hW using 2; omega))] at this
      rw [this]
      congr 1
      omega
    -- the window, split at `sh` bits from its end
    have hsplit : bitsAt D (64 * i + sh) 64 =
        2 ^ sh * bitsAt D (64 * i + sh) (64 - sh) + bitsAt D (64 * i + 64) sh := by
      have q := bitsAt_window D (64 * i + sh) 64 sh (64 - sh) (by omega) (by omega)
      rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; convert hX using 2; omega))] at q
      have r := bitsAt_window D (64 * i + sh) 64 0 sh (by omega) (by omega)
      rw [Nat.pow_zero, Nat.div_one] at r
      rw [show 64 * i + sh + 64 - sh - (64 - sh) = 64 * i + sh by omega] at q
      rw [show 64 * i + sh + 64 - 0 - sh = 64 * i + 64 by omega] at r
      rw [← q, ← r, Nat.div_add_mod]
    rw [hhi, hlo, hsplit, Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt (bitsAt_lt _ _ _)]

/-- The top `n` bits of the 64-bit window at `off` are the `n` bits at `off`. -/
theorem window_top (D : Fv.Bytes) (off n : Nat) (hn : n ≤ 64) (hD : off + 64 ≤ 8 * D.length) :
    bitsAt D off 64 / 2 ^ (64 - n) = bitsAt D off n := by
  have hX := bitsAt_lt D off 64
  have := bitsAt_window D off 64 (64 - n) n (by omega) hD
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; convert hX using 2; omega))] at this
  rw [this]
  congr 1
  omega

/-- The 40 bytes that `words` encodes: the digest, then 8 zero bytes. -/
def digest40 (d : Array U8 32#usize) : Fv.Bytes := slh_dsa_fv.toBytes d.val ++ List.replicate 8 0

@[local step]
theorem from_be_bytes_spec (x : Array U8 8#usize) :
    lift (core.num.U64.from_be_bytes x) ⦃ y => y.val = Fv.toNat (slh_dsa_fv.toBytes x.val) ⦄ := by
  unfold lift
  simp only [spec_ok]
  exact from_be_bytes_val x

private theorem list8 {α} (l : List α) (h : l.length = 8) :
    l = [l[0], l[1], l[2], l[3], l[4], l[5], l[6], l[7]] := by
  match l, h with
  | [_, _, _, _, _, _, _, _], _ => rfl

theorem toBytes_length (d : Array U8 32#usize) : (slh_dsa_fv.toBytes d.val).length = 32 := by
  simp [slh_dsa_fv.toBytes]

/-- Word `o / 8` of `words`: the 8 bytes from `o`, as 64 bits of `digest40`. -/
theorem word_read (d : Array U8 32#usize) (o : Nat) (h : o + 8 ≤ 32) :
    Fv.toNat (slh_dsa_fv.toBytes ((d.val.drop o).take 8)) = bitsAt (digest40 d) (8 * o) 64 := by
  have hl := toBytes_length d
  rw [show (64 : Nat) = 8 * 8 from rfl, ← toNat_slice (digest40 d) o 8 (by simp [digest40, hl]; omega)]
  congr 1
  simp only [slh_dsa_fv.toBytes, slice, digest40, List.map_take, List.map_drop] at hl ⊢
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem word4 (d : Array U8 32#usize) : bitsAt (digest40 d) (64 * 4) 64 = 0 := by
  have hl := toBytes_length d
  rw [show 64 * 4 = 8 * 32 from rfl, show (64 : Nat) = 8 * 8 from rfl,
    ← toNat_slice (digest40 d) 32 8 (by simp [digest40, hl])]
  simp [slice, digest40, List.drop_left' hl, Fv.toNat]

theorem getElem!_set' {α} [Inhabited α] (l : List α) (i k : Nat) (v : α) (hi : i < l.length) :
    (l.set i v)[k]! = if k = i then v else l[k]! := by
  by_cases h : k = i
  · subst h; simp [hi]
  · simp [h, Ne.symm h]

theorem words_loop_spec (d : Array U8 32#usize) (w : Array U64 5#usize) (i : Usize) (hi : i.val ≤ 4)
    (hw : ∀ k < 5, (w.val[k]!).val = if k < i.val then bitsAt (digest40 d) (64 * k) 64 else 0) :
    slh_dsa_fv.words_loop d w i ⦃ r => ∀ k < 5, (r.val[k]!).val = bitsAt (digest40 d) (64 * k) 64 ⦄ := by
  unfold slh_dsa_fv.words_loop
  apply loop.spec_decr_nat (fun (p : Array U64 5#usize × Usize) => 4 - p.2.val)
    (fun p => p.2.val ≤ 4 ∧ ∀ k < 5, (p.1.val[k]!).val = if k < p.2.val then bitsAt (digest40 d) (64 * k) 64 else 0)
  · rintro ⟨w1, j⟩ ⟨hj, hw1⟩
    simp only at hj hw1
    unfold slh_dsa_fv.words_loop.body
    step*
    · have hj4 : j.val < 4 := by scalar_tac
      have hl : (d.val.drop o.val).take 8 = [i1, i3, i5, i7, i9, i11, i13, i15] := by
        rw [list8 ((d.val.drop o.val).take 8) (by simp; scalar_tac)]
        simp [i1_post, i3_post, i5_post, i7_post, i9_post, i11_post, i13_post, i15_post, i2_post, i4_post,
          i6_post, i8_post, i10_post, i12_post, i14_post]
      have hv : i16.val = bitsAt (digest40 d) (64 * j.val) 64 := by
        rw [i16_post, show (Array.make 8#usize [i1, i3, i5, i7, i9, i11, i13, i15] (by simp)).val =
          [i1, i3, i5, i7, i9, i11, i13, i15] from rfl, ← hl, word_read d o.val (by scalar_tac), o_post]
        ring_nf
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro k hk
      rw [a_post, Array.set_val_eq, getElem!_set' _ _ _ _ (by simp; scalar_tac), i17_post]
      by_cases hkj : k = j.val
      · rw [ite_eq_left hkj, ite_eq_left (by omega), hv, hkj]
      · rw [ite_eq_right hkj, hw1 k hk]
        by_cases hkl : k < j.val
        · rw [ite_eq_left hkl, ite_eq_left (by omega)]
        · rw [ite_eq_right hkl, ite_eq_right (by omega)]
    · intro k hk
      have hj4 : j.val = 4 := by scalar_tac
      rw [hw1 k hk]
      by_cases hk4 : k < 4
      · rw [ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega), show k = 4 by omega, word4]
  · exact ⟨hi, hw⟩

theorem words_spec (d : Array U8 32#usize) :
    slh_dsa_fv.words d ⦃ w => ∀ k < 5, (w.val[k]!).val = bitsAt (digest40 d) (64 * k) 64 ⦄ := by
  unfold slh_dsa_fv.words
  apply words_loop_spec d _ 0#usize (by simp)
  intro k hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with h | h | h | h | h <;> subst h <;> rfl

theorem bits_spec (w : Array U64 5#usize) (off n : Usize) (hoff : off.val < 256) (hn1 : 1 ≤ n.val)
    (hn : n.val ≤ 64) :
    slh_dsa_fv.bits w off n ⦃ r => r.val =
      ((w.val[off.val / 64]!).val * 2 ^ (off.val % 64) % 2 ^ 64 |||
        if off.val % 64 = 0 then 0 else (w.val[off.val / 64 + 1]!).val / 2 ^ (64 - off.val % 64)) /
          2 ^ (64 - n.val) ⦄ := by
  unfold slh_dsa_fv.bits
  step*
  have hsh : sh.val < 64 := by scalar_tac
  have hw5 : w.val.length = 5 := by simp
  refine spec_bind (Pₘ := fun lo : U64 => lo.val =
    if sh.val = 0 then 0 else (w.val[i.val + 1]!).val / 2 ^ (64 - sh.val)) ?_ ?_
  · split
    · rename_i h0
      rw [spec_ok]
      have : sh.val = 0 := by rw [h0]; rfl
      simp [this]
    · rename_i h0
      have hne : sh.val ≠ 0 := by scalar_tac
      step*
      rw [ite_eq_right hne, lo_post, Nat.shiftRight_eq_div_pow, i3_post, i4_post,
        getElem!_pos w.val (i.val + 1) (by scalar_tac)]
      simp only [i2_post]
  · intro lo hlo
    step*
    rw [r_post, Nat.shiftRight_eq_div_pow, i2_post, UScalar.val_or, hi_post, hlo, i3_post, i1_post,
      Nat.shiftLeft_eq, ← i_post, ← sh_post, getElem!_pos w.val i.val (by scalar_tac)]
    simp only [U64.size, U64.numBits, UScalarTy.U64_numBits_eq]

/-- `bits` on the words of a digest reads the digest bits. -/
theorem bits_digest_spec (d : Array U8 32#usize) (c : Array U64 5#usize)
    (hc : ∀ k < 5, (c.val[k]!).val = bitsAt (digest40 d) (64 * k) 64) (off n : Usize) (hn1 : 1 ≤ n.val)
    (hn : n.val ≤ 64) (hoff : off.val + n.val ≤ 256) :
    slh_dsa_fv.bits c off n ⦃ r => r.val = bitsAt (slh_dsa_fv.toBytes d.val) off.val n.val ⦄ := by
  apply spec_mono (bits_spec c off n (by omega) hn1 hn)
  intro r hr
  have hD : (digest40 d).length = 40 := by simp [digest40, toBytes_length]
  rw [hr, hc _ (by omega), hc _ (by omega), show 64 * (off.val / 64 + 1) = 64 * (off.val / 64) + 64 by ring,
    window_eq (digest40 d) (off.val / 64) (off.val % 64) (Nat.mod_lt _ (by omega)) (by rw [hD]; omega),
    Nat.div_add_mod, window_top _ _ _ hn (by rw [hD]; omega), digest40,
    bitsAt_append_zeros _ _ _ _ (by rw [toBytes_length]; omega)]

/-- `words` then `bits` never panic and read the `n` digest bits at bit `off`, most significant first:
`Fv.bitsAt` (SPEC step 1, the indices `x_i` and `idx`, the zero bits and the WOTS+C digits). -/
theorem words_bits_refines (d : Array U8 32#usize) (off n : Usize) (hn1 : 1 ≤ n.val) (hn : n.val ≤ 64)
    (hoff : off.val + n.val ≤ 256) :
    (do let w ← slh_dsa_fv.words d; slh_dsa_fv.bits w off n) ⦃ r =>
      r.val = bitsAt (slh_dsa_fv.toBytes d.val) off.val n.val ⦄ :=
  spec_bind (words_spec d) fun w hw => bits_digest_spec d w hw off n hn1 hn hoff

/-- The sum of the first `i` digits of `lgw` bits of `D`. -/
def digitSum (D : Fv.Bytes) (lgw i : Nat) : Nat := ((List.range i).map fun k => bitsAt D (k * lgw) lgw).sum

theorem digitSum_succ (D : Fv.Bytes) (lgw i : Nat) :
    digitSum D lgw (i + 1) = digitSum D lgw i + bitsAt D (i * lgw) lgw := by
  simp [digitSum, List.range_succ]

theorem digitSum_le (D : Fv.Bytes) (lgw : Nat) : ∀ i, digitSum D lgw i ≤ i * (2 ^ lgw - 1)
  | 0 => by simp [digitSum]
  | i + 1 => by
    have ih := digitSum_le D lgw i
    have := bitsAt_lt D (i * lgw) lgw
    rw [digitSum_succ, Nat.succ_mul]
    omega

/-- The spec's step count `Σ (w − 1 − c_i)` of the raw digits is `l·(w − 1)` minus their sum. -/
theorem steps_rawDigits (p : Params) (D : Fv.Bytes) :
    steps p (rawDigits p D) = p.l * (2 ^ p.lgw - 1) - digitSum D p.lgw p.l := by
  unfold steps rawDigits Params.w
  generalize p.l = l
  induction l with
  | zero => simp [digitSum]
  | succ l ih =>
    have hle := digitSum_le D p.lgw l
    have := bitsAt_lt D (l * p.lgw) p.lgw
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih, digitSum_succ, Nat.succ_mul]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

theorem wots_sum_loop1_spec (d : Array U8 32#usize) (c : Array U64 5#usize)
    (hc : ∀ k < 5, (c.val[k]!).val = bitsAt (digest40 d) (64 * k) 64) (l lgw : Usize) (hlgw1 : 1 ≤ lgw.val)
    (hlgw : lgw.val ≤ 8) (hl : l.val * lgw.val ≤ 256) (s : U64) (i : Usize) (hi : i.val ≤ l.val)
    (hs : s.val = digitSum (slh_dsa_fv.toBytes d.val) lgw.val i.val) :
    slh_dsa_fv.wots_sum_loop1 c l lgw s i ⦃ r => r.val = digitSum (slh_dsa_fv.toBytes d.val) lgw.val l.val ⦄ := by
  unfold slh_dsa_fv.wots_sum_loop1
  apply loop.spec_decr_nat (fun (p : U64 × Usize) => l.val - p.2.val)
    (fun p => p.2.val ≤ l.val ∧ p.1.val = digitSum (slh_dsa_fv.toBytes d.val) lgw.val p.2.val)
  · rintro ⟨s1, j⟩ ⟨hj, hs1⟩
    simp only at hj hs1
    unfold slh_dsa_fv.wots_sum_loop1.body
    have hle := digitSum_le (slh_dsa_fv.toBytes d.val) lgw.val j.val
    have hP : 2 ^ lgw.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hlgw
    have hl256 : l.val ≤ 256 := by have := Nat.mul_le_mul_left l.val hlgw1; omega
    have hjm : j.val * lgw.val ≤ 256 := le_trans (Nat.mul_le_mul_right _ hj) hl
    have hsb : s1.val ≤ 256 * 255 := by
      rw [hs1]; exact le_trans hle (Nat.mul_le_mul (by omega) (by omega))
    have hb := fun o => bitsAt_lt (slh_dsa_fv.toBytes d.val) o lgw.val
    step*
    · have hj1 : (j.val + 1) * lgw.val ≤ 256 := le_trans (Nat.mul_le_mul_right _ (by scalar_tac)) hl
      rw [Nat.succ_mul] at hj1
      apply spec_bind (bits_digest_spec d c hc i1 lgw hlgw1 (by omega) (by rw [i1_post]; omega))
      intro i2 hi2
      step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [s1_post, i3_post, digitSum_succ, hs1, hi2, i1_post]
  · exact ⟨hi, hs⟩

theorem shl_one_u64_spec (a : Usize) (ha : a.val ≤ 8) :
    (1#u64 <<< a) ⦃ r => r.val = 2 ^ a.val ∧ 1 ≤ r.val ∧ r.val ≤ 256 ⦄ := by
  have h1 : 2 ^ a.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) ha
  have h2 := Nat.one_le_two_pow (n := a.val)
  step*
  rw [Nat.shiftLeft_eq, Nat.one_mul,
    Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.U64_numBits_eq]; omega)] at r_post
  omega

attribute [local step] shl_one_u64_spec

/-- For digits whose width does not divide 64 (`lgw = 3`, `5`, `6`, `7`), `wots_sum` on the words of a
digest never panics and returns `l·(w − 1) − Σ c_i`, the WOTS+C step count of SPEC step 3
(`steps_rawDigits`). -/
theorem wots_sum_refines (d : Array U8 32#usize) (c : Array U64 5#usize)
    (hc : ∀ k < 5, (c.val[k]!).val = bitsAt (digest40 d) (64 * k) 64) (l lgw : Usize) (hlgw1 : 1 ≤ lgw.val)
    (hlgw : lgw.val ≤ 8) (hl : l.val * lgw.val ≤ 256) (h64 : 64 % lgw.val ≠ 0) :
    slh_dsa_fv.wots_sum c l lgw ⦃ r =>
      r.val = l.val * (2 ^ lgw.val - 1) - digitSum (slh_dsa_fv.toBytes d.val) lgw.val l.val ⦄ := by
  unfold slh_dsa_fv.wots_sum
  have hle := digitSum_le (slh_dsa_fv.toBytes d.val) lgw.val l.val
  have hP : 2 ^ lgw.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hlgw
  have hl256 : l.val ≤ 256 := by have := Nat.mul_le_mul_left l.val hlgw1; omega
  have hlw : l.val * (2 ^ lgw.val - 1) ≤ 256 * 255 := Nat.mul_le_mul (by omega) (by omega)
  have hc64 : (UScalar.cast .U64 l).val = l.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (by omega)]
  step*
  apply spec_bind (wots_sum_loop1_spec d c hc l lgw hlgw1 hlgw hl 0#u64 0#usize (by simp) (by simp [digitSum]))
  intro s1 hs1
  have hmul : (UScalar.cast .U64 l).val * w1.val = l.val * (2 ^ lgw.val - 1) := by rw [hc64, w1_post, i_post]
  step*

/-- `words` then `wots_sum`, as the verifier checks a WOTS+C digest, never panic and return the step count
`steps p (rawDigits p c)` that `Fv.digits` compares with `T`, when `lgw` does not divide 64. -/
theorem words_wots_sum_refines (d : Array U8 32#usize) (p : Params) (l lgw : Usize) (hpl : p.l = l.val)
    (hpw : p.lgw = lgw.val) (hlgw1 : 1 ≤ lgw.val) (hlgw : lgw.val ≤ 8) (hl : l.val * lgw.val ≤ 256)
    (h64 : 64 % lgw.val ≠ 0) :
    (do let c ← slh_dsa_fv.words d; slh_dsa_fv.wots_sum c l lgw) ⦃ r =>
      r.val = steps p (rawDigits p (slh_dsa_fv.toBytes d.val)) ⦄ := by
  rw [steps_rawDigits, hpl, hpw]
  exact spec_bind (words_spec d) fun c hc => wots_sum_refines d c hc l lgw hlgw1 hlgw hl h64

end Fv.Refine
