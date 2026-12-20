import BSlhDsa128.Extracted.Funs
import BSlhDsa128.Theorems.Basic
import Aeneas.Data.BitVec

/-! # Refinement: the digest words of the verifier

`words` reads a 32-byte digest as four big-endian 64-bit words followed by a zero word, and `bits` reads
`n` bits of those words from bit `off`, most significant first. `words_bits_refines`: for `1 ≤ n ≤ 64` and
`off + n ≤ 256`, neither panics and together they return `BSlhDsa128.bitsAt` of the digest (SPEC step 1).
`words_wots_sum_refines`: when `lgw` does not divide 64, `wots_sum` returns the WOTS+C step count of
`BSlhDsa128.digits`; `wots_sum_swar_refines` covers the SWAR path of `word_digit_sum`, taken when `lgw` divides 64,
and `wots_sum_all_refines` and `words_wots_sum_all_refines` combine the two for every `1 ≤ lgw ≤ 8`. -/

open Aeneas Aeneas.Std Result WP

namespace BSlhDsa128.Refine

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

theorem leNat_reverse : ∀ l : List (BitVec 8), leNat l.reverse = BSlhDsa128.toNat (l.map UInt8.ofBitVec)
  | [] => rfl
  | b :: l => by
    rw [List.reverse_cons, leNat_append, leNat_reverse l, List.length_reverse, List.map_cons, BSlhDsa128.toNat,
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
    (core.num.U64.from_be_bytes x).val = BSlhDsa128.toNat (b_slh_dsa_128.toBytes x.val) := by
  simp only [core.num.U64.from_be_bytes, UScalar.val, BitVec.fromBEBytes, BitVec.toNat_cast, fromLEBytes_toNat,
    leNat_reverse, List.map_map, b_slh_dsa_128.toBytes]
  rfl

theorem toNat_replicate_zero : ∀ k : Nat, BSlhDsa128.toNat (List.replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, BSlhDsa128.toNat, toNat_replicate_zero k]

/-- `8·m` bits at bit `8·o` are the `m` bytes at byte `o`. -/
theorem toNat_slice (D : BSlhDsa128.Bytes) (o m : Nat) (h : o + m ≤ D.length) :
    BSlhDsa128.toNat (slice D o m) = bitsAt D (8 * o) (8 * m) := by
  have hU := toNat_lt (D.drop (o + m))
  have hS := toNat_lt (slice D o m)
  have hsl : (slice D o m).length = m := by simp [slice]; omega
  have hdl : (D.drop (o + m)).length = D.length - o - m := by simp; omega
  have hsplit : D = D.take o ++ (slice D o m ++ D.drop (o + m)) := by
    rw [slice, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hN : BSlhDsa128.toNat D = BSlhDsa128.toNat (D.take o) * 256 ^ (m + (D.length - o - m)) +
      (BSlhDsa128.toNat (slice D o m) * 256 ^ (D.length - o - m) + BSlhDsa128.toNat (D.drop (o + m))) := by
    conv_lhs => rw [hsplit]
    rw [toNat_append, toNat_append, List.length_append, hsl, hdl]
  rw [hsl] at hS
  rw [hdl] at hU
  unfold bitsAt
  rw [hN, show 8 * D.length - 8 * o - 8 * m = 8 * (D.length - o - m) by omega, Nat.pow_mul, Nat.pow_mul,
    show (2 : Nat) ^ 8 = 256 from rfl, Nat.pow_add,
    show BSlhDsa128.toNat (D.take o) * (256 ^ m * 256 ^ (D.length - o - m)) +
        (BSlhDsa128.toNat (slice D o m) * 256 ^ (D.length - o - m) + BSlhDsa128.toNat (D.drop (o + m))) =
      256 ^ (D.length - o - m) * (BSlhDsa128.toNat (D.take o) * 256 ^ m + BSlhDsa128.toNat (slice D o m)) +
        BSlhDsa128.toNat (D.drop (o + m)) by ring,
    Nat.mul_add_div (show 0 < 256 ^ (D.length - o - m) by positivity), Nat.div_eq_of_lt hU, Nat.add_zero, Nat.mul_comm (BSlhDsa128.toNat (D.take o)),
    Nat.mul_add_mod, Nat.mod_eq_of_lt hS]

/-- Zero bytes appended after the bits read change nothing. -/
theorem bitsAt_append_zeros (d : BSlhDsa128.Bytes) (k off n : Nat) (h : off + n ≤ 8 * d.length) :
    bitsAt (d ++ List.replicate k 0) off n = bitsAt d off n := by
  unfold bitsAt
  rw [toNat_append, toNat_replicate_zero, Nat.add_zero, List.length_append, List.length_replicate,
    show 8 * (d.length + k) - off - n = 8 * k + (8 * d.length - off - n) by omega, Nat.pow_add,
    show (256 : Nat) ^ k = 2 ^ (8 * k) by rw [Nat.pow_mul], Nat.mul_comm (BSlhDsa128.toNat d),
    Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _)]

/-- The 64-bit window at bit `off = 64·i + sh` from the two words that hold it, as `bits` computes it. -/
theorem window_eq (D : BSlhDsa128.Bytes) (i sh : Nat) (hsh : sh < 64) (hD : 64 * i + 128 ≤ 8 * D.length) :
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
theorem window_top (D : BSlhDsa128.Bytes) (off n : Nat) (hn : n ≤ 64) (hD : off + 64 ≤ 8 * D.length) :
    bitsAt D off 64 / 2 ^ (64 - n) = bitsAt D off n := by
  have hX := bitsAt_lt D off 64
  have := bitsAt_window D off 64 (64 - n) n (by omega) hD
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; convert hX using 2; omega))] at this
  rw [this]
  congr 1
  omega

/-- The 40 bytes that `words` encodes: the digest, then 8 zero bytes. -/
def digest40 (d : Array U8 32#usize) : BSlhDsa128.Bytes := b_slh_dsa_128.toBytes d.val ++ List.replicate 8 0

@[local step]
theorem from_be_bytes_spec (x : Array U8 8#usize) :
    lift (core.num.U64.from_be_bytes x) ⦃ y => y.val = BSlhDsa128.toNat (b_slh_dsa_128.toBytes x.val) ⦄ := by
  unfold lift
  simp only [spec_ok]
  exact from_be_bytes_val x

private theorem list8 {α} (l : List α) (h : l.length = 8) :
    l = [l[0], l[1], l[2], l[3], l[4], l[5], l[6], l[7]] := by
  match l, h with
  | [_, _, _, _, _, _, _, _], _ => rfl

theorem toBytes_length (d : Array U8 32#usize) : (b_slh_dsa_128.toBytes d.val).length = 32 := by
  simp [b_slh_dsa_128.toBytes]

/-- Word `o / 8` of `words`: the 8 bytes from `o`, as 64 bits of `digest40`. -/
theorem word_read (d : Array U8 32#usize) (o : Nat) (h : o + 8 ≤ 32) :
    BSlhDsa128.toNat (b_slh_dsa_128.toBytes ((d.val.drop o).take 8)) = bitsAt (digest40 d) (8 * o) 64 := by
  have hl := toBytes_length d
  rw [show (64 : Nat) = 8 * 8 from rfl, ← toNat_slice (digest40 d) o 8 (by simp [digest40, hl]; omega)]
  congr 1
  simp only [b_slh_dsa_128.toBytes, slice, digest40, List.map_take, List.map_drop] at hl ⊢
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem word4 (d : Array U8 32#usize) : bitsAt (digest40 d) (64 * 4) 64 = 0 := by
  have hl := toBytes_length d
  rw [show 64 * 4 = 8 * 32 from rfl, show (64 : Nat) = 8 * 8 from rfl,
    ← toNat_slice (digest40 d) 32 8 (by simp [digest40, hl])]
  simp [slice, digest40, List.drop_left' hl, BSlhDsa128.toNat]

theorem getElem!_set' {α} [Inhabited α] (l : List α) (i k : Nat) (v : α) (hi : i < l.length) :
    (l.set i v)[k]! = if k = i then v else l[k]! := by
  by_cases h : k = i
  · subst h; simp [hi]
  · simp [h, Ne.symm h]

theorem words_loop_spec (d : Array U8 32#usize) (w : Array U64 5#usize) (i : Usize) (hi : i.val ≤ 4)
    (hw : ∀ k < 5, (w.val[k]!).val = if k < i.val then bitsAt (digest40 d) (64 * k) 64 else 0) :
    b_slh_dsa_128.words_loop d w i ⦃ r => ∀ k < 5, (r.val[k]!).val = bitsAt (digest40 d) (64 * k) 64 ⦄ := by
  unfold b_slh_dsa_128.words_loop
  apply loop.spec_decr_nat (fun (p : Array U64 5#usize × Usize) => 4 - p.2.val)
    (fun p => p.2.val ≤ 4 ∧ ∀ k < 5, (p.1.val[k]!).val = if k < p.2.val then bitsAt (digest40 d) (64 * k) 64 else 0)
  · rintro ⟨w1, j⟩ ⟨hj, hw1⟩
    simp only at hj hw1
    unfold b_slh_dsa_128.words_loop.body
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
    b_slh_dsa_128.words d ⦃ w => ∀ k < 5, (w.val[k]!).val = bitsAt (digest40 d) (64 * k) 64 ⦄ := by
  unfold b_slh_dsa_128.words
  apply words_loop_spec d _ 0#usize (by simp)
  intro k hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with h | h | h | h | h <;> subst h <;> rfl

theorem bits_spec (w : Array U64 5#usize) (off n : Usize) (hoff : off.val < 256) (hn1 : 1 ≤ n.val)
    (hn : n.val ≤ 64) :
    b_slh_dsa_128.bits w off n ⦃ r => r.val =
      ((w.val[off.val / 64]!).val * 2 ^ (off.val % 64) % 2 ^ 64 |||
        if off.val % 64 = 0 then 0 else (w.val[off.val / 64 + 1]!).val / 2 ^ (64 - off.val % 64)) /
          2 ^ (64 - n.val) ⦄ := by
  unfold b_slh_dsa_128.bits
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
    b_slh_dsa_128.bits c off n ⦃ r => r.val = bitsAt (b_slh_dsa_128.toBytes d.val) off.val n.val ⦄ := by
  apply spec_mono (bits_spec c off n (by omega) hn1 hn)
  intro r hr
  have hD : (digest40 d).length = 40 := by simp [digest40]
  rw [hr, hc _ (by omega), hc _ (by omega), show 64 * (off.val / 64 + 1) = 64 * (off.val / 64) + 64 by ring,
    window_eq (digest40 d) (off.val / 64) (off.val % 64) (Nat.mod_lt _ (by omega)) (by rw [hD]; omega),
    Nat.div_add_mod, window_top _ _ _ hn (by rw [hD]; omega), digest40,
    bitsAt_append_zeros _ _ _ _ (by rw [toBytes_length]; omega)]

/-- `words` then `bits` never panic and read the `n` digest bits at bit `off`, most significant first:
`BSlhDsa128.bitsAt` (SPEC step 1, the indices `x_i` and `idx`, the zero bits and the WOTS+C digits). -/
theorem words_bits_refines (d : Array U8 32#usize) (off n : Usize) (hn1 : 1 ≤ n.val) (hn : n.val ≤ 64)
    (hoff : off.val + n.val ≤ 256) :
    (do let w ← b_slh_dsa_128.words d; b_slh_dsa_128.bits w off n) ⦃ r =>
      r.val = bitsAt (b_slh_dsa_128.toBytes d.val) off.val n.val ⦄ :=
  spec_bind (words_spec d) fun w hw => bits_digest_spec d w hw off n hn1 hn hoff

/-- The sum of the first `i` digits of `lgw` bits of `D`. -/
def digitSum (D : BSlhDsa128.Bytes) (lgw i : Nat) : Nat := ((List.range i).map fun k => bitsAt D (k * lgw) lgw).sum

theorem digitSum_succ (D : BSlhDsa128.Bytes) (lgw i : Nat) :
    digitSum D lgw (i + 1) = digitSum D lgw i + bitsAt D (i * lgw) lgw := by
  simp [digitSum, List.range_succ]

theorem digitSum_le (D : BSlhDsa128.Bytes) (lgw : Nat) : ∀ i, digitSum D lgw i ≤ i * (2 ^ lgw - 1)
  | 0 => by simp [digitSum]
  | i + 1 => by
    have ih := digitSum_le D lgw i
    have := bitsAt_lt D (i * lgw) lgw
    rw [digitSum_succ, Nat.succ_mul]
    omega

/-- The spec's step count `Σ (w − 1 − c_i)` of the raw digits is `l·(w − 1)` minus their sum. -/
theorem steps_rawDigits (p : Params) (D : BSlhDsa128.Bytes) :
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
    (hs : s.val = digitSum (b_slh_dsa_128.toBytes d.val) lgw.val i.val) :
    b_slh_dsa_128.wots_sum_loop1 c l lgw s i ⦃ r => r.val = digitSum (b_slh_dsa_128.toBytes d.val) lgw.val l.val ⦄ := by
  unfold b_slh_dsa_128.wots_sum_loop1
  apply loop.spec_decr_nat (fun (p : U64 × Usize) => l.val - p.2.val)
    (fun p => p.2.val ≤ l.val ∧ p.1.val = digitSum (b_slh_dsa_128.toBytes d.val) lgw.val p.2.val)
  · rintro ⟨s1, j⟩ ⟨hj, hs1⟩
    simp only at hj hs1
    unfold b_slh_dsa_128.wots_sum_loop1.body
    have hle := digitSum_le (b_slh_dsa_128.toBytes d.val) lgw.val j.val
    have hP : 2 ^ lgw.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hlgw
    have hl256 : l.val ≤ 256 := by have := Nat.mul_le_mul_left l.val hlgw1; omega
    have hjm : j.val * lgw.val ≤ 256 := le_trans (Nat.mul_le_mul_right _ hj) hl
    have hsb : s1.val ≤ 256 * 255 := by
      rw [hs1]; exact le_trans hle (Nat.mul_le_mul (by omega) (by omega))
    have hb := fun o => bitsAt_lt (b_slh_dsa_128.toBytes d.val) o lgw.val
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
    b_slh_dsa_128.wots_sum c l lgw ⦃ r =>
      r.val = l.val * (2 ^ lgw.val - 1) - digitSum (b_slh_dsa_128.toBytes d.val) lgw.val l.val ⦄ := by
  unfold b_slh_dsa_128.wots_sum
  have hle := digitSum_le (b_slh_dsa_128.toBytes d.val) lgw.val l.val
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
`steps p (rawDigits p c)` that `BSlhDsa128.digits` compares with `T`, when `lgw` does not divide 64. -/
theorem words_wots_sum_refines (d : Array U8 32#usize) (p : Params) (l lgw : Usize) (hpl : p.l = l.val)
    (hpw : p.lgw = lgw.val) (hlgw1 : 1 ≤ lgw.val) (hlgw : lgw.val ≤ 8) (hl : l.val * lgw.val ≤ 256)
    (h64 : 64 % lgw.val ≠ 0) :
    (do let c ← b_slh_dsa_128.words d; b_slh_dsa_128.wots_sum c l lgw) ⦃ r =>
      r.val = steps p (rawDigits p (b_slh_dsa_128.toBytes d.val)) ⦄ := by
  rw [steps_rawDigits, hpl, hpw]
  exact spec_bind (words_spec d) fun c hc => wots_sum_refines d c hc l lgw hlgw1 hlgw hl h64

/-! ### SWAR digit sum (`lane_mask`, `word_digit_sum`, and `wots_sum` for all `1 ≤ lgw ≤ 8`) -/

/-- The low `b` bits of each of `n` consecutive `2b`-bit lanes. -/
def maskRec (b : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (2 ^ b - 1) + 2 ^ (2 * b) * maskRec b n

/-- Sum of the `m` least-significant `b`-bit lanes of `x`. -/
def sumLanes (x b : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => x % 2 ^ b + sumLanes (x / 2 ^ b) b m

private theorem testBit_two_pow_sub_one' (b i : Nat) :
    (2 ^ b - 1).testBit i = decide (i < b) := by
  by_cases hi : i < b
  · rw [decide_eq_true hi]
    have h1 : (2 ^ b - 1) / 2 ^ i = 2 ^ (b - i) - 1 := by
      have hsub : 2 ^ b = 2 ^ i * 2 ^ (b - i) := by rw [← Nat.pow_add]; congr 1; omega
      have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
      have hge : 1 ≤ 2 ^ (b - i) := Nat.one_le_two_pow
      have hmul : 2 ^ i * 2 ^ (b - i) = 2 ^ i * (2 ^ (b - i) - 1) + 2 ^ i := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (by omega))]
      have hrew : 2 ^ b - 1 = 2 ^ i * (2 ^ (b - i) - 1) + (2 ^ i - 1) := by omega
      rw [hrew, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, h1]
    have h2 : 2 ∣ 2 ^ (b - i) := by
      have : b - i = (b - i - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    have h3 : 1 ≤ 2 ^ (b - i) := Nat.one_le_two_pow
    have hodd : (2 ^ (b - i) - 1) % 2 = 1 := by omega
    rw [Nat.land_comm, Nat.and_one_is_mod, hodd]; rfl
  · rw [decide_eq_false hi]
    have hlt : 2 ^ b - 1 < 2 ^ i := by
      have h1 : 2 ^ b ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
      omega
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
    rfl

theorem testBit_maskRec (b n i : Nat) (hb : 1 ≤ b) :
    (maskRec b n).testBit i = (decide (i / (2 * b) < n) && decide (i % (2 * b) < b)) := by
  induction n generalizing i with
  | zero => simp [maskRec]
  | succ n ih =>
    rw [maskRec]
    have hlt : 2 ^ b - 1 < 2 ^ (2 * b) := by
      have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
      have h2 : 2 ^ b ≤ 2 ^ (2 * b) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [Nat.add_comm, Nat.two_pow_add_eq_or_of_lt hlt, Nat.testBit_or]
    by_cases hi : i < 2 * b
    · have hq : i / (2 * b) = 0 := Nat.div_eq_of_lt hi
      have hr : i % (2 * b) = i := Nat.mod_eq_of_lt hi
      have hhi : (2 ^ (2 * b) * maskRec b n).testBit i = false := by
        rw [Nat.mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        simp [show ¬ 2 * b ≤ i by omega]
      rw [hhi, Bool.false_or, hq, hr, testBit_two_pow_sub_one']
      simp
    · have hq : i / (2 * b) = (i - 2 * b) / (2 * b) + 1 := by
        have hdecomp : i = (i - 2 * b) + 2 * b := by omega
        conv_lhs => rw [hdecomp]
        rw [Nat.add_div_right _ (by omega)]
      have hr : i % (2 * b) = (i - 2 * b) % (2 * b) := by
        have hdecomp : i = (i - 2 * b) + 2 * b := by omega
        conv_lhs => rw [hdecomp]
        rw [Nat.add_mod_right]
      have hlo : (2 ^ b - 1).testBit i = false := by
        rw [testBit_two_pow_sub_one']; simp [show ¬ i < b by omega]
      have hhi : (2 ^ (2 * b) * maskRec b n).testBit i = (maskRec b n).testBit (i - 2 * b) := by
        rw [Nat.mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        simp [show 2 * b ≤ i by omega]
      rw [hlo, Bool.or_false, hhi, ih (i - 2 * b), hq, hr]
      simp

theorem and_maskRec_succ (b n x : Nat) (hb : 1 ≤ b) :
    x &&& maskRec b (n + 1) = x % 2 ^ b + 2 ^ (2 * b) * ((x / 2 ^ (2 * b)) &&& maskRec b n) := by
  have hlt : x % 2 ^ b < 2 ^ (2 * b) := by
    have h1 : x % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
    have h2 : 2 ^ b ≤ 2 ^ (2 * b) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [Nat.add_comm (x % 2 ^ b), Nat.two_pow_add_eq_or_of_lt hlt]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_or, testBit_maskRec b (n + 1) i hb]
  by_cases hi : i < 2 * b
  · have hq : i / (2 * b) = 0 := Nat.div_eq_of_lt hi
    have hr : i % (2 * b) = i := Nat.mod_eq_of_lt hi
    have hhi : (2 ^ (2 * b) * ((x / 2 ^ (2 * b)) &&& maskRec b n)).testBit i = false := by
      rw [Nat.mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      simp [show ¬ 2 * b ≤ i by omega]
    rw [hq, hr, hhi, Bool.false_or, Nat.testBit_mod_two_pow]
    simp [Bool.and_comm]
  · have hq : i / (2 * b) = (i - 2 * b) / (2 * b) + 1 := by
      have hdecomp : i = (i - 2 * b) + 2 * b := by omega
      conv_lhs => rw [hdecomp]
      rw [Nat.add_div_right _ (by omega)]
    have hr : i % (2 * b) = (i - 2 * b) % (2 * b) := by
      have hdecomp : i = (i - 2 * b) + 2 * b := by omega
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mod_right]
    have hlo : (x % 2 ^ b).testBit i = false := by
      rw [Nat.testBit_mod_two_pow]; simp [show ¬ i < b by omega]
    have hhi : (2 ^ (2 * b) * ((x / 2 ^ (2 * b)) &&& maskRec b n)).testBit i =
        ((x / 2 ^ (2 * b)) &&& maskRec b n).testBit (i - 2 * b) := by
      rw [Nat.mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      simp [show 2 * b ≤ i by omega]
    rw [hlo, Bool.or_false, hhi, Nat.testBit_and, Nat.testBit_div_two_pow,
      testBit_maskRec b n (i - 2 * b) hb, hq, hr, show i - 2 * b + 2 * b = i by omega]
    simp

/-- One SWAR lane-doubling step preserves the total digit sum and never carries out of `2·b·n` bits. -/
theorem swar_step (b n x : Nat) (hb : 1 ≤ b) :
    (x &&& maskRec b n) + ((x / 2 ^ b) &&& maskRec b n) < 2 ^ (2 * b * n) ∧
    sumLanes ((x &&& maskRec b n) + ((x / 2 ^ b) &&& maskRec b n)) (2 * b) n =
      sumLanes x b (2 * n) := by
  induction n generalizing x with
  | zero => simp [maskRec, sumLanes]
  | succ n ih =>
    rw [and_maskRec_succ b n x hb, and_maskRec_succ b n (x / 2 ^ b) hb]
    have hdiv : x / 2 ^ b / 2 ^ (2 * b) = x / 2 ^ (2 * b) / 2 ^ b := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [hdiv]
    set y := x / 2 ^ (2 * b)
    set S := (y &&& maskRec b n) + ((y / 2 ^ b) &&& maskRec b n)
    set d0 := x % 2 ^ b
    set d1 := (x / 2 ^ b) % 2 ^ b
    have hsum_eq : (d0 + 2 ^ (2 * b) * (y &&& maskRec b n)) +
        (d1 + 2 ^ (2 * b) * ((y / 2 ^ b) &&& maskRec b n)) =
        (d0 + d1) + 2 ^ (2 * b) * S := by ring
    rw [hsum_eq]
    have hd0 : d0 < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
    have hd1 : d1 < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
    have h2b : 2 ^ b + 2 ^ b ≤ 2 ^ (2 * b) := by
      rw [← Nat.two_mul, ← Nat.pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hd : d0 + d1 < 2 ^ (2 * b) := by omega
    obtain ⟨hS_lt, hS_sum⟩ := ih y
    constructor
    · have hpow : 2 ^ (2 * b * (n + 1)) = 2 ^ (2 * b) * 2 ^ (2 * b * n) := by
        rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
      rw [hpow]
      have : 2 ^ (2 * b) * (S + 1) ≤ 2 ^ (2 * b) * 2 ^ (2 * b * n) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at this
      omega
    · rw [sumLanes, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hd, Nat.zero_add,
        hS_sum, show 2 * (n + 1) = (2 * n) + 1 + 1 by omega]
      simp only [sumLanes]
      have hdiv2 : x / 2 ^ b / 2 ^ b = y := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show b + b = 2 * b by omega]
      rw [hdiv2]
      omega

/-- `lane_mask` never panics and returns `maskRec b (64 / (2 * b))` for every power-of-two lane width `b < 64`. -/
theorem lane_mask_spec (b : Usize) (hb : b.val = 1 ∨ b.val = 2 ∨ b.val = 4 ∨ b.val = 8 ∨ b.val = 16 ∨ b.val = 32) :
    b_slh_dsa_128.lane_mask b ⦃ m => m.val = maskRec b.val (64 / (2 * b.val)) ⦄ := by
  unfold b_slh_dsa_128.lane_mask
  rcases hb with h | h | h | h | h | h <;> rw [h] <;> simp only [spec_ok] <;> decide

/-- `word_digit_sum` never panics and returns the sum of the `64 / lgw` digits of `v`, for every power-of-two
`lgw` dividing 64 (`1, 2, 4, 8, 16, 32`). -/
theorem word_digit_sum_loop_spec (v : U64) (b : Usize)
    (hb : b.val = 1 ∨ b.val = 2 ∨ b.val = 4 ∨ b.val = 8 ∨ b.val = 16 ∨ b.val = 32 ∨ b.val = 64) :
    b_slh_dsa_128.word_digit_sum_loop v b ⦃ r => r.val = sumLanes v.val b.val (64 / b.val) ⦄ := by
  unfold b_slh_dsa_128.word_digit_sum_loop
  apply loop.spec_decr_nat (fun (p : U64 × Usize) => 64 - p.2.val)
    (fun p => (p.2.val = 1 ∨ p.2.val = 2 ∨ p.2.val = 4 ∨ p.2.val = 8 ∨ p.2.val = 16 ∨
        p.2.val = 32 ∨ p.2.val = 64) ∧
      sumLanes p.1.val p.2.val (64 / p.2.val) = sumLanes v.val b.val (64 / b.val))
  · rintro ⟨v0, b0⟩ ⟨hb0, hsum⟩
    simp only at hb0 hsum
    unfold b_slh_dsa_128.word_digit_sum_loop.body
    step*
    · have hlt : b0.val < 64 := by scalar_tac
      have hb0' : b0.val = 1 ∨ b0.val = 2 ∨ b0.val = 4 ∨ b0.val = 8 ∨ b0.val = 16 ∨ b0.val = 32 := by omega
      apply spec_bind (lane_mask_spec b0 hb0')
      intro m hm
      have hdiv_eq : 2 * b0.val * (64 / (2 * b0.val)) = 64 := by
        rcases hb0' with h | h | h | h | h | h <;> rw [h]
      have hdiv2 : 2 * (64 / (2 * b0.val)) = 64 / b0.val := by
        rcases hb0' with h | h | h | h | h | h <;> rw [h]
      have hswar := swar_step b0.val (64 / (2 * b0.val)) v0.val (by omega)
      rw [hdiv_eq, hdiv2] at hswar
      have hU64 : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
      step
      step
      step
      have hi : i.val = v0.val &&& maskRec b0.val (64 / (2 * b0.val)) := by
        rw [i_post, UScalar.val_and, hm]
      have hi2 : i2.val = (v0.val / 2 ^ b0.val) &&& maskRec b0.val (64 / (2 * b0.val)) := by
        rw [i2_post, UScalar.val_and, i1_post, Nat.shiftRight_eq_div_pow, hm]
      have hadd_lt : i.val + i2.val < 2 ^ 64 := by rw [hi, hi2]; exact hswar.1
      step*
      refine ⟨?_, ?_, by scalar_tac⟩
      · scalar_tac
      · rw [v1_post, hi, hi2, b1_post, show b0.val * 2 = 2 * b0.val by ring, hswar.2, hsum]
    · have hb64 : b0.val = 64 := by scalar_tac
      rw [← hsum, hb64, show 64 / 64 = 1 from rfl, sumLanes, sumLanes, Nat.add_zero]
      have hv0 : v0.val < 2 ^ 64 := by
        have := v0.hmax; simpa [U64.size, U64.numBits] using this
      exact (Nat.mod_eq_of_lt hv0).symm
  · exact ⟨hb, rfl⟩

theorem word_digit_sum_spec (v : U64) (lgw : Usize)
    (hlgw : lgw.val = 1 ∨ lgw.val = 2 ∨ lgw.val = 4 ∨ lgw.val = 8 ∨ lgw.val = 16 ∨ lgw.val = 32) :
    b_slh_dsa_128.word_digit_sum v lgw ⦃ r => r.val = sumLanes v.val lgw.val (64 / lgw.val) ⦄ :=
  word_digit_sum_loop_spec v lgw (by omega)

/-- `sumLanes x b m` equals the MSB-first sum of the `m` digits of `b` bits in the low `b·m` bits of `x`. -/
theorem sumLanes_eq_msb (x b m : Nat) :
    sumLanes x b m = ((List.range m).map fun j => x / 2 ^ (b * (m - 1 - j)) % 2 ^ b).sum := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [sumLanes, ih (x / 2 ^ b), List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      Nat.add_sub_cancel, Nat.sub_self, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    rw [Nat.add_comm]
    congr 1
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j < m := List.mem_range.mp hj
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show b + b * (m - 1 - j) = b * (m - j) by
      have : m - j = 1 + (m - 1 - j) := by omega
      rw [this, Nat.mul_add, Nat.mul_one]]

/-- Shifting left by `z` zero lanes does not change the lane sum over `z + r` lanes. -/
theorem sumLanes_mul_pow (q b z r : Nat) :
    sumLanes (q * 2 ^ (b * z)) b (z + r) = sumLanes q b r := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [show z + 1 + r = (z + r) + 1 by omega, sumLanes, Nat.mul_succ, Nat.pow_add, ← Nat.mul_assoc,
      Nat.mul_mod_left, Nat.zero_add, Nat.mul_div_cancel _ (Nat.two_pow_pos b), ih]

theorem digitSum_add (D : BSlhDsa128.Bytes) (lgw a b : Nat) :
    digitSum D lgw (a + b) = digitSum D lgw a +
      ((List.range b).map fun j => bitsAt D ((a + j) * lgw) lgw).sum := by
  induction b with
  | zero => simp [digitSum]
  | succ b ih =>
    rw [← Nat.add_assoc, digitSum_succ, ih, List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]

/-- The `sumLanes` of a full 64-bit digest word `k < 4` is the sum of its `64 / lgw` digits. -/
theorem sumLanes_word (d : Array U8 32#usize) (lgw k : Nat) (hk : k < 4)
    (hlgw : lgw = 1 ∨ lgw = 2 ∨ lgw = 4 ∨ lgw = 8) :
    sumLanes (bitsAt (digest40 d) (64 * k) 64) lgw (64 / lgw) =
      ((List.range (64 / lgw)).map fun j => bitsAt (b_slh_dsa_128.toBytes d.val) ((k * (64 / lgw) + j) * lgw) lgw).sum := by
  have hm : lgw * (64 / lgw) = 64 := by rcases hlgw with rfl | rfl | rfl | rfl <;> rfl
  have hD : (digest40 d).length = 40 := by simp [digest40]
  rw [sumLanes_eq_msb]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj' : j < 64 / lgw := List.mem_range.mp hj
  have h1 : lgw * (64 / lgw - 1 - j) + lgw ≤ 64 := by
    have : (64 / lgw - 1 - j + 1) ≤ 64 / lgw := by omega
    have := Nat.mul_le_mul_left lgw this
    rw [Nat.mul_add, Nat.mul_one, hm] at this; exact this
  have h2 : bitsAt (digest40 d) (64 * k) 64 / 2 ^ (lgw * (64 / lgw - 1 - j)) % 2 ^ lgw =
      bitsAt (digest40 d) (64 * k + 64 - lgw * (64 / lgw - 1 - j) - lgw) lgw :=
    bitsAt_window (digest40 d) (64 * k) 64 (lgw * (64 / lgw - 1 - j)) lgw h1 (by rw [hD]; omega)
  rw [h2]
  have hoff : 64 * k + 64 - lgw * (64 / lgw - 1 - j) - lgw = (k * (64 / lgw) + j) * lgw := by
    have hmul : lgw * (64 / lgw - 1 - j) + lgw + j * lgw = 64 := by
      have : (64 / lgw - 1 - j) + 1 + j = 64 / lgw := by omega
      calc lgw * (64 / lgw - 1 - j) + lgw + j * lgw
          = lgw * ((64 / lgw - 1 - j) + 1 + j) := by ring
        _ = lgw * (64 / lgw) := by rw [this]
        _ = 64 := hm
    have hkm : k * (64 / lgw) * lgw = 64 * k := by
      calc k * (64 / lgw) * lgw = k * (lgw * (64 / lgw)) := by ring
        _ = k * 64 := by rw [hm]
        _ = 64 * k := by ring
    rw [Nat.add_mul, hkm]; omega
  rw [hoff, digest40, bitsAt_append_zeros _ _ _ _ (by rw [b_slh_dsa_128.toBytes_length]; simp; omega)]

/-- The `sumLanes` of the masked trailing word `(c[full] >>> (64 - rem)) <<< (64 - rem)` is the sum of its
top `rem / lgw` digits. -/
theorem sumLanes_partial_word (d : Array U8 32#usize) (lgw full rem : Nat) (hfull : full < 4)
    (hrem0 : 0 < rem) (hrem64 : rem < 64) (hdvd : rem % lgw = 0)
    (hlgw : lgw = 1 ∨ lgw = 2 ∨ lgw = 4 ∨ lgw = 8) :
    sumLanes (bitsAt (digest40 d) (64 * full) 64 / 2 ^ (64 - rem) * 2 ^ (64 - rem)) lgw (64 / lgw) =
      ((List.range (rem / lgw)).map fun j =>
        bitsAt (b_slh_dsa_128.toBytes d.val) ((full * (64 / lgw) + j) * lgw) lgw).sum := by
  have hm : lgw * (64 / lgw) = 64 := by rcases hlgw with rfl | rfl | rfl | rfl <;> rfl
  have hr : lgw * (rem / lgw) = rem := by
    have := Nat.div_add_mod rem lgw; omega
  have hz : lgw * ((64 - rem) / lgw) = 64 - rem := by
    have h1 : (64 - rem) % lgw = 0 := by
      rcases hlgw with h | h | h | h <;> subst h <;> omega
    have := Nat.div_add_mod (64 - rem) lgw; omega
  have hzr : (64 - rem) / lgw + rem / lgw = 64 / lgw := by
    have hpos : 0 < lgw := by omega
    have hmul : lgw * ((64 - rem) / lgw + rem / lgw) = lgw * (64 / lgw) := by
      rw [Nat.mul_add, hz, hr, hm]; omega
    exact Nat.eq_of_mul_eq_mul_left hpos hmul
  conv_lhs => rw [← hz, ← hzr]
  rw [sumLanes_mul_pow, sumLanes_eq_msb]
  have hD : (digest40 d).length = 40 := by simp [digest40]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj' : j < rem / lgw := List.mem_range.mp hj
  have hsh : (64 - rem) + lgw * (rem / lgw - 1 - j) + lgw ≤ 64 := by
    have : (rem / lgw - 1 - j + 1) ≤ rem / lgw := by omega
    have := Nat.mul_le_mul_left lgw this
    rw [Nat.mul_add, Nat.mul_one, hr] at this; omega
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, hz]
  have h2 := bitsAt_window (digest40 d) (64 * full) 64 ((64 - rem) + lgw * (rem / lgw - 1 - j)) lgw
    hsh (by rw [hD]; omega)
  rw [h2]
  have hoff : 64 * full + 64 - (64 - rem + lgw * (rem / lgw - 1 - j)) - lgw =
      (full * (64 / lgw) + j) * lgw := by
    have hmul : lgw * (rem / lgw - 1 - j) + lgw + j * lgw = rem := by
      have : (rem / lgw - 1 - j) + 1 + j = rem / lgw := by omega
      calc lgw * (rem / lgw - 1 - j) + lgw + j * lgw
          = lgw * ((rem / lgw - 1 - j) + 1 + j) := by ring
        _ = lgw * (rem / lgw) := by rw [this]
        _ = rem := hr
    have hkm : full * (64 / lgw) * lgw = 64 * full := by
      calc full * (64 / lgw) * lgw = full * (lgw * (64 / lgw)) := by ring
        _ = full * 64 := by rw [hm]
        _ = 64 * full := by ring
    rw [Nat.add_mul, hkm]; omega
  rw [hoff, digest40, bitsAt_append_zeros _ _ _ _ (by rw [b_slh_dsa_128.toBytes_length]; simp; omega)]

theorem wots_sum_loop0_spec (d : Array U8 32#usize) (c : Array U64 5#usize)
    (hc : ∀ k < 5, (c.val[k]!).val = bitsAt (digest40 d) (64 * k) 64)
    (lgw full : Usize) (hlgw : lgw.val = 1 ∨ lgw.val = 2 ∨ lgw.val = 4 ∨ lgw.val = 8)
    (hfull : full.val ≤ 4) (s : U64) (i : Usize) (hi : i.val ≤ full.val)
    (hs : s.val = digitSum (b_slh_dsa_128.toBytes d.val) lgw.val (i.val * (64 / lgw.val))) :
    b_slh_dsa_128.wots_sum_loop0 c lgw s full i ⦃ r =>
      r.val = digitSum (b_slh_dsa_128.toBytes d.val) lgw.val (full.val * (64 / lgw.val)) ⦄ := by
  unfold b_slh_dsa_128.wots_sum_loop0
  apply loop.spec_decr_nat (fun (p : U64 × Usize) => full.val - p.2.val)
    (fun p => p.2.val ≤ full.val ∧
      p.1.val = digitSum (b_slh_dsa_128.toBytes d.val) lgw.val (p.2.val * (64 / lgw.val)))
  · rintro ⟨s1, j⟩ ⟨hj, hs1⟩
    simp only at hj hs1
    unfold b_slh_dsa_128.wots_sum_loop0.body
    step*
    · have hj4 : j.val < 4 := by scalar_tac
      have hds_le := digitSum_le (b_slh_dsa_128.toBytes d.val) lgw.val ((j.val + 1) * (64 / lgw.val))
      have hm : (j.val + 1) * (64 / lgw.val) ≤ 256 := by
        rcases hlgw with h | h | h | h <;> rw [h] <;> omega
      have hP : 2 ^ lgw.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
      have htot_le : digitSum (b_slh_dsa_128.toBytes d.val) lgw.val ((j.val + 1) * (64 / lgw.val)) ≤ 256 * 255 :=
        le_trans hds_le (Nat.mul_le_mul hm (by omega))
      apply spec_bind (word_digit_sum_spec i1 lgw (by omega))
      intro i2 hi2
      have hi1_val : i1.val = bitsAt (digest40 d) (64 * j.val) 64 := by
        rw [← hc j.val (by omega), getElem!_pos c.val j.val (by simp; omega), i1_post]
      have hstep_sum : s1.val + i2.val =
          digitSum (b_slh_dsa_128.toBytes d.val) lgw.val ((j.val + 1) * (64 / lgw.val)) := by
        rw [hs1, hi2, hi1_val, sumLanes_word d lgw.val j.val hj4 hlgw,
          show (j.val + 1) * (64 / lgw.val) = j.val * (64 / lgw.val) + 64 / lgw.val by ring,
          digitSum_add]
      have hU64 : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
      step*
  · exact ⟨hi, hs⟩

/-- For digits whose width divides 64 (`lgw = 1, 2, 4, 8`, including the production set `lgw = 4`),
the SWAR path of `wots_sum` never panics and returns `l·(w − 1) − Σ c_i`. -/
theorem wots_sum_swar_refines (d : Array U8 32#usize) (c : Array U64 5#usize)
    (hc : ∀ k < 5, (c.val[k]!).val = bitsAt (digest40 d) (64 * k) 64) (l lgw : Usize) (hlgw1 : 1 ≤ lgw.val)
    (hlgw : lgw.val ≤ 8) (hl : l.val * lgw.val ≤ 256) (h64 : 64 % lgw.val = 0) :
    b_slh_dsa_128.wots_sum c l lgw ⦃ r =>
      r.val = l.val * (2 ^ lgw.val - 1) - digitSum (b_slh_dsa_128.toBytes d.val) lgw.val l.val ⦄ := by
  have hlgw_cases : lgw.val = 1 ∨ lgw.val = 2 ∨ lgw.val = 4 ∨ lgw.val = 8 := by
    have h8 : lgw.val = 1 ∨ lgw.val = 2 ∨ lgw.val = 3 ∨ lgw.val = 4 ∨ lgw.val = 5 ∨ lgw.val = 6 ∨
        lgw.val = 7 ∨ lgw.val = 8 := by omega
    rcases h8 with h | h | h | h | h | h | h | h <;> rw [h] at h64 <;> omega
  have hm : lgw.val * (64 / lgw.val) = 64 := by rcases hlgw_cases with h | h | h | h <;> rw [h]
  have hle := digitSum_le (b_slh_dsa_128.toBytes d.val) lgw.val l.val
  have hP : 2 ^ lgw.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hlgw
  have hl256 : l.val ≤ 256 := by have := Nat.mul_le_mul_left l.val hlgw1; omega
  have hlw : l.val * (2 ^ lgw.val - 1) ≤ 256 * 255 := Nat.mul_le_mul (by omega) (by omega)
  have hc64 : (UScalar.cast .U64 l).val = l.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (by omega)]
  unfold b_slh_dsa_128.wots_sum
  step*
  have hfull4 : full.val ≤ 4 := by scalar_tac
  apply spec_bind (wots_sum_loop0_spec d c hc lgw full hlgw_cases hfull4 0#u64 0#usize (by simp)
    (by simp [digitSum]))
  intro s hs
  refine spec_bind (Pₘ := fun s1 : U64 => s1.val = digitSum (b_slh_dsa_128.toBytes d.val) lgw.val l.val) ?_ ?_
  · split
    · rename_i hrem
      have hrem_pos : 0 < rem.val := by scalar_tac
      have hrem_lt : rem.val < 64 := by scalar_tac
      have hfull_lt : full.val < 4 := by
        have : nb.val = full.val * 64 + rem.val := by
          rw [full_post, rem_post, Nat.mul_comm]; exact (Nat.div_add_mod nb.val 64).symm
        omega
      have hrem_dvd : rem.val % lgw.val = 0 := by
        have : l.val * lgw.val = full.val * 64 + rem.val := by
          rw [← nb_post, full_post, rem_post, Nat.mul_comm]; exact (Nat.div_add_mod nb.val 64).symm
        rcases hlgw_cases with h | h | h | h <;> rw [h] at this ⊢ <;> omega
      have hl_eq : full.val * (64 / lgw.val) + rem.val / lgw.val = l.val := by
        have h1 : lgw.val * (full.val * (64 / lgw.val) + rem.val / lgw.val) = lgw.val * l.val := by
          rw [Nat.mul_add, show lgw.val * (full.val * (64 / lgw.val)) = full.val * (lgw.val * (64 / lgw.val)) by ring,
            hm, show lgw.val * (rem.val / lgw.val) = rem.val by have := Nat.div_add_mod rem.val lgw.val; omega,
            show full.val * 64 + rem.val = nb.val by
              rw [full_post, rem_post, Nat.mul_comm]; exact Nat.div_add_mod nb.val 64, nb_post, Nat.mul_comm]
        exact Nat.eq_of_mul_eq_mul_left (by omega) h1
      step*
      have hi2_val : i2.val = bitsAt (digest40 d) (64 * full.val) 64 := by
        rw [← hc full.val (by omega), getElem!_pos c.val full.val (by simp; omega), i2_post]
      have hi5_val : i5.val = bitsAt (digest40 d) (64 * full.val) 64 / 2 ^ (64 - rem.val) * 2 ^ (64 - rem.val) := by
        have hlt64 : bitsAt (digest40 d) (64 * full.val) 64 / 2 ^ (64 - rem.val) * 2 ^ (64 - rem.val) < 2 ^ 64 := by
          have h1 := Nat.div_mul_le_self (bitsAt (digest40 d) (64 * full.val) 64) (2 ^ (64 - rem.val))
          have h2 := bitsAt_lt (digest40 d) (64 * full.val) 64
          omega
        rw [i5_post, Nat.shiftLeft_eq, i4_post, Nat.shiftRight_eq_div_pow, hi2_val, i3_post,
          show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.mod_eq_of_lt hlt64]
      apply spec_bind (word_digit_sum_spec i5 lgw (by omega))
      intro i6 hi6
      have htot : s.val + i6.val = digitSum (b_slh_dsa_128.toBytes d.val) lgw.val l.val := by
        rw [hs, hi6, hi5_val, sumLanes_partial_word d lgw.val full.val rem.val hfull_lt hrem_pos hrem_lt
          hrem_dvd hlgw_cases, ← digitSum_add, hl_eq]
      have hU64 : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
      step*
    · rename_i hrem
      rw [spec_ok]
      have hrem0 : rem.val = 0 := by scalar_tac
      have hl_eq : full.val * (64 / lgw.val) = l.val := by
        have h1 : lgw.val * (full.val * (64 / lgw.val)) = lgw.val * l.val := by
          rw [show lgw.val * (full.val * (64 / lgw.val)) = full.val * (lgw.val * (64 / lgw.val)) by ring,
            hm, show full.val * 64 = nb.val by
              have := Nat.div_add_mod nb.val 64; rw [← full_post, ← rem_post, hrem0] at this; omega,
            nb_post, Nat.mul_comm]
        exact Nat.eq_of_mul_eq_mul_left (by omega) h1
      rw [hs, hl_eq]
  · intro s1 hs1
    have hmul : (UScalar.cast .U64 l).val * w1.val = l.val * (2 ^ lgw.val - 1) := by rw [hc64, w1_post, i_post]
    step*

/-- `wots_sum` on the words of a digest never panics and returns `l·(w − 1) − Σ c_i` for every valid
`1 ≤ lgw ≤ 8` (both the SWAR path `64 % lgw = 0` and the generic path `64 % lgw ≠ 0`). -/
theorem wots_sum_all_refines (d : Array U8 32#usize) (c : Array U64 5#usize)
    (hc : ∀ k < 5, (c.val[k]!).val = bitsAt (digest40 d) (64 * k) 64) (l lgw : Usize) (hlgw1 : 1 ≤ lgw.val)
    (hlgw : lgw.val ≤ 8) (hl : l.val * lgw.val ≤ 256) :
    b_slh_dsa_128.wots_sum c l lgw ⦃ r =>
      r.val = l.val * (2 ^ lgw.val - 1) - digitSum (b_slh_dsa_128.toBytes d.val) lgw.val l.val ⦄ := by
  by_cases h64 : 64 % lgw.val = 0
  · exact wots_sum_swar_refines d c hc l lgw hlgw1 hlgw hl h64
  · exact wots_sum_refines d c hc l lgw hlgw1 hlgw hl h64

/-- `words` then `wots_sum` never panic and return the specification's WOTS+C step count
`steps p (rawDigits p digest)` for every valid `1 ≤ lgw ≤ 8` (including the production set `lgw = 4`). -/
theorem words_wots_sum_all_refines (d : Array U8 32#usize) (p : Params) (l lgw : Usize) (hpl : p.l = l.val)
    (hpw : p.lgw = lgw.val) (hlgw1 : 1 ≤ lgw.val) (hlgw : lgw.val ≤ 8) (hl : l.val * lgw.val ≤ 256) :
    (do let c ← b_slh_dsa_128.words d; b_slh_dsa_128.wots_sum c l lgw) ⦃ r =>
      r.val = steps p (rawDigits p (b_slh_dsa_128.toBytes d.val)) ⦄ := by
  rw [steps_rawDigits, hpl, hpw]
  exact spec_bind (words_spec d) fun c hc => wots_sum_all_refines d c hc l lgw hlgw1 hlgw hl

end BSlhDsa128.Refine
