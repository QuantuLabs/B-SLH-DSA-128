import BSlhDsa128.Spec.Verify

/-! # Basic facts: byte encodings, bit fields, parameter validity -/

namespace BSlhDsa128

theorem be_length (x n : Nat) : (be x n).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [be, ih]

theorem toNat_append (xs ys : Bytes) : toNat (xs ++ ys) = toNat xs * 256 ^ ys.length + toNat ys := by
  induction xs with
  | nil => simp [toNat]
  | cons b bs ih =>
    simp only [List.cons_append, toNat, ih, List.length_append, Nat.pow_add]
    grind

theorem toNat_be (x n : Nat) : toNat (be x n) = x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [be, toNat, Nat.mod_one]
  | succ n ih =>
    simp only [be, toNat_append, ih, List.length_singleton, Nat.pow_one, toNat, List.length_nil,
      Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    have h8 : (UInt8.ofNat (x % 256)).toNat = x % 256 := by rw [UInt8.toNat_ofNat']; omega
    rw [h8, Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul]
    grind

theorem be_inj {x y n : Nat} (hx : x < 256 ^ n) (hy : y < 256 ^ n) (h : be x n = be y n) : x = y := by
  have := congrArg toNat h
  rwa [toNat_be, toNat_be, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

theorem toNat_lt (xs : Bytes) : toNat xs < 256 ^ xs.length := by
  induction xs with
  | nil => simp [toNat]
  | cons b bs ih =>
    simp only [toNat, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := b.toNat_lt
    have : b.toNat * 256 ^ bs.length + toNat bs < (b.toNat + 1) * 256 ^ bs.length := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le this (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hb)

namespace Traced

theorem pure_bind {α β} (a : α) (f : α → Traced β) : (pure a >>= f) = f a :=
  ext (by simp) (by simp)

theorem bind_pure {α} (x : Traced α) : (x >>= fun a => pure a) = x :=
  ext (by simp) (by simp)

theorem bind_assoc {α β γ} (x : Traced α) (f : α → Traced β) (g : β → Traced γ) :
    (x >>= f >>= g) = (x >>= fun a => f a >>= g) :=
  ext (by simp) (by simp [List.append_assoc])

end Traced

/-- `(X mod 2^m) / 2^e mod 2^g = X / 2^e mod 2^g` when `e + g ≤ m`. -/
theorem mod_div_mod_window (X m e g : Nat) (h : e + g ≤ m) : X % 2 ^ m / 2 ^ e % 2 ^ g = X / 2 ^ e % 2 ^ g := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self X, ← Nat.pow_add,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)]

/-- A window of a bit field is the bit field of the window. -/
theorem bitsAt_window (d : Bytes) (off n e g : Nat) (h : e + g ≤ n) (hd : off + n ≤ 8 * d.length) :
    bitsAt d off n / 2 ^ e % 2 ^ g = bitsAt d (off + n - e - g) g := by
  unfold bitsAt
  rw [mod_div_mod_window _ _ _ _ h, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 3
  omega

theorem bitsAt_lt (d : Bytes) (off n : Nat) : bitsAt d off n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)

/-- The limits of SPEC "Parameters", by name. -/
structure Params.Valid (p : Params) : Prop where
  d_pos : 1 ≤ p.d
  d_le : p.d ≤ 2
  quats_length : p.quats.length = p.d
  trees_ok : treesOK p.trees = true
  h_le : p.h ≤ 40
  k_pos : 1 ≤ p.k
  k_le : p.k ≤ 16
  a_pos : 1 ≤ p.a
  ka_le : p.k * 2 ^ p.a ≤ 2 ^ 32
  fq_lt : 2 * p.fq + 1 ≤ p.a
  z_le : p.z ≤ 24
  bits_le : p.k * p.a + p.h + p.z ≤ 256
  lgw_pos : 1 ≤ p.lgw
  lgw_le : p.lgw ≤ 8
  l_lgw_ge : 128 ≤ p.l * p.lgw
  l_lgw_le : p.l * p.lgw ≤ 256
  l_le : p.l ≤ 128
  T_pos : 0 < p.T
  T_lt : p.T < p.l * (p.w - 1)

theorem Params.valid_iff (p : Params) : p.valid = true ↔ p.Valid := by
  simp only [Params.valid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
    exact ⟨by omega, by omega, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
  · intro h
    exact ⟨by have := h.d_pos; have := h.d_le; omega, h.quats_length, h.trees_ok, h.h_le, h.k_pos, h.k_le,
      h.a_pos, h.ka_le, h.fq_lt, h.z_le, h.bits_le, h.lgw_pos, h.lgw_le, h.l_lgw_ge, h.l_lgw_le, h.l_le,
      h.T_pos, h.T_lt⟩

theorem Params.Valid.a_le {p : Params} (hv : p.Valid) : p.a ≤ 32 := by
  have : 2 ^ p.a ≤ 2 ^ 32 := Nat.le_trans (Nat.le_mul_of_pos_left _ hv.k_pos) hv.ka_le
  exact (Nat.pow_le_pow_iff_right (by decide)).mp this

theorem Params.Valid.w_le {p : Params} (hv : p.Valid) : p.w ≤ 256 := by
  have := Nat.pow_le_pow_right (by decide : 2 > 0) hv.lgw_le
  simpa [Params.w] using this

theorem Params.Valid.w_pos {p : Params} (_ : p.Valid) : 1 ≤ p.w := Nat.one_le_two_pow

/-! ## Trees of the layers -/

theorem treesOK_mem : ∀ {ts : List (Nat × Nat)}, treesOK ts = true →
    ∀ t ∈ ts, 1 ≤ t.1 ∧ t.1 ≤ 32 ∧ 2 * t.2 ≤ t.1
  | [], _, _, ht => by simp at ht
  | [(h, q)], hok, t, ht => by
    simp only [treesOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨hok.1.1, hok.1.2, hok.2⟩
  | (h, q) :: u :: us, hok, t, ht => by
    simp only [treesOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨hok.1.1.1, hok.1.1.2, by omega⟩
    · exact treesOK_mem hok.2 t ht

/-- Below the top layer, the top level of a tree is binary: `2·q_j + 1 ≤ h_j`. -/
theorem treesOK_cons {h q : Nat} {u : Nat × Nat} {us : List (Nat × Nat)}
    (hok : treesOK ((h, q) :: u :: us) = true) : 2 * q + 1 ≤ h ∧ treesOK (u :: us) = true := by
  simp only [treesOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact ⟨hok.1.2, hok.2⟩

theorem treesOK_tail {t : Nat × Nat} {ts : List (Nat × Nat)} (hok : treesOK (t :: ts) = true) :
    treesOK ts = true := by
  cases ts with
  | nil => rfl
  | cons u us =>
    obtain ⟨h, q⟩ := t
    exact (treesOK_cons hok).2

theorem Params.trees_length (p : Params) (hq : p.quats.length = p.d) : p.trees.length = p.d := by
  simp [Params.trees, List.length_zip, hq, Params.d]

theorem Params.trees_map_fst (p : Params) (hq : p.quats.length = p.d) : p.trees.map Prod.fst = p.heights := by
  simp only [Params.trees]
  rw [List.map_fst_zip]
  simp [hq, Params.d]

theorem Params.Valid.trees_length {p : Params} (hv : p.Valid) : p.trees.length = p.d :=
  p.trees_length hv.quats_length

theorem Params.Valid.heights_le {p : Params} (hv : p.Valid) : ∀ hj ∈ p.heights, 1 ≤ hj ∧ hj ≤ 32 := by
  intro hj hm
  rw [← p.trees_map_fst hv.quats_length] at hm
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
  have := treesOK_mem hv.trees_ok t ht
  exact ⟨this.1, this.2.1⟩

/-! ## Bits -/

theorem testBit_toNat (d : Bytes) : ∀ i, i < 8 * d.length →
    (toNat d).testBit (8 * d.length - 1 - i) = (d.getD (i / 8) 0).toNat.testBit (7 - i % 8) := by
  induction d with
  | nil => intro i h; simp at h
  | cons b bs ih =>
    intro i hi
    have hpow : (256 : Nat) ^ bs.length = 2 ^ (8 * bs.length) := by rw [Nat.pow_mul]
    have hlt : toNat bs < 2 ^ (8 * bs.length) := hpow ▸ toNat_lt bs
    simp only [List.length_cons] at hi ⊢
    rw [toNat, hpow, Nat.mul_comm b.toNat, Nat.testBit_two_pow_mul_add _ hlt]
    by_cases h8 : i < 8
    · rw [ite_eq_right (by omega)]
      have : i / 8 = 0 := by omega
      rw [this, List.getD_cons_zero]
      congr 1
      omega
    · rw [ite_eq_left (by omega)]
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 8 := ⟨i - 8, by omega⟩
      have e1 : (i' + 8) / 8 = i' / 8 + 1 := by omega
      have e2 : (i' + 8) % 8 = i' % 8 := by omega
      rw [e1, e2, List.getD_cons_succ, ← ih i' (by omega)]
      congr 1
      omega

/-- Bit `i` of `d`, read byte by byte, is bit `i` of its big-endian value. -/
theorem bit_eq (d : Bytes) (i : Nat) (h : i < 8 * d.length) :
    bit d i = toNat d / 2 ^ (8 * d.length - 1 - i) % 2 := by
  rw [bit, ← Nat.toNat_testBit, ← Nat.toNat_testBit, testBit_toNat d i h]

/-- A bit field is the number its bits spell, most significant bit first. -/
theorem bitsAt_eq_ofBits (d : Bytes) : ∀ (n off : Nat), off + n ≤ 8 * d.length →
    bitsAt d off n = ofBits ((List.range' off n).map (bit d))
  | 0, off, _ => by simp [bitsAt, ofBits, Nat.mod_one]
  | n + 1, off, h => by
    rw [List.range'_succ, List.map_cons, ofBits, ← bitsAt_eq_ofBits d n (off + 1) (by omega), List.length_map,
      List.length_range', bit_eq d off (by omega)]
    unfold bitsAt
    rw [Nat.mod_pow_succ, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have e1 : 8 * d.length - off - (n + 1) + n = 8 * d.length - 1 - off := by omega
    have e2 : 8 * d.length - (off + 1) - n = 8 * d.length - off - (n + 1) := by omega
    rw [e1, e2, Nat.mul_comm (2 ^ n)]
    exact Nat.add_comm _ _

theorem ofBits_eq_zero_iff : ∀ bs : List Nat, ofBits bs = 0 ↔ ∀ b ∈ bs, b = 0
  | [] => by simp [ofBits]
  | b :: bs => by simp [ofBits, ofBits_eq_zero_iff bs, Nat.mul_eq_zero]

end BSlhDsa128
