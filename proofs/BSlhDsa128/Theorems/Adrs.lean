import BSlhDsa128.Theorems.Shape

/-! # Addresses

On the domain allowed by the parameter limits, the 12-byte address encoding is injective; the nine
roles (type 4 not used, type 9 for parameter binding) never share an encoding; the nodes of a tree,
addressed by level and `p >> s(t)`, are in the domain, so two different nodes of one tree, at quaternary
or binary levels, never share an address; and the HMAC key blocks of the signer never carry an address
where a scheme hash input carries it. -/

namespace BSlhDsa128
namespace Adrs

theorem encode_eq (a : Adrs) : a.encode =
    be a.fields.1 1 ++ be a.fields.2.1 1 ++ be a.fields.2.2.1 5 ++ be a.fields.2.2.2.1 1 ++
      be a.fields.2.2.2.2 4 := by
  unfold encode; rfl

theorem encode_length (a : Adrs) : a.encode.length = 12 := by
  simp [encode_eq, be_length]

theorem type_le (a : Adrs) : a.type ≤ 9 := by
  cases a <;> simp [type, fields]

theorem type_eq_nine_iff (a : Adrs) : a.type = 9 ↔ a = .params := by
  cases a <;> simp [type, fields]

/-- `ADRS(9)` in hexadecimal: `09 00 00 00 00 00 01 00 00 00 00 00` (SPEC "Parameter binding"). -/
theorem encode_params :
    Adrs.params.encode = [0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00] := by
  decide

theorem fields_inj {a b : Adrs} (h : a.fields = b.fields) : a = b := by
  cases a <;> cases b <;> simp_all [fields]

private theorem pow8 : (256 : Nat) ^ 1 = 2 ^ 8 := by decide
private theorem pow32 : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
private theorem pow40 : (256 : Nat) ^ 5 = 2 ^ 40 := by decide

/-- The encoding is injective on the addresses whose fields fit their bytes. -/
theorem encode_injective {a b : Adrs} (ha : a.Fits) (hb : b.Fits) (h : a.encode = b.encode) : a = b := by
  apply fields_inj
  have ta := type_le a
  have tb := type_le b
  unfold Fits at ha hb
  unfold type at ta tb
  rw [encode_eq, encode_eq] at h
  obtain ⟨h, h5⟩ := List.append_inj h (by simp [be_length])
  obtain ⟨h, h4⟩ := List.append_inj h (by simp [be_length])
  obtain ⟨h, h3⟩ := List.append_inj h (by simp [be_length])
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [be_length])
  rcases hfa : a.fields with ⟨t1, l1, i1, x1, y1⟩
  rcases hfb : b.fields with ⟨t2, l2, i2, x2, y2⟩
  rw [hfa] at ha ta h1 h2 h3 h4 h5
  rw [hfb] at hb tb h1 h2 h3 h4 h5
  simp only at ha hb ta tb h1 h2 h3 h4 h5
  rw [be_inj (by rw [pow8]; omega) (by rw [pow8]; omega) h1,
    be_inj (by rw [pow8]; omega) (by rw [pow8]; omega) h2,
    be_inj (by rw [pow40]; omega) (by rw [pow40]; omega) h3,
    be_inj (by rw [pow8]; omega) (by rw [pow8]; omega) h4,
    be_inj (by rw [pow32]; omega) (by rw [pow32]; omega) h5]

/-- Addresses of different roles never share an encoding: the first byte is the type. -/
theorem encode_ne_of_type_ne {a b : Adrs} (h : a.type ≠ b.type) : a.encode ≠ b.encode := by
  intro he
  apply h
  rw [encode_eq, encode_eq] at he
  obtain ⟨he, -⟩ := List.append_inj he (by simp [be_length])
  obtain ⟨he, -⟩ := List.append_inj he (by simp [be_length])
  obtain ⟨he, -⟩ := List.append_inj he (by simp [be_length])
  obtain ⟨he, -⟩ := List.append_inj he (by simp [be_length])
  have ta := type_le a
  have tb := type_le b
  unfold type at ta tb ⊢
  exact be_inj (by rw [pow8]; omega) (by rw [pow8]; omega) he

private theorem heights_getD_le {p : Params} (hv : p.Valid) {j : Nat} (hj : j < p.d) :
    p.heights.getD j 0 ≤ 32 := by
  unfold Params.d at hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact (hv.heights_le _ (List.getElem_mem hj)).2

private theorem pow_le_40 {p : Params} (hv : p.Valid) (x : Nat) : 2 ^ (p.h - x) ≤ 2 ^ 40 :=
  Nat.pow_le_pow_right (by decide) (by have := hv.h_le; omega)

/-- Valid parameters keep the addresses of their domain within the byte fields. -/
theorem InDomain.fits {p : Params} (hv : p.Valid) {a : Adrs} (ha : a.InDomain p) : a.Fits := by
  have w := hv.w_le
  have d := hv.d_le
  have l := hv.l_le
  have al := hv.a_le
  cases a with
  | wotsHash j g i pos =>
    obtain ⟨h1, h2, h3, h4⟩ := ha
    exact ⟨by omega, Nat.lt_of_lt_of_le h2 (pow_le_40 hv _), by omega, by omega⟩
  | wotsPk j g =>
    obtain ⟨h1, h2⟩ := ha
    exact ⟨by omega, Nat.lt_of_lt_of_le h2 (pow_le_40 hv _), by decide, by decide⟩
  | tree j t lv m =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ha
    have hj := heights_getD_le hv h1
    refine ⟨by omega, Nat.lt_of_lt_of_le h2 (pow_le_40 hv _), by omega, ?_⟩
    exact Nat.lt_of_lt_of_le h5 (Nat.pow_le_pow_right (by decide) (by omega))
  | forsTree g lv m =>
    obtain ⟨h1, h2, h3⟩ := ha
    refine ⟨by decide, Nat.lt_of_lt_of_le h1 (pow_le_40 hv 0), by omega, ?_⟩
    have : p.k * 2 ^ (p.a - shift p.fq lv) ≤ p.k * 2 ^ p.a :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    exact Nat.lt_of_lt_of_le h3 (Nat.le_trans this hv.ka_le)
  | wotsDigest j g =>
    obtain ⟨h1, h2⟩ := ha
    exact ⟨by omega, Nat.lt_of_lt_of_le h2 (pow_le_40 hv _), by decide, by decide⟩
  | msgDigest => exact ⟨by decide, by decide, by decide, by decide⟩
  | wotsPrf j g i =>
    obtain ⟨h1, h2, h3⟩ := ha
    exact ⟨by omega, Nat.lt_of_lt_of_le h2 (pow_le_40 hv _), by omega, by decide⟩
  | forsPrf g m =>
    obtain ⟨h1, h2⟩ := ha
    exact ⟨by decide, Nat.lt_of_lt_of_le h1 (pow_le_40 hv 0), by decide, Nat.lt_of_lt_of_le h2 hv.ka_le⟩
  | params => exact ⟨by decide, by decide, by decide, by decide⟩

/-- For valid parameters, the address encoding is injective on the addresses the parameters can use. -/
theorem encode_injective_on_domain {p : Params} (hv : p.valid = true) {a b : Adrs}
    (ha : a.InDomain p) (hb : b.InDomain p) (h : a.encode = b.encode) : a = b :=
  have hv := (Params.valid_iff p).mp hv
  encode_injective (ha.fits hv) (hb.fits hv) h

/-- The node at level `t` above leaf `pos` of tree `tr` of layer `j` (index `pos >> s(t)`) is in the
domain. -/
theorem tree_node_inDomain {p : Params} {j tr t pos : Nat} (hj : j < p.d)
    (htr : tr < 2 ^ (p.h - (p.heights.take (j + 1)).sum)) (ht1 : 1 ≤ t)
    (ht : t ≤ p.heights.getD j 0 - p.quats.getD j 0) (hq : 2 * p.quats.getD j 0 ≤ p.heights.getD j 0)
    (hpos : pos < 2 ^ p.heights.getD j 0) :
    (Adrs.tree j tr t (pos / 2 ^ shift (p.quats.getD j 0) t)).InDomain p :=
  ⟨hj, htr, ht1, ht, ancestor_lt _ _ _ _ hq ht hpos⟩

/-- The node at level `t` above leaf `x` of FORS tree `i` of instance `g` (index `(i·2^a + x) >> s(t)`)
is in the domain. -/
theorem fors_node_inDomain {p : Params} (hv : p.Valid) {g t i x : Nat} (hg : g < 2 ^ p.h)
    (ht : t ≤ p.a - p.fq) (hi : i < p.k) (hx : x < 2 ^ p.a) :
    (Adrs.forsTree g t ((i * 2 ^ p.a + x) / 2 ^ shift p.fq t)).InDomain p :=
  ⟨hg, ht, fors_ancestor_lt _ _ _ _ _ _ (by have := hv.fq_lt; omega) ht hi hx⟩

/-- Two nodes of one hypertree tree, at levels `t1`, `t2` above leaves `pos1`, `pos2` (quaternary or
binary levels alike), have the same address only if they are the same node: same level and same index
`pos >> s(t)`. -/
theorem tree_nodes_distinct {p : Params} (hv : p.valid = true) {j tr t1 t2 pos1 pos2 : Nat} (hj : j < p.d)
    (htr : tr < 2 ^ (p.h - (p.heights.take (j + 1)).sum)) (h1 : 1 ≤ t1) (h2 : 1 ≤ t2)
    (ht1 : t1 ≤ p.heights.getD j 0 - p.quats.getD j 0) (ht2 : t2 ≤ p.heights.getD j 0 - p.quats.getD j 0)
    (hq : 2 * p.quats.getD j 0 ≤ p.heights.getD j 0)
    (hp1 : pos1 < 2 ^ p.heights.getD j 0) (hp2 : pos2 < 2 ^ p.heights.getD j 0)
    (h : (Adrs.tree j tr t1 (pos1 / 2 ^ shift (p.quats.getD j 0) t1)).encode =
      (Adrs.tree j tr t2 (pos2 / 2 ^ shift (p.quats.getD j 0) t2)).encode) :
    t1 = t2 ∧ pos1 / 2 ^ shift (p.quats.getD j 0) t1 = pos2 / 2 ^ shift (p.quats.getD j 0) t2 := by
  have e := encode_injective_on_domain hv (tree_node_inDomain hj htr h1 ht1 hq hp1)
    (tree_node_inDomain hj htr h2 ht2 hq hp2) h
  simp only [Adrs.tree.injEq] at e
  exact ⟨e.2.2.1, e.2.2.2⟩

/-- Two nodes of the FORS trees of one instance, at levels `t1`, `t2` above leaf `x1` of tree `i1` and
leaf `x2` of tree `i2`, have the same address only if they are the same node. -/
theorem fors_nodes_distinct {p : Params} (hv : p.valid = true) {g t1 t2 i1 i2 x1 x2 : Nat}
    (hg : g < 2 ^ p.h) (ht1 : t1 ≤ p.a - p.fq) (ht2 : t2 ≤ p.a - p.fq) (hi1 : i1 < p.k) (hi2 : i2 < p.k)
    (hx1 : x1 < 2 ^ p.a) (hx2 : x2 < 2 ^ p.a)
    (h : (Adrs.forsTree g t1 ((i1 * 2 ^ p.a + x1) / 2 ^ shift p.fq t1)).encode =
      (Adrs.forsTree g t2 ((i2 * 2 ^ p.a + x2) / 2 ^ shift p.fq t2)).encode) :
    t1 = t2 ∧ (i1 * 2 ^ p.a + x1) / 2 ^ shift p.fq t1 = (i2 * 2 ^ p.a + x2) / 2 ^ shift p.fq t2 := by
  have hv' := (Params.valid_iff p).mp hv
  have e := encode_injective_on_domain hv (fors_node_inDomain hv' hg ht1 hi1 hx1)
    (fors_node_inDomain hv' hg ht2 hi2 hx2) h
  simp only [Adrs.forsTree.injEq] at e
  exact ⟨e.2.1, e.2.2⟩

end Adrs

private theorem hmac_window (pad : UInt8) (key : Bytes) (hk : key.length = 16) :
    slice (hmacBlock pad key) 16 12 = List.replicate 12 pad := by
  unfold slice hmacBlock
  rw [hk, List.map_append, List.drop_left' (by simp [hk]), List.map_replicate, List.take_replicate]
  simp

/-- Bytes 16 to 27 of an HMAC key block (with the HMAC-SHA-256 pads 0x36 and 0x5c and a 16-byte key) are
never the encoding of an address. -/
theorem hmacBlock_not_adrs (pad : UInt8) (hpad : pad = 0x36 ∨ pad = 0x5c) (key : Bytes)
    (hk : key.length = 16) (a : Adrs) : slice (hmacBlock pad key) 16 12 ≠ a.encode := by
  rw [hmac_window pad key hk, Adrs.encode_eq]
  intro h
  have h0 := congrArg List.head? h
  have ht := Adrs.type_le a
  unfold Adrs.type at ht
  simp only [be, List.nil_append, List.cons_append, List.head?_cons,
    List.replicate_succ, Option.some.injEq] at h0
  have key : ∀ t, t ≤ 9 → (0x36 : UInt8) ≠ UInt8.ofNat (t % 256) ∧ (0x5c : UInt8) ≠ UInt8.ofNat (t % 256) := by
    decide
  rcases hpad with rfl | rfl
  · exact (key _ ht).1 h0
  · exact (key _ ht).2 h0

/-- No hash input of the scheme (`seed ∥ ADRS ∥ payload`) is an HMAC-SHA-256 input with a 16-byte key. -/
theorem tweakInput_ne_hmac (seed : Bytes) (hs : seed.length = 16) (a : Adrs) (payload : Bytes)
    (pad : UInt8) (hpad : pad = 0x36 ∨ pad = 0x5c) (key : Bytes) (hk : key.length = 16) (rest : Bytes) :
    tweakInput seed a payload ≠ hmacBlock pad key ++ rest := by
  intro h
  have h1 : slice (tweakInput seed a payload) 16 12 = a.encode := by
    unfold slice tweakInput
    rw [List.append_assoc, List.drop_left' hs, List.take_left' (Adrs.encode_length a)]
  have hl : (hmacBlock pad key).length = 64 := by simp [hmacBlock, hk]
  have h2 : slice (hmacBlock pad key ++ rest) 16 12 = slice (hmacBlock pad key) 16 12 := by
    unfold slice
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hl])]
  exact hmacBlock_not_adrs pad hpad key hk a (h2 ▸ h ▸ h1)

end BSlhDsa128
