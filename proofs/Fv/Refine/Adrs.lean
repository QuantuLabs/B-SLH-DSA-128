import Fv.Extracted.Funs
import Fv.Spec.Layout
import Fv.Theorems.Basic
import Aeneas.Data.BitVec

/-! # Refinement: the address writers of the verifier

`hash::set_adrs`, `set_b7` and `set_b8` write the 12 bytes of `ADRS` after the 16-byte seed of a buffer of at
least 28 bytes (shorter buffers make them panic) and leave every other byte as it was. Together, in the order
the verifier calls them, they write `Adrs.encode` (SPEC "Addresses"); `toBytes_u32` and `toBytes_u64` relate
the extracted big-endian conversions to `be`. -/

open Aeneas Aeneas.Std Result WP

namespace Fv.Refine

theorem be_range (x n : Nat) :
    be x n = (List.range n).map fun i => UInt8.ofNat (x / 256 ^ (n - 1 - i) % 256) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [be, ih, List.range_succ, List.map_append]
    congr 1
    · apply List.map_congr_left
      intro i hi
      have hi : i < n := List.mem_range.mp hi
      rw [Nat.div_div_eq_div_mul, show n + 1 - 1 - i = (n - 1 - i) + 1 by omega, Nat.pow_succ']
    · simp

theorem toBEBytes_be (n : Nat) (v : BitVec (8 * n)) :
    v.toBEBytes.map UInt8.ofBitVec = be v.toNat n := by
  have hl : v.toLEBytes.length = n := by rw [BitVec.toLEBytes_length]; omega
  rw [be_range]
  apply List.ext_getElem
  · simp [BitVec.toBEBytes, hl]
  · intro i hi hj
    have H : i < n := by simpa using hj
    simp only [BitVec.toBEBytes, List.getElem_map, List.getElem_reverse, hl, List.getElem_range]
    apply congrArg UInt8.ofBitVec
    apply BitVec.eq_of_getElem_eq
    intro j hj
    rw [BitVec.getElem_toLEBytes_eq_getElem]
    · change v.toNat.testBit (8 * (n - 1 - i) + j) = ((v.toNat / 256 ^ (n - 1 - i) % 256) % 2 ^ 8).testBit j
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
      simp only [Nat.testBit_mod_two_pow, decide_eq_true_eq.mpr hj, Bool.true_and, Nat.testBit_div_two_pow]
      congr 1
      omega
    · omega

private theorem toBytes_mk (bs : List (BitVec 8)) :
    slh_dsa_fv.toBytes (bs.map (@UScalar.mk .U8)) = bs.map UInt8.ofBitVec := by
  simp only [slh_dsa_fv.toBytes, List.map_map]
  rfl

theorem toBytes_u32 (v : U32) : slh_dsa_fv.toBytes (core.num.U32.to_be_bytes v).val = be v.val 4 := by
  unfold core.num.U32.to_be_bytes
  rw [Array.from_val, toBytes_mk]
  exact toBEBytes_be 4 v.bv

theorem toBytes_u64 (v : U64) : slh_dsa_fv.toBytes (core.num.U64.to_be_bytes v).val = be v.val 8 := by
  unfold core.num.U64.to_be_bytes
  rw [Array.from_val, toBytes_mk]
  exact toBEBytes_be 8 v.bv

private theorem next_byte {α} (p xs : List α) (i : Nat) (b : α) (hp : p.length = i) (room : i < xs.length) :
    (p ++ xs.drop i).set i b = (p ++ [b]) ++ xs.drop (i + 1) := by
  subst hp
  have e : xs.drop p.length = xs[p.length] :: xs.drop (p.length + 1) := List.drop_eq_getElem_cons room
  rw [e, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero, List.append_assoc,
    List.singleton_append]

private theorem list4 {α} (l : List α) (h : l.length = 4) : l = [l[0], l[1], l[2], l[3]] := by
  match l, h with
  | [_, _, _, _], _ => rfl

private theorem list8 {α} (l : List α) (h : l.length = 8) :
    l = [l[0], l[1], l[2], l[3], l[4], l[5], l[6], l[7]] := by
  match l, h with
  | [_, _, _, _, _, _, _, _], _ => rfl

private theorem hN : slh_dsa_fv.hash.N = 16#usize := by unfold slh_dsa_fv.hash.N; rfl

theorem set_b7_spec (buf : Slice U8) (v : U8) (h : 28 ≤ buf.length) :
    slh_dsa_fv.hash.set_b7 buf v ⦃ r => r.val = buf.val.take 23 ++ [v] ++ buf.val.drop 24 ⦄ := by
  unfold slh_dsa_fv.hash.set_b7
  simp only [hN]
  step*
  subst_vars
  simp only [Slice.set_val_eq, i_post]
  have hl : buf.val.length = buf.length := rfl
  conv_lhs => rw [← List.take_append_drop 23 buf.val]
  rw [next_byte _ _ 23 _ (by simp; omega) (by omega)]

theorem set_b8_spec (buf : Slice U8) (v : U32) (h : 28 ≤ buf.length) :
    slh_dsa_fv.hash.set_b8 buf v ⦃ r => r.val = buf.val.take 24 ++ (core.num.U32.to_be_bytes v).val ++
      buf.val.drop 28 ⦄ := by
  unfold slh_dsa_fv.hash.set_b8
  simp only [hN]
  step* by first | scalar_tac | (subst_vars; scalar_tac)
  simp only [r_post, buf3_post, buf2_post, buf1_post, Slice.set_val_eq, i1_post, i3_post, i5_post, i7_post,
    i_post, i2_post, i4_post, i6_post]
  have hl : buf.val.length = buf.length := rfl
  have hb : (↑b : List U8).length = 4 := by simp
  conv_lhs => rw [← List.take_append_drop 24 buf.val]
  rw [next_byte _ _ 24 _ (by simp; omega) (by omega), next_byte _ _ 25 _ (by simp; omega) (by omega),
    next_byte _ _ 26 _ (by simp; omega) (by omega), next_byte _ _ 27 _ (by simp; omega) (by omega)]
  have hv : (core.num.U32.to_be_bytes v).val = b.val := by
    rw [b_post]; unfold core.num.U32.to_be_bytes; rw [Array.from_val]
  conv_rhs => rw [hv, list4 b.val hb]
  simp

theorem set_adrs_spec (buf : Slice U8) (typ layer : U8) (index : U64) (h : 28 ≤ buf.length) :
    slh_dsa_fv.hash.set_adrs buf typ layer index ⦃ r => r.val = buf.val.take 16 ++ [typ, layer] ++
      (core.num.U64.to_be_bytes index).val.drop 3 ++ [0#u8, 0#u8, 0#u8, 0#u8, 0#u8] ++ buf.val.drop 28 ⦄ := by
  unfold slh_dsa_fv.hash.set_adrs
  simp only [hN]
  step* by first | scalar_tac | (subst_vars; scalar_tac)
  have h16 : (16#usize).val = 16 := by simp
  simp only [r_post, buf11_post, buf10_post, buf9_post, buf8_post, buf7_post, buf6_post, buf5_post, buf4_post,
    buf3_post, buf2_post, buf1_post, Slice.set_val_eq, h16, i_post, i2_post, i4_post, i6_post, i8_post, i10_post,
    i11_post, i12_post, i13_post, i14_post, i15_post, i1_post, i3_post, i5_post, i7_post, i9_post]
  have hl : buf.val.length = buf.length := rfl
  have hb : (↑b : List U8).length = 8 := by simp
  conv_lhs => rw [← List.take_append_drop 16 buf.val]
  rw [next_byte _ _ 16 _ (by simp; omega) (by omega), next_byte _ _ 17 _ (by simp; omega) (by omega), next_byte _ _ 18 _ (by simp; omega) (by omega), next_byte _ _ 19 _ (by simp; omega) (by omega), next_byte _ _ 20 _ (by simp; omega) (by omega), next_byte _ _ 21 _ (by simp; omega) (by omega), next_byte _ _ 22 _ (by simp; omega) (by omega), next_byte _ _ 23 _ (by simp; omega) (by omega), next_byte _ _ 24 _ (by simp; omega) (by omega), next_byte _ _ 25 _ (by simp; omega) (by omega), next_byte _ _ 26 _ (by simp; omega) (by omega), next_byte _ _ 27 _ (by simp; omega) (by omega)]
  have hv : (core.num.U64.to_be_bytes index).val = b.val := by
    rw [b_post]; unfold core.num.U64.to_be_bytes; rw [Array.from_val]
  conv_rhs => rw [hv, list8 b.val hb]
  simp

theorem be_add (x m n : Nat) : be x (m + n) = be (x / 256 ^ n) m ++ be x n := by
  induction n generalizing x with
  | zero => simp [be]
  | succ n ih =>
    rw [← Nat.add_assoc, be, ih, be, List.append_assoc, Nat.div_div_eq_div_mul, ← Nat.pow_succ']

theorem be_drop (x m n : Nat) : (be x (m + n)).drop m = be x n := by
  rw [be_add, List.drop_left' (be_length _ _)]

theorem toBytes_one (x : U8) : slh_dsa_fv.toBytes [x] = be x.val 1 := by
  simp only [slh_dsa_fv.toBytes, List.map_cons, List.map_nil, be, List.nil_append]
  congr 1
  apply UInt8.toNat_inj.mp
  have hx : x.val < 256 := x.hmax
  change x.val = x.val % 256 % 256
  omega

private theorem assemble {α} (P S I8 B4 : List α) (t l v z : α) (hP : P.length = 16) (hI : I8.length = 8) :
    ((P ++ [t, l] ++ I8.drop 3 ++ [z, z, z, z, z] ++ S).take 23 ++ [v] ++
        (P ++ [t, l] ++ I8.drop 3 ++ [z, z, z, z, z] ++ S).drop 24).take 24 ++ B4 ++
      ((P ++ [t, l] ++ I8.drop 3 ++ [z, z, z, z, z] ++ S).take 23 ++ [v] ++
        (P ++ [t, l] ++ I8.drop 3 ++ [z, z, z, z, z] ++ S).drop 24).drop 28 =
    P ++ [t, l] ++ I8.drop 3 ++ [v] ++ B4 ++ S := by
  have h3 : (I8.drop 3).length = 5 := by simp [hI]
  simp [List.take_append, List.drop_append, hP, h3, List.take_of_length_le]

/-- The three address writers of the verifier, in the order it calls them, write exactly `ADRS` in bytes
16..28 of the buffer: type, layer, the low 40 bits of the index, byte 7 and bytes 8..12, big-endian. -/
theorem write_adrs_spec (buf : Slice U8) (h : 28 ≤ buf.length) (typ layer b7 : U8) (index : U64) (b8 : U32) :
    (do let r ← slh_dsa_fv.hash.set_adrs buf typ layer index
        let r ← slh_dsa_fv.hash.set_b7 r b7
        slh_dsa_fv.hash.set_b8 r b8) ⦃ r =>
      slh_dsa_fv.toBytes r.val = slh_dsa_fv.toBytes (buf.val.take 16) ++
        (be typ.val 1 ++ be layer.val 1 ++ be index.val 5 ++ be b7.val 1 ++ be b8.val 4) ++
        slh_dsa_fv.toBytes (buf.val.drop 28) ⦄ := by
  have hl : buf.val.length = buf.length := rfl
  have hb : (core.num.U64.to_be_bytes index).val.length = 8 := by simp
  have hb4 : (core.num.U32.to_be_bytes b8).val.length = 4 := by simp
  apply spec_bind (set_adrs_spec buf typ layer index h)
  intro r1 h1
  have hl1 : 28 ≤ r1.length := by
    change 28 ≤ r1.val.length
    rw [h1]; simp; omega
  apply spec_bind (set_b7_spec r1 b7 hl1)
  intro r2 h2
  have hl2 : 28 ≤ r2.length := by
    change 28 ≤ r2.val.length
    rw [h2, h1]; simp; omega
  apply spec_mono (set_b8_spec r2 b8 hl2)
  intro r3 h3
  have hP : (buf.val.take 16).length = 16 := by simp; omega
  rw [h3, h2, h1, assemble _ _ _ _ _ _ _ _ hP hb]
  simp only [slh_dsa_fv.toBytes, List.map_append, List.map_cons, List.map_nil, List.map_drop]
  rw [show (core.num.U64.to_be_bytes index).val.map (fun b => UInt8.ofBitVec b.bv) = be index.val (3 + 5)
    from toBytes_u64 index, be_drop, show (core.num.U32.to_be_bytes b8).val.map (fun b => UInt8.ofBitVec b.bv) =
    be b8.val 4 from toBytes_u32 b8]
  have h1 := toBytes_one typ
  have h2 := toBytes_one layer
  have h3 := toBytes_one b7
  simp only [slh_dsa_fv.toBytes, List.map_cons, List.map_nil] at h1 h2 h3
  simp [← h1, ← h2, ← h3]

/-- With the fields of an address `a`, the writers put `a.encode` in bytes 16..28 of the buffer. -/
theorem write_adrs_encode (buf : Slice U8) (h : 28 ≤ buf.length) (a : Adrs) (typ layer b7 : U8) (index : U64)
    (b8 : U32) (hf : a.fields = (typ.val, layer.val, index.val, b7.val, b8.val)) :
    (do let r ← slh_dsa_fv.hash.set_adrs buf typ layer index
        let r ← slh_dsa_fv.hash.set_b7 r b7
        slh_dsa_fv.hash.set_b8 r b8) ⦃ r =>
      slh_dsa_fv.toBytes r.val = slh_dsa_fv.toBytes (buf.val.take 16) ++ a.encode ++
        slh_dsa_fv.toBytes (buf.val.drop 28) ⦄ := by
  have e : a.encode = be typ.val 1 ++ be layer.val 1 ++ be index.val 5 ++ be b7.val 1 ++ be b8.val 4 := by
    simp [Adrs.encode, hf]
  rw [e]
  exact write_adrs_spec buf h typ layer b7 index b8

end Fv.Refine
