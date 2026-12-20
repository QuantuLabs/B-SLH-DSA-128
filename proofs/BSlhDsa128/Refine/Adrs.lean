import BSlhDsa128.Extracted.Funs
import BSlhDsa128.Spec.Layout
import BSlhDsa128.Theorems.Basic
import Aeneas.Data.BitVec

/-! # Refinement: the address writers of the verifier

`hash::set_adrs`, `set_b7` and `set_b8` write the 12 bytes of `ADRS` after the 16-byte seed of a buffer of at
least 28 bytes (shorter buffers make them panic) and leave every other byte as it was. Together, in the order
the verifier calls them, they write `Adrs.encode` (SPEC "Addresses"); `toBytes_u32` and `toBytes_u64` relate
the extracted big-endian conversions to `be`. -/

open Aeneas Aeneas.Std Result WP

namespace BSlhDsa128.Refine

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
    b_slh_dsa_128.toBytes (bs.map (@UScalar.mk .U8)) = bs.map UInt8.ofBitVec := by
  simp only [b_slh_dsa_128.toBytes, List.map_map]
  rfl

theorem toBytes_u16 (v : U16) : b_slh_dsa_128.toBytes (core.num.U16.to_be_bytes v).val = be v.val 2 := by
  unfold core.num.U16.to_be_bytes
  rw [Array.from_val, toBytes_mk]
  exact toBEBytes_be 2 v.bv

theorem toBytes_u32 (v : U32) : b_slh_dsa_128.toBytes (core.num.U32.to_be_bytes v).val = be v.val 4 := by
  unfold core.num.U32.to_be_bytes
  rw [Array.from_val, toBytes_mk]
  exact toBEBytes_be 4 v.bv

theorem toBytes_u64 (v : U64) : b_slh_dsa_128.toBytes (core.num.U64.to_be_bytes v).val = be v.val 8 := by
  unfold core.num.U64.to_be_bytes
  rw [Array.from_val, toBytes_mk]
  exact toBEBytes_be 8 v.bv

private theorem next_byte {α} (p xs : List α) (i : Nat) (b : α) (hp : p.length = i) (room : i < xs.length) :
    (p ++ xs.drop i).set i b = (p ++ [b]) ++ xs.drop (i + 1) := by
  subst hp
  have e : xs.drop p.length = xs[p.length] :: xs.drop (p.length + 1) := List.drop_eq_getElem_cons room
  rw [e, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero, List.append_assoc,
    List.singleton_append]

theorem setSlice!_eq {α} (s s' : List α) (i : Nat) (h : i + s'.length ≤ s.length) :
    s.setSlice! i s' = s.take i ++ s' ++ s.drop (i + s'.length) := by
  simp only [List.setSlice!, show min s'.length (s.length - i) = s'.length by omega,
    List.take_of_length_le (Nat.le_refl _)]

private theorem hN : b_slh_dsa_128.hash.N = 16#usize := by unfold b_slh_dsa_128.hash.N; rfl

theorem toBytes_inj : Function.Injective b_slh_dsa_128.toBytes := by
  intro xs ys h
  have h1 : ∀ a b : U8, UInt8.ofBitVec a.bv = UInt8.ofBitVec b.bv → a = b := by
    intro a b hab
    have hbv : a.bv = b.bv := by simpa using congrArg UInt8.toBitVec hab
    cases a; cases b; simp_all
  exact List.map_injective_iff.mpr h1 h

theorem be_add (x m n : Nat) : be x (m + n) = be (x / 256 ^ n) m ++ be x n := by
  induction n generalizing x with
  | zero => simp [be]
  | succ n ih =>
    rw [← Nat.add_assoc, be, ih, be, List.append_assoc, Nat.div_div_eq_div_mul, ← Nat.pow_succ']

theorem be_drop (x m n : Nat) : (be x (m + n)).drop m = be x n := by
  rw [be_add, List.drop_left' (be_length _ _)]

theorem be_mod (x n : Nat) : be (x % 256 ^ n) n = be x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [be, be, Nat.pow_succ', Nat.mul_comm 256 (256 ^ n), Nat.mod_mul_left_div_self, ih,
      Nat.mod_mul_left_mod]

theorem toBytes_one (x : U8) : b_slh_dsa_128.toBytes [x] = be x.val 1 := by
  simp only [b_slh_dsa_128.toBytes, List.map_cons, List.map_nil, be, List.nil_append]
  congr 1
  apply UInt8.toNat_inj.mp
  have hx : x.val < 256 := x.hmax
  change x.val = x.val % 256 % 256
  omega

private theorem hi_to_be_bytes (typ layer1 : U8) (index hi : U64)
    (hhi : hi.val = typ.val * 2 ^ 56 + layer1.val * 2 ^ 48 + index.val % 2 ^ 40 * 2 ^ 8) :
    (core.num.U64.to_be_bytes hi).val =
      [typ, layer1] ++ (core.num.U64.to_be_bytes index).val.drop 3 ++ [0#u8] := by
  apply toBytes_inj
  have htyp : typ.val < 256 := typ.hmax
  have hlay : layer1.val < 256 := layer1.hmax
  rw [toBytes_u64]
  have hR : b_slh_dsa_128.toBytes ([typ, layer1] ++ (core.num.U64.to_be_bytes index).val.drop 3 ++ [0#u8]) =
      be typ.val 1 ++ be layer1.val 1 ++ be index.val 5 ++ be 0 1 := by
    have h0 : b_slh_dsa_128.toBytes [0#u8] = be 0 1 := toBytes_one 0#u8
    have ht : b_slh_dsa_128.toBytes [typ] = be typ.val 1 := toBytes_one typ
    have hl : b_slh_dsa_128.toBytes [layer1] = be layer1.val 1 := toBytes_one layer1
    simp only [b_slh_dsa_128.toBytes, List.map_append, List.map_drop] at h0 ht hl ⊢
    have hdrop : ((core.num.U64.to_be_bytes index).val.map (fun b => UInt8.ofBitVec b.bv)).drop 3 =
        be index.val 5 := by
      have := toBytes_u64 index
      simp only [b_slh_dsa_128.toBytes] at this
      rw [this, show (8 : Nat) = 3 + 5 from rfl, be_drop]
    rw [hdrop, h0]
    simp only [List.map_cons, List.map_nil] at ht hl ⊢
    rw [← List.singleton_append (x := UInt8.ofBitVec typ.bv), List.append_assoc,
      List.append_assoc, List.append_assoc]
    simp only [ht, hl, List.append_assoc]
  rw [hR]
  rw [show (8 : Nat) = 7 + 1 from rfl, be_add, show (7 : Nat) = 2 + 5 from rfl, be_add,
    show (2 : Nat) = 1 + 1 from rfl, be_add]
  have e1 : hi.val % 256 ^ 1 = 0 := by rw [hhi]; omega
  have e2 : hi.val / 256 ^ 1 = typ.val * 256 ^ 6 + layer1.val * 256 ^ 5 + index.val % 256 ^ 5 := by
    rw [hhi]; omega
  have e3 : (hi.val / 256 ^ 1) % 256 ^ 5 = index.val % 256 ^ 5 := by rw [e2]; omega
  have e4 : (hi.val / 256 ^ 1) / 256 ^ 5 = typ.val * 256 + layer1.val := by rw [e2]; omega
  have e5 : ((hi.val / 256 ^ 1) / 256 ^ 5) % 256 ^ 1 = layer1.val := by rw [e4]; omega
  have e6 : ((hi.val / 256 ^ 1) / 256 ^ 5) / 256 ^ 1 = typ.val := by rw [e4]; omega
  rw [← be_mod hi.val 1, e1, ← be_mod (hi.val / 256 ^ 1) 5, e3, be_mod,
    ← be_mod ((hi.val / 256 ^ 1) / 256 ^ 5) 1, e5, e6]

theorem set_b7_spec (buf : Slice U8) (v : U8) (h : 28 ≤ buf.length) :
    b_slh_dsa_128.hash.set_b7 buf v ⦃ r => r.val = buf.val.take 23 ++ [v] ++ buf.val.drop 24 ⦄ := by
  unfold b_slh_dsa_128.hash.set_b7
  simp only [hN]
  step*
  subst_vars
  simp only [Slice.set_val_eq, i_post]
  have hl : buf.val.length = buf.length := rfl
  conv_lhs => rw [← List.take_append_drop 23 buf.val]
  rw [next_byte _ _ 23 _ (by simp; omega) (by omega)]

theorem set_b8_spec (buf : Slice U8) (v : U32) (h : 28 ≤ buf.length) :
    b_slh_dsa_128.hash.set_b8 buf v ⦃ r => r.val = buf.val.take 24 ++ (core.num.U32.to_be_bytes v).val ++
      buf.val.drop 28 ⦄ := by
  unfold b_slh_dsa_128.hash.set_b8
  simp only [hN]
  step*
  rw [s2_post, s1_post, s_post2, Slice.setSlice!_val, i_post,
    setSlice!_eq _ _ _ (by simp; scalar_tac)]
  have hv : (core.num.U32.to_be_bytes v).val = a.val := by
    rw [a_post]; unfold core.num.U32.to_be_bytes; rw [Array.from_val]
  simp [hv]

theorem set_adrs_spec (buf : Slice U8) (typ layer : U8) (index : U64) (h : 28 ≤ buf.length) :
    b_slh_dsa_128.hash.set_adrs buf typ layer index ⦃ r => r.val = buf.val.take 16 ++ [typ, layer] ++
      (core.num.U64.to_be_bytes index).val.drop 3 ++ [0#u8, 0#u8, 0#u8, 0#u8, 0#u8] ++ buf.val.drop 28 ⦄ := by
  unfold b_slh_dsa_128.hash.set_adrs
  simp only [hN]
  have htyp : typ.val < 2 ^ 8 := typ.hmax
  have hlay : layer.val < 2 ^ 8 := layer.hmax
  have hU64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
  step*
  have hi1 : i1.val = typ.val * 2 ^ 56 := by
    rw [i1_post, Nat.shiftLeft_eq, i_post, UScalar.cast_val_eq, hU64]
    simp only [UScalarTy.U64_numBits_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hi3 : i3.val = layer.val * 2 ^ 48 := by
    rw [i3_post, Nat.shiftLeft_eq, i2_post, UScalar.cast_val_eq, hU64]
    simp only [UScalarTy.U64_numBits_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hi4 : i4.val = (typ.val * 2 ^ 8 + layer.val) * 2 ^ 48 := by
    rw [i4_post, UScalar.val_or, hi1, hi3, show typ.val * 2 ^ 56 = 2 ^ 56 * typ.val by ring,
      ← Nat.two_pow_add_eq_or_of_lt (show layer.val * 2 ^ 48 < 2 ^ 56 by omega)]
    ring
  have hi5 : i5.val = index.val % 2 ^ 40 := by
    rw [i5_post, UScalar.val_and]
    change index.val &&& (2 ^ 40 - 1) = index.val % 2 ^ 40
    exact Nat.and_two_pow_sub_one_eq_mod index.val 40
  have hi6 : i6.val = index.val % 2 ^ 40 * 2 ^ 8 := by
    rw [i6_post, Nat.shiftLeft_eq, hi5, hU64]
    have : index.val % 2 ^ 40 < 2 ^ 40 := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt (by omega)]
  have hhi : hi.val = typ.val * 2 ^ 56 + layer.val * 2 ^ 48 + index.val % 2 ^ 40 * 2 ^ 8 := by
    rw [hi_post, UScalar.val_or, hi4, hi6, show (typ.val * 2 ^ 8 + layer.val) * 2 ^ 48 =
        2 ^ 48 * (typ.val * 2 ^ 8 + layer.val) by ring]
    have : index.val % 2 ^ 40 * 2 ^ 8 < 2 ^ 48 := by
      have := Nat.mod_lt index.val (show 0 < 2 ^ 40 by decide); omega
    rw [← Nat.two_pow_add_eq_or_of_lt this]
    ring
  have hhi_bytes : a.val = (core.num.U64.to_be_bytes hi).val := by
    rw [a_post]; unfold core.num.U64.to_be_bytes; rw [Array.from_val]
  have hbuf1 : (index_mut_back s2).val = buf.val.take 16 ++ (core.num.U64.to_be_bytes hi).val ++ buf.val.drop 24 := by
    rw [s_post2, Slice.setSlice!_val, s2_post, s1_post,
      setSlice!_eq _ _ _ (by simp; scalar_tac)]
    simp [hhi_bytes]
  have hbuf1_len : (index_mut_back s2).val.length = buf.val.length := by
    rw [hbuf1]; simp; scalar_tac
  rw [s3_post2, Slice.setSlice!_val, s5_post, s4_post, i7_post,
    setSlice!_eq _ _ _ (by rw [hbuf1_len]; simp; scalar_tac)]
  have ha1 : (Array.repeat 4#usize 0#u8).to_slice.val = [0#u8, 0#u8, 0#u8, 0#u8] := by decide
  rw [ha1, show (16 + 8 : Nat) = 24 from rfl, show (24 + [0#u8, 0#u8, 0#u8, 0#u8].length) = 28 from rfl]
  rw [hbuf1, hi_to_be_bytes typ layer index hi hhi]
  have hP : (buf.val.take 16).length = 16 := by simp; scalar_tac
  have hI : ((core.num.U64.to_be_bytes index).val.drop 3).length = 5 := by simp
  simp [List.take_append, List.drop_append, hP, hI, List.take_of_length_le, List.append_assoc]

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
    (do let r ← b_slh_dsa_128.hash.set_adrs buf typ layer index
        let r ← b_slh_dsa_128.hash.set_b7 r b7
        b_slh_dsa_128.hash.set_b8 r b8) ⦃ r =>
      b_slh_dsa_128.toBytes r.val = b_slh_dsa_128.toBytes (buf.val.take 16) ++
        (be typ.val 1 ++ be layer.val 1 ++ be index.val 5 ++ be b7.val 1 ++ be b8.val 4) ++
        b_slh_dsa_128.toBytes (buf.val.drop 28) ⦄ := by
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
  simp only [b_slh_dsa_128.toBytes, List.map_append, List.map_cons, List.map_nil, List.map_drop]
  rw [show (core.num.U64.to_be_bytes index).val.map (fun b => UInt8.ofBitVec b.bv) = be index.val (3 + 5)
    from toBytes_u64 index, be_drop, show (core.num.U32.to_be_bytes b8).val.map (fun b => UInt8.ofBitVec b.bv) =
    be b8.val 4 from toBytes_u32 b8]
  have h1 := toBytes_one typ
  have h2 := toBytes_one layer
  have h3 := toBytes_one b7
  simp only [b_slh_dsa_128.toBytes, List.map_cons, List.map_nil] at h1 h2 h3
  simp [← h1, ← h2, ← h3]

/-- With the fields of an address `a`, the writers put `a.encode` in bytes 16..28 of the buffer. -/
theorem write_adrs_encode (buf : Slice U8) (h : 28 ≤ buf.length) (a : Adrs) (typ layer b7 : U8) (index : U64)
    (b8 : U32) (hf : a.fields = (typ.val, layer.val, index.val, b7.val, b8.val)) :
    (do let r ← b_slh_dsa_128.hash.set_adrs buf typ layer index
        let r ← b_slh_dsa_128.hash.set_b7 r b7
        b_slh_dsa_128.hash.set_b8 r b8) ⦃ r =>
      b_slh_dsa_128.toBytes r.val = b_slh_dsa_128.toBytes (buf.val.take 16) ++ a.encode ++
        b_slh_dsa_128.toBytes (buf.val.drop 28) ⦄ := by
  have e : a.encode = be typ.val 1 ++ be layer.val 1 ++ be index.val 5 ++ be b7.val 1 ++ be b8.val 4 := by
    simp [Adrs.encode, hf]
  rw [e]
  exact write_adrs_spec buf h typ layer b7 index b8

end BSlhDsa128.Refine
