import BSlhDsa128.Refine.Params
import BSlhDsa128.Refine.Mem
import BSlhDsa128.Spec.Verify
import BSlhDsa128.Loop.Climb

/-! # Refinement: hash steps of the verifier

Total-correctness specifications for every single-hash / single-level step of `verify/src/lib.rs`:
- `bound_seed` refines `BSlhDsa128.boundSeedT` (parameter binding, type 9);
- `message_digest` refines `BSlhDsa128.hash (BSlhDsa128.msgInput …)` (message digest, type 6);
- `chain_step` refines one WOTS chain step (`BSlhDsa128.th` at `Adrs.wotsHash`);
- `bin_hash_and_load`, `bin_level`, `bin_pair`: inner binary Merkle levels (hashing one level and loading
  the next sibling into the opposite slot of the alternating buffer);
- `quat_hash`, `quat_step`, `quat_level`: quaternary Merkle levels (scatter-gather hashing with 3 siblings);
- `load_sibling`, `bin_top`, `bin_top_pair`: binary sibling loading, binary top hash, and folded binary top pair. -/

open Aeneas Aeneas.Std Result WP

set_option linter.concreteInstances false

namespace BSlhDsa128.Refine

/-! ### Reusable buffer / slice helpers -/

@[step]
theorem array_index_rangeFull_spec {T : Type _} {N : Usize} (a : Array T N) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice T)) a () ⦃ s => s.val = a.val ⦄ := by
  simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice, spec_ok]

theorem from_slice_val {n : Usize} (a : Array U8 n) (s : Slice U8) (h : s.length = n.val) :
    (a.from_slice s).val = s.val := by
  simp [Array.from_slice, h]

theorem toBytes_array_take (a : List U8) (n : Nat) :
    b_slh_dsa_128.toBytes (a.take n) = (b_slh_dsa_128.toBytes a).take n := by
  simp [b_slh_dsa_128.toBytes, List.map_take]

theorem toBytes_array_drop (a : List U8) (n : Nat) :
    b_slh_dsa_128.toBytes (a.drop n) = (b_slh_dsa_128.toBytes a).drop n := by
  simp [b_slh_dsa_128.toBytes, List.map_drop]

theorem toBytes_append (a b : List U8) :
    b_slh_dsa_128.toBytes (a ++ b) = b_slh_dsa_128.toBytes a ++ b_slh_dsa_128.toBytes b := by
  simp [b_slh_dsa_128.toBytes]

theorem slice_toBytes_len (s : Slice U8) (so n : Nat) (h : so + n ≤ s.length) :
    (BSlhDsa128.slice (b_slh_dsa_128.toBytes s.val) so n).length = n := by
  rw [BSlhDsa128.slice, List.length_take, List.length_drop, b_slh_dsa_128.toBytes_length]
  change min n (s.length - so) = n
  omega

theorem flatMap_slice1 (s0 : Slice U8) :
    b_slh_dsa_128.toBytes (([s0] : List (Slice U8)).flatMap Slice.val) = b_slh_dsa_128.toBytes s0.val := by
  simp [b_slh_dsa_128.toBytes]

theorem flatMap_slice2 (s0 s1 : Slice U8) :
    b_slh_dsa_128.toBytes (([s0, s1] : List (Slice U8)).flatMap Slice.val) =
      b_slh_dsa_128.toBytes s0.val ++ b_slh_dsa_128.toBytes s1.val := by
  simp [b_slh_dsa_128.toBytes]

theorem flatMap_slice3 (s0 s1 s2 : Slice U8) :
    b_slh_dsa_128.toBytes (([s0, s1, s2] : List (Slice U8)).flatMap Slice.val) =
      b_slh_dsa_128.toBytes s0.val ++ b_slh_dsa_128.toBytes s1.val ++ b_slh_dsa_128.toBytes s2.val := by
  simp [b_slh_dsa_128.toBytes, List.append_assoc]

theorem flatMap_slice4 (s0 s1 s2 s3 : Slice U8) :
    b_slh_dsa_128.toBytes (([s0, s1, s2, s3] : List (Slice U8)).flatMap Slice.val) =
      b_slh_dsa_128.toBytes s0.val ++ b_slh_dsa_128.toBytes s1.val ++
        b_slh_dsa_128.toBytes s2.val ++ b_slh_dsa_128.toBytes s3.val := by
  simp [b_slh_dsa_128.toBytes, List.append_assoc]

theorem sha256_to_toBytes [HashModel] (parts : Slice (Slice U8)) (out : Slice U8) (o : Usize)
    (ho : o.val + 32 ≤ out.length) :
    b_slh_dsa_128.hash.sha256_to parts out o ⦃ r =>
      b_slh_dsa_128.toBytes r.val = BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes out.val) o.val
        (HashModel.sha256 (b_slh_dsa_128.toBytes (parts.val.flatMap Slice.val))).toList ∧
      r.length = out.length ⦄ := by
  apply spec_mono (b_slh_dsa_128.hash.sha256_to_spec parts out o ho)
  intro r ⟨hr, hlen⟩
  refine ⟨?_, hlen⟩
  rw [hr, toBytes_append, toBytes_append, toBytes_array_take, toBytes_array_drop, b_slh_dsa_128.toBytes_ofBytes]
  simp [BSlhDsa128.Loop.writeAt]

theorem set_b7_toBytes (buf : Slice U8) (v : U8) (h : 28 ≤ buf.length) :
    b_slh_dsa_128.hash.set_b7 buf v ⦃ r =>
      b_slh_dsa_128.toBytes r.val = BSlhDsa128.Loop.setB7 (b_slh_dsa_128.toBytes buf.val) v.val ∧
      r.length = buf.length ⦄ := by
  apply spec_mono (set_b7_spec buf v h)
  intro r hr
  refine ⟨?_, ?_⟩
  · rw [hr, toBytes_append, toBytes_append, toBytes_array_take, toBytes_array_drop, toBytes_one]
    simp [BSlhDsa128.Loop.setB7, BSlhDsa128.Loop.writeAt, be_length]
  · change r.val.length = buf.length
    rw [hr, List.length_append, List.length_append, List.length_take, List.length_drop]
    change min 23 buf.length + 1 + (buf.length - 24) = buf.length
    omega

theorem set_b8_toBytes (buf : Slice U8) (v : U32) (h : 28 ≤ buf.length) :
    b_slh_dsa_128.hash.set_b8 buf v ⦃ r =>
      b_slh_dsa_128.toBytes r.val = BSlhDsa128.Loop.setB8 (b_slh_dsa_128.toBytes buf.val) v.val ∧
      r.length = buf.length ⦄ := by
  apply spec_mono (set_b8_spec buf v h)
  intro r hr
  refine ⟨?_, ?_⟩
  · rw [hr, toBytes_append, toBytes_append, toBytes_array_take, toBytes_array_drop, toBytes_u32]
    simp [BSlhDsa128.Loop.setB8, BSlhDsa128.Loop.writeAt, be_length]
  · change r.val.length = buf.length
    have h4 : (core.num.U32.to_be_bytes v).val.length = 4 := by simp
    rw [hr, List.length_append, List.length_append, List.length_take, List.length_drop, h4]
    change min 24 buf.length + 4 + (buf.length - 28) = buf.length
    omega

theorem set_adrs_toBytes (buf : Slice U8) (typ layer : U8) (index : U64) (h : 28 ≤ buf.length) :
    b_slh_dsa_128.hash.set_adrs buf typ layer index ⦃ r =>
      b_slh_dsa_128.toBytes r.val =
        (b_slh_dsa_128.toBytes buf.val).take 16 ++
          (be typ.val 1 ++ be layer.val 1 ++ be index.val 5 ++ be 0 1 ++ be 0 4) ++
          (b_slh_dsa_128.toBytes buf.val).drop 28 ∧
      r.length = buf.length ⦄ := by
  apply spec_mono (set_adrs_spec buf typ layer index h)
  intro r hr
  have hmid : b_slh_dsa_128.toBytes ([typ, layer] ++ (core.num.U64.to_be_bytes index).val.drop 3 ++
      [0#u8, 0#u8, 0#u8, 0#u8, 0#u8]) =
      be typ.val 1 ++ be layer.val 1 ++ be index.val 5 ++ be 0 1 ++ be 0 4 := by
    have ht : b_slh_dsa_128.toBytes [typ] = be typ.val 1 := toBytes_one typ
    have hl : b_slh_dsa_128.toBytes [layer] = be layer.val 1 := toBytes_one layer
    have hdrop : b_slh_dsa_128.toBytes ((core.num.U64.to_be_bytes index).val.drop 3) = be index.val 5 := by
      rw [toBytes_array_drop, toBytes_u64, show (8 : Nat) = 3 + 5 from rfl, be_drop]
    have hz : b_slh_dsa_128.toBytes [0#u8, 0#u8, 0#u8, 0#u8, 0#u8] = be 0 1 ++ be 0 4 := by decide
    rw [toBytes_append, toBytes_append, hdrop, hz]
    have htl : b_slh_dsa_128.toBytes [typ, layer] = be typ.val 1 ++ be layer.val 1 := by
      simp only [b_slh_dsa_128.toBytes, List.map_cons, List.map_nil] at ht hl ⊢
      rw [← List.singleton_append (x := UInt8.ofBitVec typ.bv), ht, hl]
    rw [htl]; simp [List.append_assoc]
  refine ⟨?_, ?_⟩
  · rw [hr, show buf.val.take 16 ++ [typ, layer] ++ (core.num.U64.to_be_bytes index).val.drop 3 ++
        [0#u8, 0#u8, 0#u8, 0#u8, 0#u8] ++ buf.val.drop 28 =
      buf.val.take 16 ++ ([typ, layer] ++ (core.num.U64.to_be_bytes index).val.drop 3 ++
        [0#u8, 0#u8, 0#u8, 0#u8, 0#u8]) ++ buf.val.drop 28 by simp [List.append_assoc],
      toBytes_append, toBytes_append, toBytes_array_take, toBytes_array_drop, hmid]
  · change r.val.length = buf.length
    have h5 : ((core.num.U64.to_be_bytes index).val.drop 3).length = 5 := by simp
    rw [hr, List.length_append, List.length_append, List.length_append, List.length_append,
      h5, List.length_take, List.length_drop]
    change min 16 buf.length + 2 + 5 + 5 + (buf.length - 28) = buf.length
    omega

theorem put_2x8_toBytes (dst : Slice U8) (o : Usize) (src : Slice U8) (so : Usize)
    (ho : o.val + 16 ≤ dst.length) (hso : so.val + 16 ≤ src.length) :
    b_slh_dsa_128.put_2x8 dst o src so ⦃ r =>
      b_slh_dsa_128.toBytes r.val = BSlhDsa128.Loop.put (b_slh_dsa_128.toBytes dst.val) o.val (b_slh_dsa_128.toBytes src.val) so.val ∧
      r.length = dst.length ⦄ := by
  apply spec_mono (put_2x8_spec dst o src so ho hso)
  intro r ⟨hr, hlen⟩
  refine ⟨?_, hlen⟩
  rw [hr, toBytes_append, toBytes_append, toBytes_array_take, toBytes_array_drop, toBytes_slice]
  have h16 := slice_toBytes_len src so.val 16 hso
  simp [BSlhDsa128.Loop.put, BSlhDsa128.Loop.writeAt, h16]

theorem put_2x8_le_toBytes (dst : Slice U8) (o : Usize) (src : Slice U8) (so : Usize)
    (ho : o.val + 16 ≤ dst.length) (hso : so.val + 16 ≤ src.length) :
    b_slh_dsa_128.put_2x8_le dst o src so ⦃ r =>
      b_slh_dsa_128.toBytes r.val = BSlhDsa128.Loop.put (b_slh_dsa_128.toBytes dst.val) o.val (b_slh_dsa_128.toBytes src.val) so.val ∧
      r.length = dst.length ⦄ := by
  apply spec_mono (put_2x8_le_spec dst o src so ho hso)
  intro r ⟨hr, hlen⟩
  refine ⟨?_, hlen⟩
  rw [hr, toBytes_append, toBytes_append, toBytes_array_take, toBytes_array_drop, toBytes_slice]
  have h16 := slice_toBytes_len src so.val 16 hso
  simp [BSlhDsa128.Loop.put, BSlhDsa128.Loop.writeAt, h16]

private theorem withNode_two_zero (sib node : Bytes) : withNode sib node 0 = node ++ sib := by
  simp [withNode]

private theorem withNode_two_one (sib node : Bytes) (hs : sib.length = 16) :
    withNode sib node 1 = sib ++ node := by
  unfold withNode
  rw [show 16 * 1 = 16 from rfl, List.take_of_length_le hs.le, List.drop_eq_nil_of_le hs.le, List.append_nil]

private theorem write_hash_then_sib_even (d dg sib : Bytes) (o : Nat) (hd : o + 32 ≤ d.length)
    (hdg : dg.length = 32) (hsib : sib.length = 16) :
    BSlhDsa128.slice (BSlhDsa128.Loop.writeAt (BSlhDsa128.Loop.writeAt d o dg) (o + 16) sib) o 32 = dg.take 16 ++ sib := by
  have h1l : (BSlhDsa128.Loop.writeAt d o dg).length = d.length := BSlhDsa128.Loop.writeAt_length _ _ _ (by omega)
  rw [show (32 : Nat) = 16 + 16 from rfl, BSlhDsa128.slice, List.take_add, ← BSlhDsa128.slice, List.drop_drop, ← BSlhDsa128.slice]
  have hL : BSlhDsa128.slice (BSlhDsa128.Loop.writeAt (BSlhDsa128.Loop.writeAt d o dg) (o + 16) sib) o 16 = dg.take 16 := by
    rw [BSlhDsa128.Loop.slice_writeAt_before _ _ _ _ _ (by omega) (by omega),
      BSlhDsa128.Loop.slice_writeAt _ _ _ _ (by omega) (by omega)]
  have hR : BSlhDsa128.slice (BSlhDsa128.Loop.writeAt (BSlhDsa128.Loop.writeAt d o dg) (o + 16) sib) (o + 16) 16 = sib := by
    rw [BSlhDsa128.Loop.slice_writeAt _ _ _ _ (by omega) (by omega), List.take_of_length_le hsib.le]
  rw [hL, hR]

private theorem write_hash_then_sib_odd (d dg sib : Bytes) (o : Nat) (hd : o + 48 ≤ d.length)
    (hdg : dg.length = 32) (hsib : sib.length = 16) :
    BSlhDsa128.slice (BSlhDsa128.Loop.writeAt (BSlhDsa128.Loop.writeAt d (o + 16) dg) o sib) o 32 = sib ++ dg.take 16 := by
  have h1l : (BSlhDsa128.Loop.writeAt d (o + 16) dg).length = d.length := BSlhDsa128.Loop.writeAt_length _ _ _ (by omega)
  rw [show (32 : Nat) = 16 + 16 from rfl, BSlhDsa128.slice, List.take_add, ← BSlhDsa128.slice, List.drop_drop, ← BSlhDsa128.slice]
  have hL : BSlhDsa128.slice (BSlhDsa128.Loop.writeAt (BSlhDsa128.Loop.writeAt d (o + 16) dg) o sib) o 16 = sib := by
    rw [BSlhDsa128.Loop.slice_writeAt _ _ _ _ (by omega) (by omega), List.take_of_length_le hsib.le]
  have hR : BSlhDsa128.slice (BSlhDsa128.Loop.writeAt (BSlhDsa128.Loop.writeAt d (o + 16) dg) o sib) (o + 16) 16 = dg.take 16 := by
    rw [BSlhDsa128.Loop.slice_writeAt_after _ _ _ _ _ (by omega) (by omega),
      BSlhDsa128.Loop.slice_writeAt _ _ _ _ (by omega) (by omega)]
  rw [hL, hR]

private theorem u8_cast_val (x : Usize) : (UScalar.cast .U8 x).val = x.val % 256 := by
  rw [UScalar.cast_val_eq, UScalarTy.U8_numBits_eq]; rfl

private theorem u32_cast_u64_val (x : U64) : (UScalar.cast .U32 x).val = x.val % 2 ^ 32 := by
  rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]

private theorem u64_and_1_val (x : U64) : (x &&& 1#u64).val = x.val % 2 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.val 1

private theorem u64_and_3_val (x : U64) : (x &&& 3#u64).val = x.val % 4 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.val 2

private theorem toBytes_repeat_zero (n : Usize) :
    b_slh_dsa_128.toBytes (Array.repeat n 0#u8).val = List.replicate n.val 0 := by
  simp [b_slh_dsa_128.toBytes, Array.repeat, List.map_replicate]

/-! ### 1. `bound_seed` -/

/-- `bound_seed` never panics and computes the 32-byte parameter-binding digest of `bindInput`; its first
16 bytes are `(BSlhDsa128.boundSeedT (toSpec p) ((toBytes pk).take 16)).val`. -/
theorem bound_seed_refines [HashModel] (p : b_slh_dsa_128.Params) (pk : Array U8 32#usize)
    (hc : canonical p = true) (hd : 1 ≤ p.layers.val) :
    b_slh_dsa_128.bound_seed p pk ⦃ r =>
      b_slh_dsa_128.toBytes r.val =
        (HashModel.sha256 (bindInput (toSpec p) ((b_slh_dsa_128.toBytes pk.val).take 16))).toList ∧
      (b_slh_dsa_128.toBytes r.val).take 16 =
        (boundSeedT (toSpec p) ((b_slh_dsa_128.toBytes pk.val).take 16)).val ⦄ := by
  unfold b_slh_dsa_128.bound_seed
  step*
  apply spec_bind (put_toBytes s 0#usize s1 0#usize (by simp [s_post]) (by simp [s1_post]))
  intro s2 ⟨hs2, hs2l⟩
  have hpre1 : b_slh_dsa_128.toBytes (to_slice_mut_back s2).val =
      (b_slh_dsa_128.toBytes pk.val).take 16 ++ List.replicate 25 0 := by
    rw [to_slice_mut_back_post, from_slice_val _ _ (by rw [hs2l]; simp [s_post]), hs2, s_post, s1_post,
      toBytes_repeat_zero, BSlhDsa128.Loop.put, BSlhDsa128.Loop.writeAt, BSlhDsa128.slice]
    simp
  step*
  apply spec_bind (set_adrs_toBytes s3 b_slh_dsa_128.hash.PARAMS 0#u8 1#u64 (by simp [s3_post]))
  intro s4 ⟨hs4, hs4l⟩
  have hpre2 : b_slh_dsa_128.toBytes (to_slice_mut_back1 s4).val =
      (b_slh_dsa_128.toBytes pk.val).take 16 ++ Adrs.params.encode ++ List.replicate 13 0 := by
    rw [to_slice_mut_back1_post, from_slice_val _ _ (by rw [hs4l]; simp [s3_post]), hs4, s3_post, hpre1]
    have hpk16 : ((b_slh_dsa_128.toBytes pk.val).take 16).length = 16 := by simp
    have hpar : b_slh_dsa_128.hash.PARAMS.val = 9 := by unfold b_slh_dsa_128.hash.PARAMS; rfl
    have hadrs : be b_slh_dsa_128.hash.PARAMS.val 1 ++ be (0#u8).val 1 ++ be (1#u64).val 5 ++ be 0 1 ++ be 0 4 =
        Adrs.params.encode := by
      rw [hpar]; decide
    rw [hadrs, List.take_left' hpk16, List.drop_append, hpk16, List.drop_eq_nil_of_le (by omega),
      List.nil_append, List.drop_replicate]
  step*
  apply spec_bind (encode_refines p hc hd)
  intro a ha
  step*
  have hpre3 : b_slh_dsa_128.toBytes (index_mut_back s7).val =
      bindInput (toSpec p) ((b_slh_dsa_128.toBytes pk.val).take 16) := by
    rw [s5_post2, i_post, toBytes_setSlice! _ _ _ (by simp [s7_post, s6_post]), s7_post, s6_post,
      show a.to_slice.val = a.val by simp, ha, hpre2, BSlhDsa128.Loop.writeAt]
    have h28 : (((b_slh_dsa_128.toBytes pk.val).take 16) ++ Adrs.params.encode).length = 28 := by
      simp [Adrs.encode, Adrs.fields, be_length]
    have henc : (toSpec p).enc.length = 13 := by
      simp [Params.enc, be_length]
    rw [List.take_left' h28, henc, show 28 + 13 = 41 from rfl,
      List.drop_eq_nil_of_le (by simp [Adrs.encode, Adrs.fields, be_length]),
      List.append_nil, bindInput, tweakInput]
  apply spec_mono (b_slh_dsa_128.hash.sha256_spec s9)
  intro r hr
  have hs9 : b_slh_dsa_128.toBytes (s9.val.flatMap Slice.val) =
      bindInput (toSpec p) ((b_slh_dsa_128.toBytes pk.val).take 16) := by
    rw [s9_post]
    have hmk : (Array.make 1#usize [s8]).to_slice.val = [s8] := by simp
    rw [hmk, flatMap_slice1, s8_post, hpre3]
  rw [hs9] at hr
  exact ⟨hr, by rw [hr]; rfl⟩

/-! ### 2. `message_digest` -/

/-- `message_digest` never panics (for `ctx.length ≤ 255` and `20 ≤ sig.length`) and computes the
specification's single-call message digest `BSlhDsa128.hash (BSlhDsa128.msgInput …)`. -/
theorem message_digest_refines [HashModel] (seed pk : Array U8 32#usize) (ctx msg sig : Slice U8)
    (hctx : ctx.length ≤ 255) (hsig : 20 ≤ sig.length) :
    b_slh_dsa_128.message_digest seed pk ctx msg sig ⦃ r =>
      b_slh_dsa_128.toBytes r.val =
        (BSlhDsa128.hash (msgInput ((b_slh_dsa_128.toBytes seed.val).take 16)
          ((b_slh_dsa_128.toBytes pk.val).drop 16) ((b_slh_dsa_128.toBytes sig.val).take 16)
          (b_slh_dsa_128.toBytes ctx.val) (b_slh_dsa_128.toBytes msg.val)
          (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) 16 4))).val ⦄ := by
  unfold b_slh_dsa_128.message_digest
  have hmaxsig : sig.length ≤ Usize.max := sig.property
  have hMD : b_slh_dsa_128.hash.MSG_DIGEST = 6#u8 := by unfold b_slh_dsa_128.hash.MSG_DIGEST; rfl
  rw [hN_eq, hMD]
  step*
  apply spec_bind (put_toBytes s 0#usize s1 0#usize (by simp [s_post]) (by simp [s1_post]))
  intro s2 ⟨hs2, hs2l⟩
  have hpre1 : b_slh_dsa_128.toBytes (to_slice_mut_back s2).val =
      (b_slh_dsa_128.toBytes seed.val).take 16 ++ List.replicate 46 0 := by
    rw [to_slice_mut_back_post, from_slice_val _ _ (by rw [hs2l]; simp [s_post]), hs2, s_post, s1_post,
      toBytes_repeat_zero, BSlhDsa128.Loop.put, BSlhDsa128.Loop.writeAt, BSlhDsa128.slice]
    simp
  step*
  have hpre2 : b_slh_dsa_128.toBytes pre2.val =
      (b_slh_dsa_128.toBytes seed.val).take 16 ++ Adrs.msgDigest.encode ++ List.replicate 34 0 := by
    have hset : b_slh_dsa_128.toBytes pre2.val =
        (b_slh_dsa_128.toBytes (to_slice_mut_back s2).val).set 16 (UInt8.ofBitVec (6#u8).bv) := by
      rw [pre2_post, Array.set_val_eq]; simp [b_slh_dsa_128.toBytes, List.map_set]
    rw [hset, hpre1]
    have h16 : ((b_slh_dsa_128.toBytes seed.val).take 16).length = 16 := by simp
    rw [List.set_append_right _ _ (by omega), h16, Nat.sub_self,
      show List.replicate 46 (0 : UInt8) = (0 : UInt8) :: List.replicate 45 0 from rfl,
      List.set_cons_zero,
      show List.replicate 45 (0 : UInt8) = List.replicate 11 0 ++ List.replicate 34 0 by
        rw [← List.replicate_add]]
    have hmd : UInt8.ofBitVec (6#u8).bv :: List.replicate 11 0 = Adrs.msgDigest.encode := by decide
    rw [← List.cons_append, hmd, List.append_assoc]
  have hsigs : ((b_slh_dsa_128.toBytes sig.val).take 16).length = 16 := by
    have := slice_toBytes_len sig 0 16 (by omega); simpa [BSlhDsa128.slice] using this
  apply spec_bind (put_toBytes s3 i sig 0#usize (by simp [s3_post, i_post]) (by change 0 + 16 ≤ sig.length; omega))
  intro s4 ⟨hs4, hs4l⟩
  have hpre3 : b_slh_dsa_128.toBytes (to_slice_mut_back1 s4).val =
      (b_slh_dsa_128.toBytes seed.val).take 16 ++ Adrs.msgDigest.encode ++
        (b_slh_dsa_128.toBytes sig.val).take 16 ++ List.replicate 18 0 := by
    rw [to_slice_mut_back1_post, from_slice_val _ _ (by rw [hs4l]; simp [s3_post]), hs4, s3_post,
      hpre2, i_post, BSlhDsa128.Loop.put, BSlhDsa128.Loop.writeAt, BSlhDsa128.slice]
    have h28 : (((b_slh_dsa_128.toBytes seed.val).take 16) ++ Adrs.msgDigest.encode).length = 28 := by
      simp [Adrs.encode, Adrs.fields, be_length]
    rw [show (0#usize).val = 0 from rfl, List.drop_zero, hsigs, List.take_left' h28, List.drop_append, h28,
      List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_replicate]
  step*
  apply spec_bind (put_toBytes s5 i1 s6 16#usize (by simp [s5_post, i1_post, i_post]) (by simp [s6_post]))
  intro s7 ⟨hs7, hs7l⟩
  have hpre4 : b_slh_dsa_128.toBytes (to_slice_mut_back2 s7).val =
      (b_slh_dsa_128.toBytes seed.val).take 16 ++ Adrs.msgDigest.encode ++
        (b_slh_dsa_128.toBytes sig.val).take 16 ++ (b_slh_dsa_128.toBytes pk.val).drop 16 ++ [0, 0] := by
    rw [to_slice_mut_back2_post, from_slice_val _ _ (by rw [hs7l]; simp [s5_post]), hs7, s5_post,
      s6_post, show pk.to_slice.val = pk.val by simp, hpre3, i1_post, i_post, BSlhDsa128.Loop.put,
      BSlhDsa128.Loop.writeAt, BSlhDsa128.slice]
    have h44 : (((b_slh_dsa_128.toBytes seed.val).take 16) ++ Adrs.msgDigest.encode ++
        (b_slh_dsa_128.toBytes sig.val).take 16).length = 44 := by
      simp [Adrs.encode, Adrs.fields, be_length, hsigs]
    have hpk16 : ((b_slh_dsa_128.toBytes pk.val).drop 16).length = 16 := by simp
    have htake : ((b_slh_dsa_128.toBytes pk.val).drop 16).take 16 = (b_slh_dsa_128.toBytes pk.val).drop 16 :=
      List.take_of_length_le hpk16.le
    have h16v : (16#usize).val = 16 := rfl
    have hdrop44 : List.drop (44 + 16) ((b_slh_dsa_128.toBytes seed.val).take 16 ++
        Adrs.msgDigest.encode ++ (b_slh_dsa_128.toBytes sig.val).take 16) = [] :=
      List.drop_eq_nil_of_le (by omega)
    rw [h16v, htake, hpk16, show (28 + 16 : Nat) = 44 from rfl, List.take_left' h44,
      List.drop_append, h44, hdrop44, List.nil_append, List.drop_replicate]
    rfl
  step*
  have hpre5 : b_slh_dsa_128.toBytes pre5.val =
      (b_slh_dsa_128.toBytes seed.val).take 16 ++ Adrs.msgDigest.encode ++
        (b_slh_dsa_128.toBytes sig.val).take 16 ++ (b_slh_dsa_128.toBytes pk.val).drop 16 ++
        [0, UInt8.ofNat ctx.length] := by
    have hset : b_slh_dsa_128.toBytes pre5.val =
        (b_slh_dsa_128.toBytes (to_slice_mut_back2 s7).val).set 61 (UInt8.ofBitVec i6.bv) := by
      rw [pre5_post, Array.set_val_eq, i5_post, i4_post, i3_post, i_post]
      simp [b_slh_dsa_128.toBytes, List.map_set]
    have hi6 : UInt8.ofBitVec i6.bv = UInt8.ofNat ctx.length := by
      apply UInt8.toNat_inj.mp
      have hval : i6.val = ctx.length := by
        rw [i6_post, UScalar.cast_val_eq, UScalarTy.U8_numBits_eq, Slice.len_val,
          Nat.mod_eq_of_lt (by omega)]
      change i6.val = ctx.length % 256
      rw [hval, Nat.mod_eq_of_lt (by omega)]
    rw [hset, hi6, hpre4]
    have h60 : (((b_slh_dsa_128.toBytes seed.val).take 16) ++ Adrs.msgDigest.encode ++
        (b_slh_dsa_128.toBytes sig.val).take 16 ++ (b_slh_dsa_128.toBytes pk.val).drop 16).length = 60 := by
      simp [Adrs.encode, Adrs.fields, be_length, hsigs]
    rw [List.set_append_right _ _ (by omega), h60]
    rfl
  apply spec_mono (b_slh_dsa_128.hash.sha256_spec s10)
  intro r hr
  have hs10 : b_slh_dsa_128.toBytes (s10.val.flatMap Slice.val) =
      msgInput ((b_slh_dsa_128.toBytes seed.val).take 16) ((b_slh_dsa_128.toBytes pk.val).drop 16)
        ((b_slh_dsa_128.toBytes sig.val).take 16) (b_slh_dsa_128.toBytes ctx.val)
        (b_slh_dsa_128.toBytes msg.val) (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) 16 4) := by
    rw [s10_post]
    have hmk : (Array.make 4#usize [s8, ctx, msg, s9]).to_slice.val = [s8, ctx, msg, s9] := by simp
    have hs9 : b_slh_dsa_128.toBytes s9.val = BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) 16 4 := by
      rw [s9_post, list_slice_eq, i7_post, toBytes_slice]
    rw [hmk, flatMap_slice4, s8_post, hpre5, hs9]
    simp [msgInput, tweakInput, List.append_assoc]
  rw [hs10] at hr
  exact hr

/-! ### 3. `chain_step` -/

/-- `chain_step` never panics: writes `p` at byte 27 of `a` and writes `SHA-256(a1[..44])` into `b[28..60]`. -/
theorem chain_step_spec [HashModel] (a b : Array U8 76#usize) (p : U8) :
    b_slh_dsa_128.chain_step a b p ⦃ (a1, b1) =>
      b_slh_dsa_128.toBytes a1.val = BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes a.val) 27 (be p.val 1) ∧
      b_slh_dsa_128.toBytes b1.val = BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes b.val) 28
        (HashModel.sha256 ((b_slh_dsa_128.toBytes a1.val).take 44)).toList ⦄ := by
  unfold b_slh_dsa_128.chain_step
  rw [hN_eq]
  step*
  apply spec_bind (sha256_to_toBytes s1 s2 i (by simp [s2_post, i_post]))
  intro s3 ⟨hs3, hs3l⟩
  simp only [spec_ok]
  have ha1 : b_slh_dsa_128.toBytes a1.val = BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes a.val) 27 (be p.val 1) := by
    have hset : b_slh_dsa_128.toBytes a1.val =
        (b_slh_dsa_128.toBytes a.val).set 27 (UInt8.ofBitVec p.bv) := by
      rw [a1_post, Array.set_val_eq, i1_post, i_post]; simp [b_slh_dsa_128.toBytes, List.map_set]
    have hp1 : [UInt8.ofBitVec p.bv] = be p.val 1 := toBytes_one p
    have hl : (b_slh_dsa_128.toBytes a.val).length = 76 := by simp
    rw [hset, BSlhDsa128.Loop.writeAt, be_length, ← hp1]
    have hdrop : (b_slh_dsa_128.toBytes a.val).drop 27 =
        (b_slh_dsa_128.toBytes a.val)[27]'(by omega) :: (b_slh_dsa_128.toBytes a.val).drop 28 :=
      List.drop_eq_getElem_cons (by omega)
    conv_lhs => rw [← List.take_append_drop 27 (b_slh_dsa_128.toBytes a.val)]
    rw [hdrop, List.set_append_right _ _ (by simp [hl]), List.length_take_of_le (by omega),
      Nat.sub_self, List.set_cons_zero, List.append_assoc, List.singleton_append]
  have hb1 : b_slh_dsa_128.toBytes (to_slice_mut_back s3).val =
      BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes b.val) 28
        (HashModel.sha256 ((b_slh_dsa_128.toBytes a1.val).take 44)).toList := by
    rw [to_slice_mut_back_post, from_slice_val _ _ (by rw [hs3l]; simp [s2_post]), hs3, s2_post, i_post, s1_post]
    have hmk : (Array.make 1#usize [s]).to_slice.val = [s] := by simp
    have hs : b_slh_dsa_128.toBytes s.val = (b_slh_dsa_128.toBytes a1.val).take 44 := by
      rw [s_post, list_slice_eq, i2_post, i_post, toBytes_slice]; simp [BSlhDsa128.slice]
    rw [hmk, flatMap_slice1, hs]
  exact ⟨ha1, hb1⟩

/-- `chain_step` on a buffer carrying `PK.seed′ ∥ ADRS(WOTS_HASH, j, g, i, 0)` in bytes `0..27`
computes `BSlhDsa128.th seed (.wotsHash j g i p)` into `b[28..44]` and preserves the 27-byte prefix of both buffers. -/
theorem chain_step_th [HashModel] (seed : Bytes) (j g i : Nat) (a b : Array U8 76#usize) (p : U8)
    (ha : (b_slh_dsa_128.toBytes a.val).take 27 = BSlhDsa128.Loop.chainPre seed j g i ++ be 0 3)
    (hb : (b_slh_dsa_128.toBytes b.val).take 27 = BSlhDsa128.Loop.chainPre seed j g i ++ be 0 3) :
    b_slh_dsa_128.chain_step a b p ⦃ (a1, b1) =>
      (b_slh_dsa_128.toBytes a1.val).take 27 = BSlhDsa128.Loop.chainPre seed j g i ++ be 0 3 ∧
      (b_slh_dsa_128.toBytes b1.val).take 27 = BSlhDsa128.Loop.chainPre seed j g i ++ be 0 3 ∧
      BSlhDsa128.slice (b_slh_dsa_128.toBytes b1.val) 28 16 =
        (BSlhDsa128.th seed (.wotsHash j g i p.val) (BSlhDsa128.slice (b_slh_dsa_128.toBytes a.val) 28 16)).val ⦄ := by
  apply spec_mono (chain_step_spec a b p)
  rintro ⟨a1, b1⟩ ⟨ha1, hb1⟩
  have hla : (b_slh_dsa_128.toBytes a.val).length = 76 := by simp
  have hlb : (b_slh_dsa_128.toBytes b.val).length = 76 := by simp
  have hpa1 : (b_slh_dsa_128.toBytes a1.val).take 27 = BSlhDsa128.Loop.chainPre seed j g i ++ be 0 3 := by
    rw [ha1, BSlhDsa128.Loop.take_writeAt _ _ _ _ (Nat.le_refl _) (by omega), ha]
  have hpb1 : (b_slh_dsa_128.toBytes b1.val).take 27 = BSlhDsa128.Loop.chainPre seed j g i ++ be 0 3 := by
    rw [hb1, BSlhDsa128.Loop.take_writeAt _ _ _ _ (by omega) (by omega), hb]
  have hbe4 : be 0 3 ++ be p.val 1 = be p.val 4 := by
    have hp : p.val < 256 := p.hmax
    rw [show (4 : Nat) = 3 + 1 from rfl, be_add, Nat.pow_one, Nat.div_eq_of_lt hp]
  have ha1_28 : (b_slh_dsa_128.toBytes a1.val).take 28 = BSlhDsa128.Loop.chainPre seed j g i ++ be p.val 4 := by
    have h28 := BSlhDsa128.Loop.take_writeAt_end (b_slh_dsa_128.toBytes a.val) (be p.val 1) 27 (by omega)
    rw [be_length] at h28
    rw [ha1, h28, ha, List.append_assoc, hbe4]
  have ha1_44 : (b_slh_dsa_128.toBytes a1.val).take 44 =
      tweakInput seed (.wotsHash j g i p.val) (BSlhDsa128.slice (b_slh_dsa_128.toBytes a.val) 28 16) := by
    rw [show (44 : Nat) = 28 + 16 from rfl, BSlhDsa128.Loop.take_add_slice, ha1_28, ha1,
      BSlhDsa128.Loop.slice_writeAt_after _ _ _ _ _ (by rw [be_length]) (by omega), BSlhDsa128.Loop.chainPre_input]
  refine ⟨hpa1, hpb1, ?_⟩
  rw [hb1, ha1_44, BSlhDsa128.Loop.slice_writeAt _ _ _ _ (by simp) (by omega)]
  rfl

/-! ### 4–6. `bin_hash_and_load`, `bin_level`, `bin_pair` -/

/-- `bin_hash_and_load` hashes binary level `t` from `x[..60]` into `y`'s parent slot and loads the next
sibling `sibs[next_s..next_s+16]` into `y`'s opposite slot, leaving bytes `0..23` of both buffers intact. -/
theorem bin_hash_and_load_spec [HashModel] (x y : Array U8 76#usize) (sibs : Slice U8)
    (next_s : Usize) (node : U64) (t : U8) (hs : next_s.val + 16 ≤ sibs.length) :
    b_slh_dsa_128.bin_hash_and_load x y sibs next_s node t ⦃ (parent, x2, y2) =>
      parent.val = node.val / 2 ∧
      (b_slh_dsa_128.toBytes x2.val).take 23 = (b_slh_dsa_128.toBytes x.val).take 23 ∧
      (b_slh_dsa_128.toBytes y2.val).take 23 = (b_slh_dsa_128.toBytes y.val).take 23 ∧
      BSlhDsa128.slice (b_slh_dsa_128.toBytes y2.val) 28 32 =
        withNode (BSlhDsa128.slice (b_slh_dsa_128.toBytes sibs.val) next_s.val 16)
          (trunc ((b_slh_dsa_128.toBytes x.val).take 23 ++ be t.val 1 ++ be (node.val / 2 % 2 ^ 32) 4 ++
            BSlhDsa128.slice (b_slh_dsa_128.toBytes x.val) 28 32))
          (node.val / 2 % 2) ⦄ := by
  unfold b_slh_dsa_128.bin_hash_and_load
  rw [hN_eq]
  have hsib16 := slice_toBytes_len sibs next_s.val 16 hs
  have hyl : (b_slh_dsa_128.toBytes y.val).length = 76 := by simp
  step*
  apply spec_bind (set_b7_toBytes s t (by simp [s_post]))
  intro s1 ⟨hs1, hs1l⟩
  have hx1 : b_slh_dsa_128.toBytes (to_slice_mut_back s1).val = BSlhDsa128.Loop.setB7 (b_slh_dsa_128.toBytes x.val) t.val := by
    rw [to_slice_mut_back_post, from_slice_val _ _ (by rw [hs1l]; simp [s_post]), hs1, s_post]
  step*
  apply spec_bind (set_b8_toBytes s2 i (by simp [s2_post]))
  intro s3 ⟨hs3, hs3l⟩
  have hpar : parent.val = node.val / 2 := by rw [parent_post, Nat.shiftRight_eq_div_pow]
  have hi_val : i.val = node.val / 2 % 2 ^ 32 := by rw [i_post, u32_cast_u64_val, hpar]
  have hx2 : b_slh_dsa_128.toBytes (to_slice_mut_back1 s3).val =
      BSlhDsa128.Loop.setB8 (BSlhDsa128.Loop.setB7 (b_slh_dsa_128.toBytes x.val) t.val) (node.val / 2 % 2 ^ 32) := by
    rw [to_slice_mut_back1_post, from_slice_val _ _ (by rw [hs3l]; simp [s2_post]), hs3, s2_post, hx1, hi_val]
  obtain ⟨_, hx2_28, hx2_23, hx2_s⟩ := BSlhDsa128.Loop.setB78 (b_slh_dsa_128.toBytes x.val) t.val (node.val / 2 % 2 ^ 32) (by simp)
  have hx2_60 : (b_slh_dsa_128.toBytes (to_slice_mut_back1 s3).val).take 60 =
      (b_slh_dsa_128.toBytes x.val).take 23 ++ be t.val 1 ++ be (node.val / 2 % 2 ^ 32) 4 ++
        BSlhDsa128.slice (b_slh_dsa_128.toBytes x.val) 28 32 := by
    rw [hx2, show (60 : Nat) = 28 + 32 from rfl, BSlhDsa128.Loop.take_add_slice, hx2_28, hx2_s 28 32 (Nat.le_refl _)]
  step*
  · have hi1z : i1.val = 0 := by scalar_tac
    have heven : node.val / 2 % 2 = 0 := by rw [← hpar, ← u64_and_1_val parent, ← i1_post, hi1z]
    apply spec_bind (sha256_to_toBytes s5 s6 i3 (by simp [s6_post, i3_post]))
    intro s7 ⟨hs7, hs7l⟩
    have hy1 : b_slh_dsa_128.toBytes (to_slice_mut_back2 s7).val =
        BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes y.val) 28
          (HashModel.sha256 ((b_slh_dsa_128.toBytes (to_slice_mut_back1 s3).val).take 60)).toList := by
      rw [to_slice_mut_back2_post, from_slice_val _ _ (by rw [hs7l]; simp [s6_post]), hs7, s6_post,
        i3_post, s5_post]
      have hmk : (Array.make 1#usize [s4]).to_slice.val = [s4] := by simp
      have hs4 : b_slh_dsa_128.toBytes s4.val = (b_slh_dsa_128.toBytes (to_slice_mut_back1 s3).val).take 60 := by
        rw [s4_post, list_slice_eq, i4_post, i3_post, i2_post, toBytes_slice]; simp [BSlhDsa128.slice]
      rw [hmk, flatMap_slice1, hs4]
    step*
    apply spec_bind (put_2x8_le_toBytes s8 i5 sibs next_s (by simp [s8_post, i5_post, i3_post]) hs)
    intro s9 ⟨hs9, hs9l⟩
    have hy2 : b_slh_dsa_128.toBytes (to_slice_mut_back3 s9).val =
        BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes (to_slice_mut_back2 s7).val) 44
          (BSlhDsa128.slice (b_slh_dsa_128.toBytes sibs.val) next_s.val 16) := by
      rw [to_slice_mut_back3_post, from_slice_val _ _ (by rw [hs9l]; simp [s8_post]), hs9, s8_post,
        i5_post, i3_post, BSlhDsa128.Loop.put]
    simp only [spec_ok]
    refine ⟨hpar, by rw [hx2, hx2_23], ?_, ?_⟩
    · have hy1l : (b_slh_dsa_128.toBytes (to_slice_mut_back2 s7).val).length = 76 := by
        rw [hy1, BSlhDsa128.Loop.writeAt_length _ _ _ (by simp [hyl]), hyl]
      rw [hy2, BSlhDsa128.Loop.take_writeAt _ _ _ _ (by omega) (by omega), hy1,
        BSlhDsa128.Loop.take_writeAt _ _ _ _ (by omega) (by omega)]
    · rw [heven, withNode_two_zero, hy2, hy1,
        write_hash_then_sib_even _ _ _ 28 (by omega) (by simp) hsib16, hx2_60]
      rfl
  · have hi1nz : i1.val ≠ 0 := by scalar_tac
    have hodd : node.val / 2 % 2 = 1 := by
      rw [i1_post, u64_and_1_val, hpar] at hi1nz; omega
    apply spec_bind (sha256_to_toBytes s5 s6 i5 (by simp [s6_post, i5_post, i3_post]))
    intro s7 ⟨hs7, hs7l⟩
    have hy1 : b_slh_dsa_128.toBytes (to_slice_mut_back2 s7).val =
        BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes y.val) 44
          (HashModel.sha256 ((b_slh_dsa_128.toBytes (to_slice_mut_back1 s3).val).take 60)).toList := by
      rw [to_slice_mut_back2_post, from_slice_val _ _ (by rw [hs7l]; simp [s6_post]), hs7, s6_post,
        i5_post, i3_post, s5_post]
      have hmk : (Array.make 1#usize [s4]).to_slice.val = [s4] := by simp
      have hs4 : b_slh_dsa_128.toBytes s4.val = (b_slh_dsa_128.toBytes (to_slice_mut_back1 s3).val).take 60 := by
        rw [s4_post, list_slice_eq, i4_post, i3_post, i2_post, toBytes_slice]; simp [BSlhDsa128.slice]
      rw [hmk, flatMap_slice1, hs4]
    step*
    apply spec_bind (put_2x8_toBytes s8 i3 sibs next_s (by simp [s8_post, i3_post]) hs)
    intro s9 ⟨hs9, hs9l⟩
    have hy2 : b_slh_dsa_128.toBytes (to_slice_mut_back3 s9).val =
        BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes (to_slice_mut_back2 s7).val) 28
          (BSlhDsa128.slice (b_slh_dsa_128.toBytes sibs.val) next_s.val 16) := by
      rw [to_slice_mut_back3_post, from_slice_val _ _ (by rw [hs9l]; simp [s8_post]), hs9, s8_post,
        i3_post, BSlhDsa128.Loop.put]
    simp only [spec_ok]
    refine ⟨hpar, by rw [hx2, hx2_23], ?_, ?_⟩
    · have hy1l : (b_slh_dsa_128.toBytes (to_slice_mut_back2 s7).val).length = 76 := by
        rw [hy1, BSlhDsa128.Loop.writeAt_length _ _ _ (by simp [hyl]), hyl]
      rw [hy2, BSlhDsa128.Loop.take_writeAt _ _ _ _ (by omega) (by omega), hy1,
        BSlhDsa128.Loop.take_writeAt _ _ _ _ (by omega) (by omega)]
    · rw [hodd, withNode_two_one _ _ hsib16, hy2, hy1,
        write_hash_then_sib_odd _ _ _ 28 (by omega) (by simp) hsib16, hx2_60]
      rfl

/-- Helper: first 76-byte half of `xy` as `Bytes`. -/
def halfX (xy : Array U8 152#usize) : Bytes := b_slh_dsa_128.toBytes (xy.val.take 76)
/-- Helper: second 76-byte half of `xy` as `Bytes`. -/
def halfY (xy : Array U8 152#usize) : Bytes := b_slh_dsa_128.toBytes (xy.val.drop 76)

theorem halfX_length (xy : Array U8 152#usize) : (halfX xy).length = 76 := by
  simp [halfX]

theorem halfY_length (xy : Array U8 152#usize) : (halfY xy).length = 76 := by
  simp [halfY]

/-- `bin_level` hashes binary level `t` from `hold t (halfX xy) (halfY xy)` into the opposite half
`hold (t + 1) (halfX xy1) (halfY xy1)` and loads the next sibling `sibs[next_s..next_s+16]`. -/
theorem bin_level_spec [HashModel] (xy : Array U8 152#usize) (sibs : Slice U8) (next_s : Usize)
    (node : U64) (t : Usize) (hs : next_s.val + 16 ≤ sibs.length) :
    b_slh_dsa_128.bin_level xy sibs next_s node t ⦃ (parent, xy1) =>
      parent.val = node.val / 2 ∧
      (halfX xy1).take 23 = (halfX xy).take 23 ∧
      (halfY xy1).take 23 = (halfY xy).take 23 ∧
      BSlhDsa128.slice (BSlhDsa128.Loop.hold (t.val + 1) (halfX xy1) (halfY xy1)) 28 32 =
        withNode (BSlhDsa128.slice (b_slh_dsa_128.toBytes sibs.val) next_s.val 16)
          (trunc ((BSlhDsa128.Loop.hold t.val (halfX xy) (halfY xy)).take 23 ++
            be (t.val % 256) 1 ++ be (node.val / 2 % 2 ^ 32) 4 ++
            BSlhDsa128.slice (BSlhDsa128.Loop.hold t.val (halfX xy) (halfY xy)) 28 32))
          (node.val / 2 % 2) ⦄ := by
  unfold b_slh_dsa_128.bin_level
  apply spec_bind (halves_spec xy)
  rintro ⟨⟨x, y⟩, halves_back⟩ ⟨hx, hy, hback⟩
  step*
  · have ht1 : t.val % 2 = 1 := by scalar_tac
    apply spec_bind (bin_hash_and_load_spec x y sibs next_s node i1 hs)
    rintro ⟨i2, x1, y1⟩ ⟨hi2, hx1_23, hy1_23, hy1_32⟩
    change ok (i2, halves_back (x1, y1)) ⦃ _ => _ ⦄
    rw [spec_ok]
    have hx1l : x1.val.length = 76 := by simp
    have hX : halfX (halves_back (x1, y1)) = b_slh_dsa_128.toBytes x1.val := by
      simp only [halfX, hback, List.take_left' hx1l]
    have hY : halfY (halves_back (x1, y1)) = b_slh_dsa_128.toBytes y1.val := by
      simp only [halfY, hback, List.drop_left' hx1l]
    refine ⟨hi2, ?_, ?_, ?_⟩
    · rw [hX, halfX, ← hx]; exact hx1_23
    · rw [hY, halfY, ← hy]; exact hy1_23
    · rw [hX, hY, BSlhDsa128.Loop.hold_even (by omega), BSlhDsa128.Loop.hold_odd ht1, halfX, ← hx]
      simpa [i1_post, u8_cast_val] using hy1_32
  · have ht0 : ¬ t.val % 2 = 1 := by scalar_tac
    apply spec_bind (bin_hash_and_load_spec y x sibs next_s node i1 hs)
    rintro ⟨i2, y1, x1⟩ ⟨hi2, hy1_23, hx1_23, hx1_32⟩
    change ok (i2, halves_back (x1, y1)) ⦃ _ => _ ⦄
    rw [spec_ok]
    have hx1l : x1.val.length = 76 := by simp
    have hX : halfX (halves_back (x1, y1)) = b_slh_dsa_128.toBytes x1.val := by
      simp only [halfX, hback, List.take_left' hx1l]
    have hY : halfY (halves_back (x1, y1)) = b_slh_dsa_128.toBytes y1.val := by
      simp only [halfY, hback, List.drop_left' hx1l]
    refine ⟨hi2, ?_, ?_, ?_⟩
    · rw [hX, halfX, ← hx]; exact hx1_23
    · rw [hY, halfY, ← hy]; exact hy1_23
    · rw [hX, hY, BSlhDsa128.Loop.hold_odd (by omega), BSlhDsa128.Loop.hold_even ht0, halfY, ← hy]
      simpa [i1_post, u8_cast_val] using hx1_32

/-- `bin_pair` runs two consecutive `bin_level` steps (`t` at `s`, then `t + 1` at `s + 16`). -/
theorem bin_pair_spec [HashModel] (xy : Array U8 152#usize) (sibs : Slice U8) (s : Usize)
    (node : U64) (t : Usize) (hs : s.val + 32 ≤ sibs.length) (ht : t.val + 1 ≤ Usize.max) :
    b_slh_dsa_128.bin_pair xy sibs s node t ⦃ (parent, xy2) =>
      let pre := (BSlhDsa128.Loop.hold t.val (halfX xy) (halfY xy)).take 23
      let pre' := (BSlhDsa128.Loop.hold (t.val + 1) (halfX xy) (halfY xy)).take 23
      let h1 := trunc (pre ++ be (t.val % 256) 1 ++ be (node.val / 2 % 2 ^ 32) 4 ++
        BSlhDsa128.slice (BSlhDsa128.Loop.hold t.val (halfX xy) (halfY xy)) 28 32)
      let children1 := withNode (BSlhDsa128.slice (b_slh_dsa_128.toBytes sibs.val) s.val 16) h1 (node.val / 2 % 2)
      let h2 := trunc (pre' ++ be ((t.val + 1) % 256) 1 ++ be (node.val / 4 % 2 ^ 32) 4 ++ children1)
      parent.val = node.val / 4 ∧
      (halfX xy2).take 23 = (halfX xy).take 23 ∧
      (halfY xy2).take 23 = (halfY xy).take 23 ∧
      BSlhDsa128.slice (BSlhDsa128.Loop.hold (t.val + 2) (halfX xy2) (halfY xy2)) 28 32 =
        withNode (BSlhDsa128.slice (b_slh_dsa_128.toBytes sibs.val) (s.val + 16) 16) h2 (node.val / 4 % 2) ⦄ := by
  unfold b_slh_dsa_128.bin_pair
  rw [hN_eq]
  have hmaxs : sibs.length ≤ Usize.max := sibs.property
  apply spec_bind (bin_level_spec xy sibs s node t (by omega))
  rintro ⟨node1, xy1⟩ ⟨hnode1, hx1, hy1, h32_1⟩
  step*
  apply spec_mono (bin_level_spec xy1 sibs i node1 i1 (by rw [i_post]; omega))
  rintro ⟨parent, xy2⟩ ⟨hpar, hx2, hy2, h32_2⟩
  have hdiv4 : node1.val / 2 = node.val / 4 := by rw [hnode1, Nat.div_div_eq_div_mul]
  have hhold_pre : (BSlhDsa128.Loop.hold (t.val + 1) (halfX xy1) (halfY xy1)).take 23 =
      (BSlhDsa128.Loop.hold (t.val + 1) (halfX xy) (halfY xy)).take 23 := by
    unfold BSlhDsa128.Loop.hold; split <;> assumption
  rw [i1_post, i_post, hdiv4, hhold_pre, h32_1] at h32_2
  rw [hdiv4] at hpar
  exact ⟨hpar, by rw [hx2, hx1], by rw [hy2, hy1], h32_2⟩

/-! ### 7–9. `quat_hash`, `quat_step`, `quat_level` -/

/-- `quat_hash` writes `SHA-256(x[..28] ∥ withNode sibs[s..s+48] x[28..44] (node % 4))` into `out[o..o+32]`. -/
theorem quat_hash_spec [HashModel] (x : Array U8 76#usize) (sibs : Slice U8) (s : Usize)
    (node : U64) (out : Slice U8) (o : Usize) (hs : s.val + 48 ≤ sibs.length)
    (ho : o.val + 32 ≤ out.length) :
    b_slh_dsa_128.quat_hash x sibs s node out o ⦃ r =>
      b_slh_dsa_128.toBytes r.val = BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes out.val) o.val
        (HashModel.sha256 ((b_slh_dsa_128.toBytes x.val).take 28 ++
          withNode (BSlhDsa128.slice (b_slh_dsa_128.toBytes sibs.val) s.val 48)
            (BSlhDsa128.slice (b_slh_dsa_128.toBytes x.val) 28 16) (node.val % 4))).toList ∧
      r.length = out.length ⦄ := by
  unfold b_slh_dsa_128.quat_hash
  rw [hN_eq]
  have hmaxs : sibs.length ≤ Usize.max := sibs.property
  have hsb_len_s := slice_toBytes_len sibs s.val 48 hs
  have hmod4 : node.val % 4 < 4 := Nat.mod_lt _ (by decide)
  step as ⟨i, i_post⟩
  step as ⟨i1, i1_post⟩
  step as ⟨sb, sb_post, sb_post1⟩
  step as ⟨i2, i2_post, _⟩
  step as ⟨i3, i3_post⟩
  have hi2 : i2.val = node.val % 4 := by rw [i2_post, u64_and_3_val]
  have hi3 : i3.val = node.val % 4 := by
    rw [i3_post, UScalar.cast_val_eq, hi2]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  have hsb : b_slh_dsa_128.toBytes sb.val = BSlhDsa128.slice (b_slh_dsa_128.toBytes sibs.val) s.val 48 := by
    rw [sb_post, list_slice_eq, i1_post, i_post, toBytes_slice]; simp [BSlhDsa128.slice]
  step as ⟨cut, hcut⟩
  have hcut_val : cut.val = 16 * (node.val % 4) := by rw [hcut, hi3]
  have hsb_len : sb.length = 48 := by omega
  split
  · rename_i h0
    have hm0 : node.val % 4 = 0 := by
      have : cut.val = 0 := by rw [h0]; rfl
      omega
    step*
    rename_i s2_post
    apply spec_mono (sha256_to_toBytes _ out o ho)
    intro r ⟨hr, hlen⟩
    refine ⟨?_, hlen⟩
    have hflat : b_slh_dsa_128.toBytes ((Array.make 2#usize [s1, sb]).to_slice.val.flatMap Slice.val) =
        (b_slh_dsa_128.toBytes x.val).take 28 ++
          withNode (BSlhDsa128.slice (b_slh_dsa_128.toBytes sibs.val) s.val 48)
            (BSlhDsa128.slice (b_slh_dsa_128.toBytes x.val) 28 16) (node.val % 4) := by
      have hmk : (Array.make 2#usize [s1, sb]).to_slice.val = [s1, sb] := by simp
      have hs1 : b_slh_dsa_128.toBytes s1.val = (b_slh_dsa_128.toBytes x.val).take 44 := by
        rw [s1_post, list_slice_eq, i5_post, i4_post, toBytes_slice]; simp [BSlhDsa128.slice]
      rw [hmk, flatMap_slice2, hs1, hsb, hm0, withNode,
        show (44 : Nat) = 28 + 16 from rfl, BSlhDsa128.Loop.take_add_slice]
      simp [List.append_assoc]
    rw [s2_post, hflat] at hr; exact hr
  · rename_i h0
    split
    · rename_i h3
      have hm3 : node.val % 4 = 3 := by
        have : cut.val = 48 := by rw [h3, i_post]
        omega
      step as ⟨i4, i4_post⟩
      step as ⟨s1, s1_post, _⟩
      step as ⟨i5, i5_post⟩
      step as ⟨s2, s2_post, _⟩
      step as ⟨s3, s3_post⟩
      apply spec_mono (sha256_to_toBytes s3 out o ho)
      intro r ⟨hr, hlen⟩
      refine ⟨?_, hlen⟩
      have hflat : b_slh_dsa_128.toBytes (s3.val.flatMap Slice.val) =
          (b_slh_dsa_128.toBytes x.val).take 28 ++
            withNode (BSlhDsa128.slice (b_slh_dsa_128.toBytes sibs.val) s.val 48)
              (BSlhDsa128.slice (b_slh_dsa_128.toBytes x.val) 28 16) (node.val % 4) := by
        rw [s3_post]
        have hmk : (Array.make 3#usize [s1, sb, s2]).to_slice.val = [s1, sb, s2] := by simp
        have hs1 : b_slh_dsa_128.toBytes s1.val = (b_slh_dsa_128.toBytes x.val).take 28 := by
          rw [s1_post, list_slice_eq, i4_post, toBytes_slice]; simp [BSlhDsa128.slice]
        have hs2 : b_slh_dsa_128.toBytes s2.val = BSlhDsa128.slice (b_slh_dsa_128.toBytes x.val) 28 16 := by
          rw [s2_post, list_slice_eq, i5_post, i4_post, toBytes_slice]; simp [BSlhDsa128.slice]
        rw [hmk, flatMap_slice3, hs1, hsb, hs2, hm3, withNode,
          show 16 * 3 = 48 from rfl, List.take_of_length_le hsb_len_s.le,
          List.drop_eq_nil_of_le hsb_len_s.le, List.append_nil, List.append_assoc]
      rw [hflat] at hr; exact hr
    · rename_i h3
      have hcut_le : cut.val ≤ sb.length := by omega
      step as ⟨i4, hi4⟩
      step as ⟨s1, hs1_raw, _⟩
      step as ⟨s2, hs2_raw, _⟩
      step as ⟨i5, hi5⟩
      step as ⟨s3, hs3_raw, _⟩
      step as ⟨s4, hs4_raw, _⟩
      step as ⟨s5, hs5_raw⟩
      apply spec_mono (sha256_to_toBytes s5 out o ho)
      intro r ⟨hr, hlen⟩
      refine ⟨?_, hlen⟩
      have hflat : b_slh_dsa_128.toBytes (s5.val.flatMap Slice.val) =
          (b_slh_dsa_128.toBytes x.val).take 28 ++
            withNode (BSlhDsa128.slice (b_slh_dsa_128.toBytes sibs.val) s.val 48)
              (BSlhDsa128.slice (b_slh_dsa_128.toBytes x.val) 28 16) (node.val % 4) := by
        rw [hs5_raw]
        have hmk : (Array.make 4#usize [s1, s2, s3, s4]).to_slice.val = [s1, s2, s3, s4] := by simp
        have hs1 : b_slh_dsa_128.toBytes s1.val = (b_slh_dsa_128.toBytes x.val).take 28 := by
          rw [hs1_raw, list_slice_eq, hi4, toBytes_slice]; simp [BSlhDsa128.slice]
        have hs2 : b_slh_dsa_128.toBytes s2.val =
            (BSlhDsa128.slice (b_slh_dsa_128.toBytes sibs.val) s.val 48).take (16 * (node.val % 4)) := by
          rw [hs2_raw, list_slice_eq, toBytes_slice, hsb, hcut_val]; simp [BSlhDsa128.slice]
        have hs3 : b_slh_dsa_128.toBytes s3.val = BSlhDsa128.slice (b_slh_dsa_128.toBytes x.val) 28 16 := by
          rw [hs3_raw, list_slice_eq, hi5, hi4, toBytes_slice]; simp [BSlhDsa128.slice]
        have hs4 : b_slh_dsa_128.toBytes s4.val =
            (BSlhDsa128.slice (b_slh_dsa_128.toBytes sibs.val) s.val 48).drop (16 * (node.val % 4)) := by
          rw [hs4_raw, toBytes_array_drop, hsb, hcut_val]
        rw [hmk, flatMap_slice4, hs1, hs2, hs3, hs4, withNode]
        simp [List.append_assoc]
      rw [hflat] at hr; exact hr

/-- `quat_step` sets `b7 = t`, `b8 = (node >> 2) as u32`, and hashes quaternary level `t` into `y[out_off..out_off+32]`. -/
theorem quat_step_spec [HashModel] (x : Array U8 76#usize) (y : Slice U8) (sibs : Slice U8)
    (s : Usize) (node : U64) (t : U8) (out_off : Usize) (hs : s.val + 48 ≤ sibs.length)
    (ho : out_off.val + 32 ≤ y.length) :
    b_slh_dsa_128.quat_step x y sibs s node t out_off ⦃ (parent, x2, y1) =>
      parent.val = node.val / 4 ∧
      (b_slh_dsa_128.toBytes x2.val).take 23 = (b_slh_dsa_128.toBytes x.val).take 23 ∧
      b_slh_dsa_128.toBytes y1.val = BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes y.val) out_off.val
        (HashModel.sha256 ((b_slh_dsa_128.toBytes x.val).take 23 ++ be t.val 1 ++ be (node.val / 4 % 2 ^ 32) 4 ++
          withNode (BSlhDsa128.slice (b_slh_dsa_128.toBytes sibs.val) s.val 48)
            (BSlhDsa128.slice (b_slh_dsa_128.toBytes x.val) 28 16) (node.val % 4))).toList ∧
      y1.length = y.length ⦄ := by
  unfold b_slh_dsa_128.quat_step
  step*
  apply spec_bind (set_b7_toBytes s1 t (by simp [s1_post]))
  intro s2 ⟨hs2, hs2l⟩
  have hx1 : b_slh_dsa_128.toBytes (to_slice_mut_back s2).val = BSlhDsa128.Loop.setB7 (b_slh_dsa_128.toBytes x.val) t.val := by
    rw [to_slice_mut_back_post, from_slice_val _ _ (by rw [hs2l]; simp [s1_post]), hs2, s1_post]
  step*
  apply spec_bind (set_b8_toBytes s3 i1 (by simp [s3_post]))
  intro s4 ⟨hs4, hs4l⟩
  have hpar : i.val = node.val / 4 := by rw [i_post, Nat.shiftRight_eq_div_pow]
  have hi1_val : i1.val = node.val / 4 % 2 ^ 32 := by rw [i1_post, u32_cast_u64_val, hpar]
  have hx2 : b_slh_dsa_128.toBytes (to_slice_mut_back1 s4).val =
      BSlhDsa128.Loop.setB8 (BSlhDsa128.Loop.setB7 (b_slh_dsa_128.toBytes x.val) t.val) (node.val / 4 % 2 ^ 32) := by
    rw [to_slice_mut_back1_post, from_slice_val _ _ (by rw [hs4l]; simp [s3_post]), hs4, s3_post, hx1, hi1_val]
  obtain ⟨_, hx2_28, hx2_23, hx2_s⟩ := BSlhDsa128.Loop.setB78 (b_slh_dsa_128.toBytes x.val) t.val (node.val / 4 % 2 ^ 32) (by simp)
  apply spec_bind (quat_hash_spec (to_slice_mut_back1 s4) sibs s node y out_off hs ho)
  intro y1 ⟨hy1, hy1l⟩
  simp only [spec_ok]
  rw [hx2, hx2_28, hx2_s 28 16 (Nat.le_refl _)] at hy1
  exact ⟨hpar, by rw [hx2, hx2_23], hy1, hy1l⟩

/-- `quat_level` hashes quaternary level `t` from `hold t (halfX xy) (halfY xy)` into the opposite half
at `out_off`, leaving bytes `0..23` of both halves intact (when `23 ≤ out_off` and `out_off + 32 ≤ 76`). -/
theorem quat_level_spec [HashModel] (xy : Array U8 152#usize) (sibs : Slice U8) (s : Usize)
    (node : U64) (t : Usize) (out_off : Usize) (hs : s.val + 48 ≤ sibs.length)
    (ho1 : 23 ≤ out_off.val) (ho2 : out_off.val + 32 ≤ 76) :
    b_slh_dsa_128.quat_level xy sibs s node t out_off ⦃ (parent, xy1) =>
      parent.val = node.val / 4 ∧
      (halfX xy1).take 23 = (halfX xy).take 23 ∧
      (halfY xy1).take 23 = (halfY xy).take 23 ∧
      BSlhDsa128.slice (BSlhDsa128.Loop.hold (t.val + 1) (halfX xy1) (halfY xy1)) out_off.val 16 =
        trunc ((BSlhDsa128.Loop.hold t.val (halfX xy) (halfY xy)).take 23 ++
          be (t.val % 256) 1 ++ be (node.val / 4 % 2 ^ 32) 4 ++
          withNode (BSlhDsa128.slice (b_slh_dsa_128.toBytes sibs.val) s.val 48)
            (BSlhDsa128.slice (BSlhDsa128.Loop.hold t.val (halfX xy) (halfY xy)) 28 16) (node.val % 4)) ⦄ := by
  unfold b_slh_dsa_128.quat_level
  apply spec_bind (halves_spec xy)
  rintro ⟨⟨x, y⟩, halves_back⟩ ⟨hx, hy, hback⟩
  step*
  · have ht1 : t.val % 2 = 1 := by scalar_tac
    apply spec_bind (quat_step_spec x s1 sibs s node i1 out_off hs (by simp [s1_post]; omega))
    rintro ⟨i2, x1, s2⟩ ⟨hi2, hx1_23, hs2, hs2l⟩
    change ok (i2, halves_back (x1, to_slice_mut_back s2)) ⦃ _ => _ ⦄
    rw [spec_ok]
    have hx1l : x1.val.length = 76 := by simp
    have hy1 : b_slh_dsa_128.toBytes (to_slice_mut_back s2).val = b_slh_dsa_128.toBytes s2.val := by
      rw [to_slice_mut_back_post, from_slice_val _ _ (by rw [hs2l]; simp [s1_post])]
    have hX : halfX (halves_back (x1, to_slice_mut_back s2)) = b_slh_dsa_128.toBytes x1.val := by
      simp only [halfX, hback, List.take_left' hx1l]
    have hY : halfY (halves_back (x1, to_slice_mut_back s2)) = b_slh_dsa_128.toBytes s2.val := by
      simp only [halfY, hback, List.drop_left' hx1l, hy1]
    have hs1l : (b_slh_dsa_128.toBytes s1.val).length = 76 := by simp [s1_post]
    refine ⟨hi2, ?_, ?_, ?_⟩
    · rw [hX, halfX, ← hx]; exact hx1_23
    · rw [hY, hs2, BSlhDsa128.Loop.take_writeAt _ _ _ _ ho1 (by omega), s1_post, halfY, ← hy]
    · rw [hX, hY, BSlhDsa128.Loop.hold_even (by omega), BSlhDsa128.Loop.hold_odd ht1, halfX, ← hx,
        hs2, BSlhDsa128.Loop.slice_writeAt _ _ _ _ (by simp) (by omega), i1_post, u8_cast_val]
      rfl
  · have ht0 : ¬ t.val % 2 = 1 := by scalar_tac
    apply spec_bind (quat_step_spec y s1 sibs s node i1 out_off hs (by simp [s1_post]; omega))
    rintro ⟨i2, y1, s2⟩ ⟨hi2, hy1_23, hs2, hs2l⟩
    change ok (i2, halves_back (to_slice_mut_back s2, y1)) ⦃ _ => _ ⦄
    rw [spec_ok]
    have hx1 : b_slh_dsa_128.toBytes (to_slice_mut_back s2).val = b_slh_dsa_128.toBytes s2.val := by
      rw [to_slice_mut_back_post, from_slice_val _ _ (by rw [hs2l]; simp [s1_post])]
    have hx1l : (to_slice_mut_back s2).val.length = 76 := by simp
    have hX : halfX (halves_back (to_slice_mut_back s2, y1)) = b_slh_dsa_128.toBytes s2.val := by
      simp only [halfX, hback, List.take_left' hx1l, hx1]
    have hY : halfY (halves_back (to_slice_mut_back s2, y1)) = b_slh_dsa_128.toBytes y1.val := by
      simp only [halfY, hback, List.drop_left' hx1l]
    have hs1l : (b_slh_dsa_128.toBytes s1.val).length = 76 := by simp [s1_post]
    refine ⟨hi2, ?_, ?_, ?_⟩
    · rw [hX, hs2, BSlhDsa128.Loop.take_writeAt _ _ _ _ ho1 (by omega), s1_post, halfX, ← hx]
    · rw [hY, halfY, ← hy]; exact hy1_23
    · rw [hX, hY, BSlhDsa128.Loop.hold_odd (by omega), BSlhDsa128.Loop.hold_even ht0, halfY, ← hy,
        hs2, BSlhDsa128.Loop.slice_writeAt _ _ _ _ (by simp) (by omega), i1_post, u8_cast_val]
      rfl

/-! ### 10–12. `load_sibling`, `bin_top`, `bin_top_pair` -/

/-- `load_sibling` loads `sig[s..s+16]` into the binary slot opposite `node % 2`, turning `z[28..60]`
into `withNode sib (z at node's slot) (node % 2)` while preserving `z[0..23]`. -/
theorem load_sibling_spec (z : Array U8 76#usize) (sig : Slice U8) (s : Usize) (node : U64)
    (hs : s.val + 16 ≤ sig.length) :
    b_slh_dsa_128.load_sibling z sig s node ⦃ z1 =>
      (b_slh_dsa_128.toBytes z1.val).take 23 = (b_slh_dsa_128.toBytes z.val).take 23 ∧
      BSlhDsa128.slice (b_slh_dsa_128.toBytes z1.val) 28 32 =
        withNode (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) s.val 16)
          (BSlhDsa128.slice (b_slh_dsa_128.toBytes z.val) (28 + 16 * (node.val % 2)) 16)
          (node.val % 2) ⦄ := by
  unfold b_slh_dsa_128.load_sibling
  rw [hN_eq]
  have hi_val : (node &&& 1#u64).val = node.val % 2 := u64_and_1_val node
  have hsib16 := slice_toBytes_len sig s.val 16 hs
  have hzl : (b_slh_dsa_128.toBytes z.val).length = 76 := by simp
  step*
  · have hiz : i.val = 0 := by scalar_tac
    have heven : node.val % 2 = 0 := by rw [← hi_val, ← i_post, hiz]
    apply spec_bind (put_toBytes s1 i2 sig s (by simp [s1_post, i2_post, i1_post]) hs)
    intro s2 ⟨hs2, hs2l⟩
    simp only [spec_ok]
    have hz1 : b_slh_dsa_128.toBytes (to_slice_mut_back s2).val =
        BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes z.val) 44 (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) s.val 16) := by
      rw [to_slice_mut_back_post, from_slice_val _ _ (by rw [hs2l]; simp [s1_post]), hs2, s1_post,
        i2_post, i1_post, BSlhDsa128.Loop.put]
    refine ⟨by rw [hz1, BSlhDsa128.Loop.take_writeAt _ _ _ _ (by omega) (by omega)], ?_⟩
    rw [hz1, heven, withNode_two_zero, show 28 + 16 * 0 = 28 from rfl,
      show (32 : Nat) = 16 + 16 from rfl, BSlhDsa128.slice, List.take_add, ← BSlhDsa128.slice, List.drop_drop, ← BSlhDsa128.slice,
      BSlhDsa128.Loop.slice_writeAt_before _ _ _ _ _ (by omega) (by omega),
      BSlhDsa128.Loop.slice_writeAt _ _ _ _ (by omega) (by omega),
      List.take_of_length_le hsib16.le]
  · have hinz : i.val ≠ 0 := by scalar_tac
    have hodd : node.val % 2 = 1 := by
      rw [i_post, hi_val] at hinz; omega
    apply spec_bind (put_2x8_toBytes s1 i1 sig s (by simp [s1_post, i1_post]) hs)
    intro s2 ⟨hs2, hs2l⟩
    simp only [spec_ok]
    have hz1 : b_slh_dsa_128.toBytes (to_slice_mut_back s2).val =
        BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes z.val) 28 (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) s.val 16) := by
      rw [to_slice_mut_back_post, from_slice_val _ _ (by rw [hs2l]; simp [s1_post]), hs2, s1_post,
        i1_post, BSlhDsa128.Loop.put]
    refine ⟨by rw [hz1, BSlhDsa128.Loop.take_writeAt _ _ _ _ (by omega) (by omega)], ?_⟩
    rw [hz1, hodd, withNode_two_one _ _ hsib16, show 28 + 16 * 1 = 44 from rfl,
      show (32 : Nat) = 16 + 16 from rfl, BSlhDsa128.slice, List.take_add, ← BSlhDsa128.slice, List.drop_drop, ← BSlhDsa128.slice,
      BSlhDsa128.Loop.slice_writeAt _ _ _ _ (by omega) (by omega),
      List.take_of_length_le hsib16.le,
      BSlhDsa128.Loop.slice_writeAt_after _ _ _ _ _ (by omega) (by omega)]

/-- `bin_top` sets `b7 = n as u8`, `b8 = (node >> 1) as u32`, and hashes `z[..60]` into `out[o..o+32]`. -/
theorem bin_top_spec [HashModel] (z : Array U8 76#usize) (n : Usize) (node : U64) (out : Slice U8)
    (o : Usize) (ho : o.val + 32 ≤ out.length) :
    b_slh_dsa_128.bin_top z n node out o ⦃ (z2, out1) =>
      (b_slh_dsa_128.toBytes z2.val).take 23 = (b_slh_dsa_128.toBytes z.val).take 23 ∧
      b_slh_dsa_128.toBytes out1.val = BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes out.val) o.val
        (HashModel.sha256 ((b_slh_dsa_128.toBytes z.val).take 23 ++ be (n.val % 256) 1 ++
          be (node.val / 2 % 2 ^ 32) 4 ++ BSlhDsa128.slice (b_slh_dsa_128.toBytes z.val) 28 32)).toList ∧
      out1.length = out.length ⦄ := by
  unfold b_slh_dsa_128.bin_top
  rw [hN_eq]
  step*
  apply spec_bind (set_b7_toBytes s i (by simp [s_post]))
  intro s1 ⟨hs1, hs1l⟩
  have hz1 : b_slh_dsa_128.toBytes (to_slice_mut_back s1).val = BSlhDsa128.Loop.setB7 (b_slh_dsa_128.toBytes z.val) i.val := by
    rw [to_slice_mut_back_post, from_slice_val _ _ (by rw [hs1l]; simp [s_post]), hs1, s_post]
  step*
  apply spec_bind (set_b8_toBytes s2 i2 (by simp [s2_post]))
  intro s3 ⟨hs3, hs3l⟩
  have hi_val : i.val = n.val % 256 := by rw [i_post, u8_cast_val]
  have hi1_val : i1.val = node.val / 2 := by rw [i1_post, Nat.shiftRight_eq_div_pow]
  have hi2_val : i2.val = node.val / 2 % 2 ^ 32 := by rw [i2_post, u32_cast_u64_val, hi1_val]
  have hz2 : b_slh_dsa_128.toBytes (to_slice_mut_back1 s3).val =
      BSlhDsa128.Loop.setB8 (BSlhDsa128.Loop.setB7 (b_slh_dsa_128.toBytes z.val) (n.val % 256)) (node.val / 2 % 2 ^ 32) := by
    rw [to_slice_mut_back1_post, from_slice_val _ _ (by rw [hs3l]; simp [s2_post]), hs3, s2_post,
      hz1, hi_val, hi2_val]
  obtain ⟨_, hz2_28, hz2_23, hz2_s⟩ :=
    BSlhDsa128.Loop.setB78 (b_slh_dsa_128.toBytes z.val) (n.val % 256) (node.val / 2 % 2 ^ 32) (by simp)
  step*
  apply spec_bind (sha256_to_toBytes s5 out o ho)
  intro out1 ⟨hout1, hout1l⟩
  simp only [spec_ok]
  have hs5 : b_slh_dsa_128.toBytes (s5.val.flatMap Slice.val) =
      (b_slh_dsa_128.toBytes z.val).take 23 ++ be (n.val % 256) 1 ++ be (node.val / 2 % 2 ^ 32) 4 ++
        BSlhDsa128.slice (b_slh_dsa_128.toBytes z.val) 28 32 := by
    rw [s5_post]
    have hmk : (Array.make 1#usize [s4]).to_slice.val = [s4] := by simp
    have hs4 : b_slh_dsa_128.toBytes s4.val = (b_slh_dsa_128.toBytes (to_slice_mut_back1 s3).val).take 60 := by
      rw [s4_post, list_slice_eq, i5_post, i4_post, i3_post, toBytes_slice]; simp [BSlhDsa128.slice]
    rw [hmk, flatMap_slice1, hs4, hz2, show (60 : Nat) = 28 + 32 from rfl, BSlhDsa128.Loop.take_add_slice,
      hz2_28, hz2_s 28 32 (Nat.le_refl _)]
  rw [hs5] at hout1
  exact ⟨by rw [hz2, hz2_23], hout1, hout1l⟩

/-- `bin_top_pair` hashes binary level `n` into the top child slot `(node >> 1) & 1` of `out_pair` and copies
the top-level sibling `sig[s..s+16]` into the opposite slot, so `out_pair[..32]` is the folded root-child pair. -/
theorem bin_top_pair_spec [HashModel] (z : Array U8 76#usize) (n : Usize) (node : U64)
    (sig : Slice U8) (s : Usize) (out_pair : Array U8 48#usize) (hs : s.val + 16 ≤ sig.length) :
    b_slh_dsa_128.bin_top_pair z n node sig s out_pair ⦃ (z1, out_pair2) =>
      (b_slh_dsa_128.toBytes z1.val).take 23 = (b_slh_dsa_128.toBytes z.val).take 23 ∧
      (b_slh_dsa_128.toBytes out_pair2.val).take 32 =
        withNode (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) s.val 16)
          (trunc ((b_slh_dsa_128.toBytes z.val).take 23 ++ be (n.val % 256) 1 ++
            be (node.val / 2 % 2 ^ 32) 4 ++ BSlhDsa128.slice (b_slh_dsa_128.toBytes z.val) 28 32))
          (node.val / 2 % 2) ⦄ := by
  unfold b_slh_dsa_128.bin_top_pair
  rw [hN_eq]
  have hsib16 := slice_toBytes_len sig s.val 16 hs
  step*
  · have hi_val : i.val = node.val / 2 := by rw [i_post, Nat.shiftRight_eq_div_pow]
    have hi1z : i1.val = 0 := by scalar_tac
    have heven : node.val / 2 % 2 = 0 := by rw [← hi_val, ← u64_and_1_val i, ← i1_post, hi1z]
    apply spec_bind (bin_top_spec z n node s1 0#usize (by simp [s1_post]))
    rintro ⟨z1, s2⟩ ⟨hz1, hs2, hs2l⟩
    have hop1 : b_slh_dsa_128.toBytes (to_slice_mut_back s2).val = b_slh_dsa_128.toBytes s2.val := by
      rw [to_slice_mut_back_post, from_slice_val _ _ (by rw [hs2l]; simp [s1_post])]
    step*
    apply spec_bind (put_2x8_le_toBytes s3 16#usize sig s (by simp [s3_post]) hs)
    intro s4 ⟨hs4, hs4l⟩
    simp only [spec_ok]
    have hop2 : b_slh_dsa_128.toBytes (to_slice_mut_back1 s4).val =
        BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes s2.val) 16 (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) s.val 16) := by
      rw [to_slice_mut_back1_post, from_slice_val _ _ (by rw [hs4l]; simp [s3_post]), hs4, s3_post, hop1, BSlhDsa128.Loop.put]
      rfl
    refine ⟨hz1, ?_⟩
    have htake : (b_slh_dsa_128.toBytes (to_slice_mut_back1 s4).val).take 32 =
        BSlhDsa128.slice (b_slh_dsa_128.toBytes (to_slice_mut_back1 s4).val) 0 32 := by simp [BSlhDsa128.slice]
    have hs1l : (b_slh_dsa_128.toBytes s1.val).length = 48 := by simp [s1_post]
    have h0v : (0#usize).val = 0 := rfl
    rw [h0v] at hs2
    rw [htake, hop2, hs2, heven, withNode_two_zero,
      write_hash_then_sib_even _ _ _ 0 (by omega) (by simp) hsib16]
    rfl
  · have hi_val : i.val = node.val / 2 := by rw [i_post, Nat.shiftRight_eq_div_pow]
    have hi1nz : i1.val ≠ 0 := by scalar_tac
    have hodd : node.val / 2 % 2 = 1 := by
      rw [i1_post, u64_and_1_val, hi_val] at hi1nz; omega
    apply spec_bind (bin_top_spec z n node s1 16#usize (by simp [s1_post]))
    rintro ⟨z1, s2⟩ ⟨hz1, hs2, hs2l⟩
    have hop1 : b_slh_dsa_128.toBytes (to_slice_mut_back s2).val = b_slh_dsa_128.toBytes s2.val := by
      rw [to_slice_mut_back_post, from_slice_val _ _ (by rw [hs2l]; simp [s1_post])]
    step*
    apply spec_bind (put_2x8_toBytes s3 0#usize sig s (by simp [s3_post]) hs)
    intro s4 ⟨hs4, hs4l⟩
    simp only [spec_ok]
    have hop2 : b_slh_dsa_128.toBytes (to_slice_mut_back1 s4).val =
        BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes s2.val) 0 (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) s.val 16) := by
      rw [to_slice_mut_back1_post, from_slice_val _ _ (by rw [hs4l]; simp [s3_post]), hs4, s3_post, hop1, BSlhDsa128.Loop.put]
      rfl
    refine ⟨hz1, ?_⟩
    have htake : (b_slh_dsa_128.toBytes (to_slice_mut_back1 s4).val).take 32 =
        BSlhDsa128.slice (b_slh_dsa_128.toBytes (to_slice_mut_back1 s4).val) 0 32 := by simp [BSlhDsa128.slice]
    have hs1l : (b_slh_dsa_128.toBytes s1.val).length = 48 := by simp [s1_post]
    have h16v : (16#usize).val = 16 := rfl
    rw [h16v] at hs2
    rw [htake, hop2, hs2, hodd, withNode_two_one _ _ hsib16,
      write_hash_then_sib_odd _ _ _ 0 (by omega) (by simp) hsib16]
    rfl

end BSlhDsa128.Refine
