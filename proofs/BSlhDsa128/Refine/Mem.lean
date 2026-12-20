import BSlhDsa128.Extracted.Funs
import BSlhDsa128.Refine.Adrs
import BSlhDsa128.Loop.Buffer

/-! # Refinement: memory, buffer, and paired-address leaf helpers

Total-correctness specifications for the leaf buffer helpers of `verify/src/lib.rs`:
- `put`, `put_2x8`, and `put_2x8_le`: all three copy 16 bytes from `src[so..so+16]` into `dst[o..o+16]`
  and leave every other byte of `dst` unchanged (refining `BSlhDsa128.Loop.put`);
- `halves`: splits the 152-byte paired buffer `xy` into two 76-byte halves `(x, y)` and recombines them
  by concatenation;
- `set_adrs2`: writes the same 12-byte ADRS into both 76-byte halves of `xy`.

Also provides reusable `@[step]` lemmas for `hash.PREFIX`, `NB`, `TryFrom` slice-to-array conversions,
and `Result.unwrap.mut`. -/

open Aeneas Aeneas.Std Result WP

namespace BSlhDsa128.Refine

theorem hN_eq : b_slh_dsa_128.hash.N = 16#usize := by unfold b_slh_dsa_128.hash.N; rfl

theorem prefix_spec : b_slh_dsa_128.hash.PREFIX ⦃ r => r.val = 28 ⦄ := by
  unfold b_slh_dsa_128.hash.PREFIX
  rw [hN_eq]
  step*

theorem nb_spec : b_slh_dsa_128.NB ⦃ r => r.val = 76 ⦄ := by
  unfold b_slh_dsa_128.NB
  rw [hN_eq]
  step*
  apply spec_bind prefix_spec
  intro p hp
  step*

theorem tryFromShared_spec {T : Type _} (N : Usize) (s : Slice T) (h : s.length = N.val) :
    core.array.TryFromSharedArraySlice.try_from N s ⦃ r =>
      r = core.result.Result.Ok (Array.from s.val (by scalar_tac)) ⦄ := by
  unfold core.array.TryFromSharedArraySlice.try_from
  have hlen : s.len = N := by apply UScalar.eq_of_val_eq; simpa [Slice.len] using h
  rw [dite_eq_left hlen]
  simp only [spec_ok]

theorem tryFromMut_spec {T : Type _} (N : Usize) (s : Slice T) (h : s.length = N.val) :
    core.array.TryFromMutArraySlice.try_from N s ⦃ (r, back) =>
      r = core.result.Result.Ok (Array.from s.val (by scalar_tac)) ∧
      ∀ a : Array T N, (back (core.result.Result.Ok a)).val = a.val ⦄ := by
  unfold core.array.TryFromMutArraySlice.try_from
  have hlen : s.len = N := by apply UScalar.eq_of_val_eq; simpa [Slice.len] using h
  rw [dite_eq_left hlen]
  simp only [spec_ok]
  refine ⟨rfl, ?_⟩
  intro a
  have ha : a.length = s.length := by simp [h]
  simp [ha]

theorem unwrap_mut_spec {T E : Type _} (inst : core.fmt.Debug E) (r : core.result.Result T E)
    (v : T) (h : r = core.result.Result.Ok v) :
    core.result.Result.unwrap.mut inst r ⦃ (x, back) =>
      x = v ∧ ∀ x', back x' = core.result.Result.Ok x' ⦄ := by
  subst h
  simp [core.result.Result.unwrap.mut, spec_ok]

attribute [step] prefix_spec nb_spec tryFromShared_spec tryFromMut_spec unwrap_mut_spec

/-- `List.slice a b l` equals `(l.drop a).take (b - a)`. -/
theorem list_slice_eq {α} (l : List α) (a b : Nat) :
    l.slice a b = (l.drop a).take (b - a) := rfl

theorem toBytes_setSlice! (s s' : List U8) (o : Nat) (h : o + s'.length ≤ s.length) :
    b_slh_dsa_128.toBytes (s.setSlice! o s') = BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes s) o (b_slh_dsa_128.toBytes s') := by
  rw [setSlice!_eq s s' o h]
  simp [b_slh_dsa_128.toBytes, BSlhDsa128.Loop.writeAt, List.map_take, List.map_drop]

theorem toBytes_slice (s : List U8) (so n : Nat) :
    b_slh_dsa_128.toBytes ((s.drop so).take n) = BSlhDsa128.slice (b_slh_dsa_128.toBytes s) so n := by
  simp [b_slh_dsa_128.toBytes, BSlhDsa128.slice, List.map_take, List.map_drop]

/-- `put` copies 16 bytes from `src[so..so+16]` into `dst[o..o+16]` and leaves all other bytes unchanged. -/
theorem put_spec (dst : Slice U8) (o : Usize) (src : Slice U8) (so : Usize)
    (ho : o.val + 16 ≤ dst.length) (hso : so.val + 16 ≤ src.length) :
    b_slh_dsa_128.put dst o src so ⦃ r =>
      r.val = dst.val.take o.val ++ (src.val.drop so.val).take 16 ++ dst.val.drop (o.val + 16) ∧
      r.length = dst.length ⦄ := by
  unfold b_slh_dsa_128.put
  rw [hN_eq]
  have hmaxd : dst.length ≤ Usize.max := dst.property
  have hmaxs : src.length ≤ Usize.max := src.property
  step*
  have hs1 : s1.val = (src.val.drop so.val).take 16 := by
    rw [s1_post, list_slice_eq, i1_post]; simp
  have hs1_len : s1.val.length = 16 := by rw [hs1]; simp; scalar_tac
  rw [s2_post, s_post2, Slice.setSlice!_val, setSlice!_eq _ _ _ (by rw [hs1_len]; scalar_tac), hs1,
    show ((src.val.drop so.val).take 16).length = 16 by simp; scalar_tac]
  exact ⟨rfl, by simp⟩

/-- `put` refines `BSlhDsa128.Loop.put`. -/
theorem put_toBytes (dst : Slice U8) (o : Usize) (src : Slice U8) (so : Usize)
    (ho : o.val + 16 ≤ dst.length) (hso : so.val + 16 ≤ src.length) :
    b_slh_dsa_128.put dst o src so ⦃ r =>
      b_slh_dsa_128.toBytes r.val = BSlhDsa128.Loop.put (b_slh_dsa_128.toBytes dst.val) o.val (b_slh_dsa_128.toBytes src.val) so.val ∧
      r.length = dst.length ⦄ := by
  apply spec_mono (put_spec dst o src so ho hso)
  intro r ⟨hr, hlen⟩
  refine ⟨?_, hlen⟩
  rw [hr]
  simp only [b_slh_dsa_128.toBytes, List.map_append, List.map_take, List.map_drop, BSlhDsa128.Loop.put,
    BSlhDsa128.Loop.writeAt, BSlhDsa128.slice]
  have hsl : src.val.length = src.length := rfl
  have h16 : (((src.val.map fun b => UInt8.ofBitVec b.bv).drop so.val).take 16).length = 16 := by
    rw [List.length_take, List.length_drop, List.length_map, hsl]; omega
  rw [h16]

/-- Writing 8 bytes at `o` then 8 bytes at `o + 8` writes all 16 bytes at `o`. -/
private theorem write_two_8 {α} (d a b : List α) (o : Nat) (ha : a.length = 8) (hb : b.length = 8)
    (ho : o + 16 ≤ d.length) :
    (d.setSlice! o a).setSlice! (o + 8) b = d.take o ++ (a ++ b) ++ d.drop (o + 16) := by
  have hd1 : d.setSlice! o a = d.take o ++ a ++ d.drop (o + 8) := by
    rw [setSlice!_eq _ _ _ (by omega), ha]
  have hlen1 : (d.setSlice! o a).length = d.length := List.length_setSlice! ..
  rw [setSlice!_eq _ _ _ (by omega), hd1, hb]
  have ht1 : (d.take o).length = o := by simp; omega
  have hlenA : (d.take o ++ a).length = o + 8 := by simp [ht1, ha]
  have htake : (d.take o ++ a ++ d.drop (o + 8)).take (o + 8) = d.take o ++ a :=
    List.take_left' hlenA
  have hdrop : (d.take o ++ a ++ d.drop (o + 8)).drop (o + 8 + 8) = d.drop (o + 16) := by
    rw [List.drop_append, hlenA, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop]
    congr 1; omega
  rw [htake, hdrop]
  simp [List.append_assoc]

/-- `put_2x8` computes the exact same 16-byte copy as `put`. -/
theorem put_2x8_spec (dst : Slice U8) (o : Usize) (src : Slice U8) (so : Usize)
    (ho : o.val + 16 ≤ dst.length) (hso : so.val + 16 ≤ src.length) :
    b_slh_dsa_128.put_2x8 dst o src so ⦃ r =>
      r.val = dst.val.take o.val ++ (src.val.drop so.val).take 16 ++ dst.val.drop (o.val + 16) ∧
      r.length = dst.length ⦄ := by
  unfold b_slh_dsa_128.put_2x8
  have hmaxd : dst.length ≤ Usize.max := dst.property
  have hmaxs : src.length ≤ Usize.max := src.property
  step*
  have ha : s1.val = (src.val.drop so.val).take 8 := by
    rw [s1_post, list_slice_eq, i1_post]; simp
  have hb : s4.val = (src.val.drop (so.val + 8)).take 8 := by
    rw [s4_post, list_slice_eq, i1_post, i3_post]; simp
  have hab : s1.val ++ s4.val = (src.val.drop so.val).take 16 := by
    rw [ha, hb, show (16 : Nat) = 8 + 8 from rfl, List.take_add, List.drop_drop]
  have ha_len : s1.val.length = 8 := by rw [ha]; simp; scalar_tac
  have hb_len : s4.val.length = 8 := by rw [hb]; simp; scalar_tac
  have hval : (index_mut_back1 s5).val =
      dst.val.take o.val ++ (src.val.drop so.val).take 16 ++ dst.val.drop (o.val + 16) := by
    rw [s3_post2, s_post2, Slice.setSlice!_val, Slice.setSlice!_val, s5_post, s2_post, i_post,
      write_two_8 dst.val s1.val s4.val o.val ha_len hb_len (by scalar_tac), hab]
  refine ⟨hval, ?_⟩
  change (index_mut_back1 s5).val.length = dst.length
  rw [s3_post2, s_post2, Slice.setSlice!_val, Slice.setSlice!_val, List.length_setSlice!, List.length_setSlice!]

/-- Roundtrip `u64::to_le_bytes (u64::from_le_bytes x) = x`. -/
theorem to_le_from_le_val (x : Array U8 8#usize) :
    (core.num.U64.to_le_bytes (core.num.U64.from_le_bytes x)).val = x.val := by
  have hl : x.val.length = 8 := by simp
  set u := core.num.U64.from_le_bytes x
  have hu_bv : u.bv = BitVec.cast (by simp [hl]) (BitVec.fromLEBytes (x.val.map UScalar.bv)) := rfl
  have hle_len : u.bv.toLEBytes.length = 8 := by
    simp [BitVec.toLEBytes_length]
  unfold core.num.U64.to_le_bytes
  rw [Array.from_val]
  apply List.ext_getElem
  · simp [hle_len, hl]
  · intro i hi1 hi2
    have hi8 : i < 8 := by omega
    simp only [List.getElem_map]
    have hbv : u.bv.toLEBytes[i]'(by omega) = x.val[i].bv := by
      apply BitVec.eq_of_getElem_eq
      intro j hj
      rw [BitVec.getElem_toLEBytes_eq_getElem u.bv i j (by omega) hj (by omega),
        hu_bv, BitVec.getElem_cast, BitVec.fromLEBytes_getElem _ (8 * i + j) (by simp [hl]; omega)]
      have hdiv : (8 * i + j) / 8 = i := by omega
      have hmod : (8 * i + j) % 8 = j := by omega
      simp only [List.getElem_map, hdiv, hmod]
      rfl
    cases hx : x.val[i] with
    | mk bv =>
      rw [hx] at hbv
      exact congrArg (@UScalar.mk .U8) hbv

private theorem list8_slice (s : List U8) (so : Nat) (h : so + 8 ≤ s.length) :
    (s.drop so).take 8 =
      [s[so]!, s[so + 1]!, s[so + 2]!, s[so + 3]!, s[so + 4]!, s[so + 5]!, s[so + 6]!, s[so + 7]!] := by
  have hlen : ((s.drop so).take 8).length = 8 := by simp; omega
  have h8 : ∀ l : List U8, l.length = 8 →
      l = [l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!, l[6]!, l[7]!] := by
    intro l hl; match l, hl with | [_, _, _, _, _, _, _, _], _ => rfl
  rw [h8 _ hlen]
  simp [getElem!_pos, show so < s.length by omega, show so + 1 < s.length by omega,
    show so + 2 < s.length by omega, show so + 3 < s.length by omega,
    show so + 4 < s.length by omega, show so + 5 < s.length by omega,
    show so + 6 < s.length by omega, show so + 7 < s.length by omega]

private theorem uadd_spec (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    (x + y) ⦃ z => z.val = x.val + y.val ⦄ := by
  step*

private theorem sidx_spec (s : Slice U8) (i : Usize) (h : i.val < s.length) :
    Slice.index_usize s i ⦃ b => b = s.val[i.val]! ⦄ := by
  step*
  rw [b_post, getElem!_pos s.val i.val h]

/-- `put_2x8_le` computes the exact same 16-byte copy as `put`. -/
theorem put_2x8_le_spec (dst : Slice U8) (o : Usize) (src : Slice U8) (so : Usize)
    (ho : o.val + 16 ≤ dst.length) (hso : so.val + 16 ≤ src.length) :
    b_slh_dsa_128.put_2x8_le dst o src so ⦃ r =>
      r.val = dst.val.take o.val ++ (src.val.drop so.val).take 16 ++ dst.val.drop (o.val + 16) ∧
      r.length = dst.length ⦄ := by
  unfold b_slh_dsa_128.put_2x8_le
  have hmaxd : dst.length ≤ Usize.max := dst.property
  have hmaxs : src.length ≤ Usize.max := src.property
  have hsl : src.val.length = src.length := rfl
  -- Read first 8 bytes into `a`
  apply spec_bind (sidx_spec src so (by omega)); intro b0 hb0
  apply spec_bind (uadd_spec so 1#usize (by simp; omega)); intro j1 hj1
  apply spec_bind (sidx_spec src j1 (by rw [hj1]; simp; omega)); intro b1 hb1; rw [hj1] at hb1; clear j1 hj1
  apply spec_bind (uadd_spec so 2#usize (by simp; omega)); intro j2 hj2
  apply spec_bind (sidx_spec src j2 (by rw [hj2]; simp; omega)); intro b2 hb2; rw [hj2] at hb2; clear j2 hj2
  apply spec_bind (uadd_spec so 3#usize (by simp; omega)); intro j3 hj3
  apply spec_bind (sidx_spec src j3 (by rw [hj3]; simp; omega)); intro b3 hb3; rw [hj3] at hb3; clear j3 hj3
  apply spec_bind (uadd_spec so 4#usize (by simp; omega)); intro j4 hj4
  apply spec_bind (sidx_spec src j4 (by rw [hj4]; simp; omega)); intro b4 hb4; rw [hj4] at hb4; clear j4 hj4
  apply spec_bind (uadd_spec so 5#usize (by simp; omega)); intro j5 hj5
  apply spec_bind (sidx_spec src j5 (by rw [hj5]; simp; omega)); intro b5 hb5; rw [hj5] at hb5; clear j5 hj5
  apply spec_bind (uadd_spec so 6#usize (by simp; omega)); intro j6 hj6
  apply spec_bind (sidx_spec src j6 (by rw [hj6]; simp; omega)); intro b6 hb6; rw [hj6] at hb6; clear j6 hj6
  apply spec_bind (uadd_spec so 7#usize (by simp; omega)); intro j7 hj7
  apply spec_bind (sidx_spec src j7 (by rw [hj7]; simp; omega)); intro b7 hb7; rw [hj7] at hb7; clear j7 hj7
  apply spec_bind (show lift (core.num.U64.from_le_bytes (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7]))
    ⦃ a => a = core.num.U64.from_le_bytes (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7]) ⦄ by
      simp [lift, spec_ok])
  intro a ha
  -- Read next 8 bytes into `b`
  apply spec_bind (uadd_spec so 8#usize (by simp; omega)); intro j8 hj8
  apply spec_bind (sidx_spec src j8 (by rw [hj8]; simp; omega)); intro b8 hb8; rw [hj8] at hb8; clear j8 hj8
  apply spec_bind (uadd_spec so 9#usize (by simp; omega)); intro j9 hj9
  apply spec_bind (sidx_spec src j9 (by rw [hj9]; simp; omega)); intro b9 hb9; rw [hj9] at hb9; clear j9 hj9
  apply spec_bind (uadd_spec so 10#usize (by simp; omega)); intro j10 hj10
  apply spec_bind (sidx_spec src j10 (by rw [hj10]; simp; omega)); intro b10 hb10; rw [hj10] at hb10; clear j10 hj10
  apply spec_bind (uadd_spec so 11#usize (by simp; omega)); intro j11 hj11
  apply spec_bind (sidx_spec src j11 (by rw [hj11]; simp; omega)); intro b11 hb11; rw [hj11] at hb11; clear j11 hj11
  apply spec_bind (uadd_spec so 12#usize (by simp; omega)); intro j12 hj12
  apply spec_bind (sidx_spec src j12 (by rw [hj12]; simp; omega)); intro b12 hb12; rw [hj12] at hb12; clear j12 hj12
  apply spec_bind (uadd_spec so 13#usize (by simp; omega)); intro j13 hj13
  apply spec_bind (sidx_spec src j13 (by rw [hj13]; simp; omega)); intro b13 hb13; rw [hj13] at hb13; clear j13 hj13
  apply spec_bind (uadd_spec so 14#usize (by simp; omega)); intro j14 hj14
  apply spec_bind (sidx_spec src j14 (by rw [hj14]; simp; omega)); intro b14 hb14; rw [hj14] at hb14; clear j14 hj14
  apply spec_bind (uadd_spec so 15#usize (by simp; omega)); intro j15 hj15
  apply spec_bind (sidx_spec src j15 (by rw [hj15]; simp; omega)); intro b15 hb15; rw [hj15] at hb15; clear j15 hj15
  apply spec_bind (show lift (core.num.U64.from_le_bytes (Array.make 8#usize [b8, b9, b10, b11, b12, b13, b14, b15]))
    ⦃ b => b = core.num.U64.from_le_bytes (Array.make 8#usize [b8, b9, b10, b11, b12, b13, b14, b15]) ⦄ by
      simp [lift, spec_ok])
  intro b hb
  have ha_slice : (core.num.U64.to_le_bytes a).val = (src.val.drop so.val).take 8 := by
    rw [ha, to_le_from_le_val, list8_slice src.val so.val (by omega)]
    change [b0, b1, b2, b3, b4, b5, b6, b7] = _
    simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  have hb_slice : (core.num.U64.to_le_bytes b).val = (src.val.drop (so.val + 8)).take 8 := by
    rw [hb, to_le_from_le_val, list8_slice src.val (so.val + 8) (by omega)]
    change [b8, b9, b10, b11, b12, b13, b14, b15] = _
    simp [hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, Nat.add_assoc]
  clear hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 ha hb
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
  step*
  have ha_eq : a1.val = (src.val.drop so.val).take 8 := by
    have h1 : a1.val = (core.num.U64.to_le_bytes a).val := by
      rw [a1_post]; unfold core.num.U64.to_le_bytes; rw [Array.from_val]
    rw [h1, ha_slice]
  have hb_eq : a2.val = (src.val.drop (so.val + 8)).take 8 := by
    have h1 : a2.val = (core.num.U64.to_le_bytes b).val := by
      rw [a2_post]; unfold core.num.U64.to_le_bytes; rw [Array.from_val]
    rw [h1, hb_slice]
  have hab : a1.val ++ a2.val = (src.val.drop so.val).take 16 := by
    rw [ha_eq, hb_eq, show (16 : Nat) = 8 + 8 from rfl, List.take_add, List.drop_drop]
  have ha_len : a1.val.length = 8 := by simp
  have hb_len : a2.val.length = 8 := by simp
  have hval : (index_mut_back1 s5).val =
      dst.val.take o.val ++ (src.val.drop so.val).take 16 ++ dst.val.drop (o.val + 16) := by
    rw [s3_post2, s_post2, Slice.setSlice!_val, Slice.setSlice!_val, s5_post, s4_post, s2_post, s1_post,
      i31_post]
    have hs1v : a1.to_slice.val = a1.val := by simp
    have hs2v : a2.to_slice.val = a2.val := by simp
    rw [hs1v, hs2v, write_two_8 dst.val a1.val a2.val o.val ha_len hb_len (by scalar_tac), hab]
  refine ⟨hval, ?_⟩
  change (index_mut_back1 s5).val.length = dst.length
  rw [s3_post2, s_post2, Slice.setSlice!_val, Slice.setSlice!_val, List.length_setSlice!, List.length_setSlice!]

/-- `halves` never panics, splits `xy` into its two 76-byte halves, and recombines them by concatenation. -/
theorem halves_spec (xy : Array U8 152#usize) :
    b_slh_dsa_128.halves xy ⦃ ((x, y), back) =>
      x.val = xy.val.take 76 ∧ y.val = xy.val.drop 76 ∧
      ∀ (x' y' : Array U8 76#usize), (back (x', y')).val = x'.val ++ y'.val ⦄ := by
  unfold b_slh_dsa_128.halves
  step*
  refine ⟨by rw [a_post, Array.from_val, x_post2, s_post, i_post],
    by rw [a1_post, Array.from_val, x_post3, s_post, i_post], ?_⟩
  intro x' y'
  have h1 : (try_from_back (unwrap_back x')).val = x'.val := by rw [a_post1, r_post1]
  have h2 : (try_from_back1 (unwrap_back1 y')).val = y'.val := by rw [a1_post1, r1_post1]
  have hx'l : x'.val.length = 76 := by simp
  have hy'l : y'.val.length = 76 := by simp
  have h1l : (try_from_back (unwrap_back x')).length = 76 := by
    change (try_from_back _).val.length = 76; rw [h1, hx'l]
  have h2l : (try_from_back1 (unwrap_back1 y')).length = 76 := by
    change (try_from_back1 _).val.length = 76; rw [h2, hy'l]
  have hsp := (x_post4 (try_from_back (unwrap_back x')) (try_from_back1 (unwrap_back1 y'))
    (by rw [h1l, i_post]) (by rw [h2l, i_post]; simp [s_post])).1
  have hspl : (split_at_mut_back (try_from_back (unwrap_back x'), try_from_back1 (unwrap_back1 y'))).length = 152 := by
    change (split_at_mut_back _).val.length = 152; rw [hsp, List.length_append, h1, h2, hx'l, hy'l]
  rw [to_slice_mut_back_post]
  have hfrom : (xy.from_slice (split_at_mut_back (try_from_back (unwrap_back x'), try_from_back1 (unwrap_back1 y')))).val =
      (split_at_mut_back (try_from_back (unwrap_back x'), try_from_back1 (unwrap_back1 y'))).val := by
    simp [Array.from_slice, hspl]
  rw [hfrom, hsp, h1, h2]

/-- `set_adrs2` never panics and writes the same 12-byte ADRS into bytes `16..28` of both 76-byte halves of `xy`. -/
theorem set_adrs2_spec (xy : Array U8 152#usize) (typ layer : U8) (index : U64) :
    b_slh_dsa_128.set_adrs2 xy typ layer index ⦃ r =>
      r.val.take 76 = xy.val.take 16 ++ [typ, layer] ++ (core.num.U64.to_be_bytes index).val.drop 3 ++
        [0#u8, 0#u8, 0#u8, 0#u8, 0#u8] ++ (xy.val.take 76).drop 28 ∧
      r.val.drop 76 = (xy.val.drop 76).take 16 ++ [typ, layer] ++ (core.num.U64.to_be_bytes index).val.drop 3 ++
        [0#u8, 0#u8, 0#u8, 0#u8, 0#u8] ++ (xy.val.drop 76).drop 28 ⦄ := by
  unfold b_slh_dsa_128.set_adrs2
  step*
  have hs_len : 28 ≤ s.length := by scalar_tac
  apply spec_bind (set_adrs_spec s typ layer index hs_len)
  intro s1 hs1
  have hs1_len : s1.val.length = 76 := by
    rw [hs1]; simp; scalar_tac
  have hxy_len : xy.val.length = 152 := by simp
  have hxy1 : (index_mut_back s1).val = s1.val ++ xy.val.drop 76 := by
    rw [s_post2, setSlice!_eq _ _ _ (by rw [hs1_len, hxy_len]; omega), hs1_len]
    simp
  step*
  have hs2_len : 28 ≤ s2.length := by scalar_tac
  apply spec_bind (set_adrs_spec s2 typ layer index hs2_len)
  intro s3 hs3
  have hs3_len : s3.val.length = 76 := by
    rw [hs3]; simp; scalar_tac
  have hs2_eq : s2.val = xy.val.drop 76 := by
    rw [s2_post, hxy1, i_post, List.drop_left' hs1_len]
  have hs_eq : s.val = xy.val.take 76 := by
    rw [s_post, list_slice_eq, i_post]; simp
  have hxy1_len : (index_mut_back s1).val.length = 152 := by simp
  have hres : (index_mut_back1 s3).val = s1.val ++ s3.val := by
    rw [s2_post2, i_post, setSlice!_eq _ _ _ (by rw [hs3_len, hxy1_len]), hs3_len,
      hxy1, List.take_left' hs1_len, show 76 + 76 = 152 from rfl,
      List.drop_eq_nil_of_le (by rw [List.length_append, hs1_len, List.length_drop, hxy_len]),
      List.append_nil]
  simp only [spec_ok]
  rw [hres, List.take_left' hs1_len, List.drop_left' hs1_len, hs1, hs3, hs_eq, hs2_eq]
  simp [List.take_take]

/-- `toBytes` view of `set_adrs2`: both 76-byte halves have their first 16 bytes preserved, bytes `16..28`
set to `be typ 1 ++ be layer 1 ++ be index 5 ++ be 0 5`, and bytes `28..76` preserved. -/
theorem set_adrs2_toBytes (xy : Array U8 152#usize) (typ layer : U8) (index : U64) :
    b_slh_dsa_128.set_adrs2 xy typ layer index ⦃ r =>
      b_slh_dsa_128.toBytes (r.val.take 76) =
        b_slh_dsa_128.toBytes (xy.val.take 16) ++
          (be typ.val 1 ++ be layer.val 1 ++ be index.val 5 ++ be 0 1 ++ be 0 4) ++
          b_slh_dsa_128.toBytes ((xy.val.take 76).drop 28) ∧
      b_slh_dsa_128.toBytes (r.val.drop 76) =
        b_slh_dsa_128.toBytes ((xy.val.drop 76).take 16) ++
          (be typ.val 1 ++ be layer.val 1 ++ be index.val 5 ++ be 0 1 ++ be 0 4) ++
          b_slh_dsa_128.toBytes ((xy.val.drop 76).drop 28) ⦄ := by
  apply spec_mono (set_adrs2_spec xy typ layer index)
  intro r ⟨h1, h2⟩
  have hmid : b_slh_dsa_128.toBytes ([typ, layer] ++ (core.num.U64.to_be_bytes index).val.drop 3 ++
      [0#u8, 0#u8, 0#u8, 0#u8, 0#u8]) =
      be typ.val 1 ++ be layer.val 1 ++ be index.val 5 ++ be 0 1 ++ be 0 4 := by
    have h0 : b_slh_dsa_128.toBytes [0#u8] = be 0 1 := toBytes_one 0#u8
    have ht : b_slh_dsa_128.toBytes [typ] = be typ.val 1 := toBytes_one typ
    have hl : b_slh_dsa_128.toBytes [layer] = be layer.val 1 := toBytes_one layer
    have hdrop : b_slh_dsa_128.toBytes ((core.num.U64.to_be_bytes index).val.drop 3) = be index.val 5 := by
      simp only [b_slh_dsa_128.toBytes, List.map_drop]
      have := toBytes_u64 index
      simp only [b_slh_dsa_128.toBytes] at this
      rw [this, show (8 : Nat) = 3 + 5 from rfl, be_drop]
    have hz : b_slh_dsa_128.toBytes [0#u8, 0#u8, 0#u8, 0#u8, 0#u8] = be 0 1 ++ be 0 4 := by
      decide
    simp only [b_slh_dsa_128.toBytes, List.map_append] at hdrop hz ⊢
    rw [hdrop, hz]
    have htl : b_slh_dsa_128.toBytes [typ, layer] = be typ.val 1 ++ be layer.val 1 := by
      simp only [b_slh_dsa_128.toBytes, List.map_cons, List.map_nil] at ht hl ⊢
      rw [← List.singleton_append (x := UInt8.ofBitVec typ.bv), ht, hl]
    simpa [b_slh_dsa_128.toBytes, List.append_assoc] using congrArg (· ++ be index.val 5 ++ be 0 1 ++ be 0 4) htl
  have hto : ∀ a b c : List U8, b_slh_dsa_128.toBytes (a ++ b ++ c) =
      b_slh_dsa_128.toBytes a ++ b_slh_dsa_128.toBytes b ++ b_slh_dsa_128.toBytes c := by
    intro a b c; simp [b_slh_dsa_128.toBytes]
  constructor
  · rw [h1, show xy.val.take 16 ++ [typ, layer] ++ (core.num.U64.to_be_bytes index).val.drop 3 ++
        [0#u8, 0#u8, 0#u8, 0#u8, 0#u8] ++ (xy.val.take 76).drop 28 =
      xy.val.take 16 ++ ([typ, layer] ++ (core.num.U64.to_be_bytes index).val.drop 3 ++
        [0#u8, 0#u8, 0#u8, 0#u8, 0#u8]) ++ (xy.val.take 76).drop 28 by simp [List.append_assoc],
      hto, hmid]
  · rw [h2, show (xy.val.drop 76).take 16 ++ [typ, layer] ++ (core.num.U64.to_be_bytes index).val.drop 3 ++
        [0#u8, 0#u8, 0#u8, 0#u8, 0#u8] ++ (xy.val.drop 76).drop 28 =
      (xy.val.drop 76).take 16 ++ ([typ, layer] ++ (core.num.U64.to_be_bytes index).val.drop 3 ++
        [0#u8, 0#u8, 0#u8, 0#u8, 0#u8]) ++ (xy.val.drop 76).drop 28 by simp [List.append_assoc],
      hto, hmid]

end BSlhDsa128.Refine
