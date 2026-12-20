import BSlhDsa128.Extracted.Sign.Funs
import BSlhDsa128.Refine.Adrs
import BSlhDsa128.Refine.Verify

/-! # Refinement: the Aeneas-translated SHA-256 lanes core of the signer (`sign/src/lanes.rs`)

Proves total correctness of all 7 functions (plus `lanes::IV`) extracted from `sign/src/lanes.rs`
by `proofs/scripts/extract.sh` (`BSlhDsa128/Extracted/Sign/{Types,Funs}.lean`), against
`BSlhDsa128.Sha256`:
`lanes.State.{new, update, finish, search}`, `lanes.hash4`, `lanes.block44`, `lanes.step`. -/

open Aeneas Aeneas.Std Result WP
open b_slh_dsa_128_sign

set_option linter.unusedVariables false
set_option linter.dupNamespace false
set_option linter.concreteInstances false

namespace BSlhDsa128.Refine

private abbrev u4 : Usize := 4#usize
private abbrev u8 : Usize := 8#usize
private abbrev u16 : Usize := 16#usize
private abbrev u64 : Usize := 64#usize

theorem spec_exists {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ x, m = Result.ok x ∧ P x := by
  cases m with
  | ret x => rw [spec_ok] at h; exact ⟨x, rfl, h⟩
  | vis _ _ => simp [spec_vis] at h
  | div => simp [spec_div] at h

theorem ok_inj {α : Type _} {x y : α} (h : Result.ok x = Result.ok y) : x = y := by
  have h1 : Result.ok x ⦃ z => z = y ⦄ := by rw [h, spec_ok]
  rwa [spec_ok] at h1

private theorem array_repeat_128_val :
    (Array.repeat 128#usize 0#u8).val = List.replicate 128 0#u8 := by
  simp [Array.repeat]

private theorem stateDigest_compress_congr {s1 s2 : _root_.Array UInt32} {b1 b2 : List UInt8}
    (hs : s1 = s2) (hb : b1 = b2) :
    BSlhDsa128.Sha256.stateDigest (BSlhDsa128.Sha256.compress s1 b1) =
    BSlhDsa128.Sha256.stateDigest (BSlhDsa128.Sha256.compress s2 b2) := by
  rw [hs, hb]

theorem vec_extend_from_slice_u8_spec (v : alloc.vec.Vec U8) (s : Slice U8)
    (h : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ out => out.val = v.val ++ s.val ⦄ := by
  have hclone : ∀ (l : List U8), List.clone core.clone.CloneU8.clone l ⦃ r => r.val = l ⦄ := by
    intro l
    induction l with
    | nil =>
      unfold List.clone List.mapM_with_length
      exact (spec_ok (⟨[], rfl⟩ : { l' : List U8 // l'.length = 0 })).mpr rfl
    | cons x xs ih =>
      unfold List.clone List.mapM_with_length core.clone.CloneU8 core.clone.impls.CloneU8.clone
      apply spec_bind ih
      rintro ⟨l1, hl1⟩ hr
      dsimp only at hr ⊢
      unfold liftFun1
      rw [bind_tc_ok]
      exact (spec_ok (⟨x :: l1, by simp [hl1]⟩ : { l' : List U8 // l'.length = (x :: xs).length })).mpr (by simp [hr])
  unfold alloc.vec.Vec.extend_from_slice
  rw [dite_eq_left h]
  apply spec_bind (hclone s.val)
  intro r hr
  rw [spec_ok]; simp [hr]

theorem array_index_mut_rangeFull_spec {n : Usize} (a : Array U8 n) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice U8)) a ()
    ⦃ (s, back) => s.val = a.val ∧ s.length = n.val ∧
      ∀ s1 : Slice U8, s1.length = n.val → (back s1).val = s1.val ⦄ := by
  unfold core.array.Array.index_mut core.ops.index.IndexMutSlice core.slice.index.Slice.index_mut
    core.slice.index.SliceIndexRangeFullSlice core.slice.index.SliceIndexRangeFullSlice.index_mut
  dsimp only
  rw [bind_tc_ok, spec_ok]
  refine ⟨Array.val_to_slice a, by rw [Slice.length, Array.val_to_slice, a.property], ?_⟩
  intro s1 hs1
  exact Array.from_slice_val a s1 hs1

/-! ## Section 1: Byte, scalar, and SHA-256 Merkle–Damgård lemmas -/

theorem toBytes_take' (n : Nat) (xs : List U8) :
    b_slh_dsa_128.toBytes (xs.take n) = (b_slh_dsa_128.toBytes xs).take n := by
  simp [b_slh_dsa_128.toBytes]

theorem toBytes_drop' (n : Nat) (xs : List U8) :
    b_slh_dsa_128.toBytes (xs.drop n) = (b_slh_dsa_128.toBytes xs).drop n := by
  simp [b_slh_dsa_128.toBytes]

private theorem toBytes_replicate' (n : Nat) (b : U8) :
    b_slh_dsa_128.toBytes (List.replicate n b) = List.replicate n (UInt8.ofBitVec b.bv) := by
  simp [b_slh_dsa_128.toBytes]

private theorem toBytes_set' (xs : List U8) (i : Nat) (b : U8) :
    b_slh_dsa_128.toBytes (xs.set i b) = (b_slh_dsa_128.toBytes xs).set i (UInt8.ofBitVec b.bv) := by
  simp [b_slh_dsa_128.toBytes, List.map_set]

theorem toBytes_mk_toBEBytes (n : Nat) (v : BitVec (8 * n)) :
    b_slh_dsa_128.toBytes (v.toBEBytes.map (@UScalar.mk .U8)) = be v.toNat n := by
  rw [show b_slh_dsa_128.toBytes (v.toBEBytes.map (@UScalar.mk .U8)) = v.toBEBytes.map UInt8.ofBitVec by
    simp [b_slh_dsa_128.toBytes]]
  exact toBEBytes_be n v

theorem toBytes_zero' : UInt8.ofBitVec (0#u8).bv = (0 : UInt8) := rfl
private theorem toBytes_128' : UInt8.ofBitVec (128#u8).bv = (128 : UInt8) := rfl
private theorem toBytes_1' : UInt8.ofBitVec (1#u8).bv = (1 : UInt8) := rfl
private theorem toBytes_96' : UInt8.ofBitVec (96#u8).bv = (96 : UInt8) := rfl

private theorem u32ToUi32_ui32ToU32 (x : UInt32) : u32ToUi32 (ui32ToU32 x) = x := by
  cases x; rfl

private theorem wordsToState_stateToWords (st : _root_.Array UInt32) (hst : st.size = 8) :
    wordsToState (stateToWords st) = st := by
  apply _root_.Array.ext
  · simp [wordsToState, stateToWords, hst]
  · intro i hi1 hi2
    simp only [wordsToState, stateToWords, Array.from_val, List.map_map,
      List.getElem_toArray, List.getElem_map, List.getElem_range, Function.comp_apply,
      u32ToUi32_ui32ToU32]
    simp [hi2]

private theorem wordsToState_IV : wordsToState lanes.IV = BSlhDsa128.Sha256.iv := by
  unfold lanes.IV wordsToState BSlhDsa128.Sha256.iv
  decide

private theorem compress_size (st : _root_.Array UInt32) (blk : List UInt8) :
    (BSlhDsa128.Sha256.compress st blk).size = 8 := by
  unfold BSlhDsa128.Sha256.compress
  simp only [Id.run, Pure.pure, Bind.bind]
  rfl

private theorem blocks_one (st : _root_.Array UInt32) (blk : List UInt8) (h : blk.length = 64) :
    BSlhDsa128.Sha256.blocks st 1 blk = BSlhDsa128.Sha256.compress st blk := by
  cases blk with
  | nil => simp at h
  | cons b bs =>
    simp only [BSlhDsa128.Sha256.blocks]
    rw [List.take_of_length_le (by simp_all)]

private theorem blocks_two (st : _root_.Array UInt32) (b0 b1 : List UInt8)
    (h0 : b0.length = 64) (h1 : b1.length = 64) :
    BSlhDsa128.Sha256.blocks st 2 (b0 ++ b1) =
      BSlhDsa128.Sha256.compress (BSlhDsa128.Sha256.compress st b0) b1 := by
  cases b0 with
  | nil => simp at h0
  | cons x xs =>
    simp only [List.cons_append, BSlhDsa128.Sha256.blocks]
    have htake : (x :: (xs ++ b1)).take 64 = x :: xs := by
      rw [← List.cons_append, List.take_left' h0]
    have hdrop : (x :: (xs ++ b1)).drop 64 = b1 := by
      rw [← List.cons_append, List.drop_left' h0]
    rw [htake, hdrop]
    exact blocks_one _ b1 h1

private theorem blocks_append (st : _root_.Array UInt32) :
    ∀ (k : Nat) (a b : List UInt8) (n : Nat),
      a.length = 64 * k →
      BSlhDsa128.Sha256.blocks st (k + n) (a ++ b) =
        BSlhDsa128.Sha256.blocks (BSlhDsa128.Sha256.blocks st k a) n b
  | 0, a, b, n, ha => by
    have ha0 : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha0
    simp [BSlhDsa128.Sha256.blocks]
  | k + 1, a, b, n, ha => by
    have hne : a ≠ [] := by intro h; subst h; simp at ha
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [show k + 1 + n = (k + n) + 1 by omega]
    simp only [List.cons_append, BSlhDsa128.Sha256.blocks]
    have htake : ((x :: xs) ++ b).take 64 = (x :: xs).take 64 :=
      List.take_append_of_le_length (by omega)
    have hdrop : ((x :: xs) ++ b).drop 64 = (x :: xs).drop 64 ++ b :=
      List.drop_append_of_le_length (by omega)
    simp only [List.cons_append] at htake hdrop
    rw [htake, hdrop]
    exact blocks_append (BSlhDsa128.Sha256.compress st ((x :: xs).take 64)) k
      ((x :: xs).drop 64) b n (by rw [List.length_drop, ha]; omega)

private theorem sha256_padded_eq (m : List UInt8) :
    let q := m.length / 64
    let r := m.length % 64
    let full := m.take (64 * q)
    let rem := m.drop (64 * q)
    let padZeros := (119 - r) % 64
    let tail := rem ++ [128] ++ List.replicate padZeros 0 ++ BSlhDsa128.Sha256.be (m.length * 8) 8
    m ++ [128] ++ List.replicate ((119 - m.length % 64) % 64) 0 ++ BSlhDsa128.Sha256.be (m.length * 8) 8 =
      full ++ tail ∧
    full.length = 64 * q ∧
    (r < 56 → tail.length = 64) ∧
    (56 ≤ r → tail.length = 128) := by
  intro q r full rem padZeros tail
  have hsplit : m = full ++ rem := (List.take_append_drop (64 * q) m).symm
  have hfull : full.length = 64 * q := by simp [full, q]; omega
  have hrem : rem.length = r := by simp [rem, q, r]; omega
  have hbe : (BSlhDsa128.Sha256.be (m.length * 8) 8).length = 8 := by simp [BSlhDsa128.Sha256.be]
  refine ⟨?_, hfull, ?_, ?_⟩
  · have h1 : m ++ [128] ++ List.replicate padZeros 0 ++ BSlhDsa128.Sha256.be (m.length * 8) 8 =
        (full ++ rem) ++ [128] ++ List.replicate padZeros 0 ++ BSlhDsa128.Sha256.be (m.length * 8) 8 :=
      congrArg (fun x => x ++ [128] ++ List.replicate padZeros 0 ++ BSlhDsa128.Sha256.be (m.length * 8) 8) hsplit
    simpa [tail, padZeros, r, List.append_assoc] using h1
  · intro hr
    have hz : padZeros = 55 - r := by simp [padZeros]; omega
    simp [tail, hrem, hz, hbe]; omega
  · intro hr
    have hrlt : r < 64 := Nat.mod_lt _ (by decide)
    have hz : padZeros = 119 - r := by simp [padZeros]; omega
    simp [tail, hrem, hz, hbe]; omega

private theorem sha256_be_eq_be (x n : Nat) :
    BSlhDsa128.Sha256.be x n = BSlhDsa128.be x n :=
  (be_range x n).symm

/-! ## Section 2: `lanes::State`, `lanes::Search`, `lanes::hash4`, `lanes::block44`, `lanes::step` -/

/-- Streaming SHA-256 state invariant: `st` has absorbed the byte string `absorbed`. -/
def StateInv (st : lanes.State) (absorbed : Bytes) : Prop :=
  st.len.val = absorbed.length % 64 ∧
  st.total.val = absorbed.length ∧
  wordsToState st.h =
    BSlhDsa128.Sha256.blocks BSlhDsa128.Sha256.iv (absorbed.length / 64)
      (absorbed.take (64 * (absorbed.length / 64))) ∧
  b_slh_dsa_128.toBytes (st.buf.val.take st.len.val) =
    absorbed.drop (64 * (absorbed.length / 64))

/-- Pure 1- or 2-block evaluation of a `lanes.Search` state at a 4-byte big-endian counter `ctr`,
matching `Search::hash4`'s per-lane computation. -/
def evalSearch (sr : lanes.Search) (ctr : U32) : Vector UInt8 32 :=
  let b := (b_slh_dsa_128.toBytes sr.b.val).setSlice! sr.«at».val (BSlhDsa128.be ctr.val 4)
  let h1 := BSlhDsa128.Sha256.compress (wordsToState sr.h) (b.take 64)
  let h2 := if sr.two then BSlhDsa128.Sha256.compress h1 (b.drop 64) else h1
  BSlhDsa128.Sha256.stateDigest h2

/-- `lanes.State.new` initializes an empty streaming SHA-256 state. -/
theorem lanes_state_new_spec :
    lanes.State.new ⦃ st => StateInv st [] ⦄ := by
  unfold lanes.State.new
  rw [spec_ok]
  refine ⟨rfl, rfl, ?_, rfl⟩
  simpa [BSlhDsa128.Sha256.blocks] using wordsToState_IV

private theorem lanes_compress_spec (h : Array U32 8#usize) (b : Array U8 64#usize) :
    lanes.compress h b ⦃ h' =>
      wordsToState h' = BSlhDsa128.Sha256.compress (wordsToState h) (b_slh_dsa_128.toBytes b.val) ⦄ := by
  unfold lanes.compress
  rw [spec_ok]
  exact wordsToState_stateToWords _ (compress_size _ _)

private theorem lanes_digest_spec (s : Array U32 8#usize) :
    lanes.digest s ⦃ dg =>
      b_slh_dsa_128.toBytes dg.val = (BSlhDsa128.Sha256.stateDigest (wordsToState s)).toList ⦄ := by
  unfold lanes.digest
  rw [spec_ok]
  simp [Array.from_val]

private theorem lanes_put_value_spec (b : Array U8 64#usize) (h : Array U32 8#usize) :
    lanes.put_value b h ⦃ b' =>
      b_slh_dsa_128.toBytes b'.val =
        (b_slh_dsa_128.toBytes b.val).take 28 ++
        (BSlhDsa128.Sha256.stateDigest (wordsToState h)).toList.take 16 ++
        (b_slh_dsa_128.toBytes b.val).drop 44 ⦄ := by
  unfold lanes.put_value
  rw [spec_ok]
  simp [Array.from_val, toBytes_append, toBytes_take', toBytes_drop']

private theorem lanes_compress4_spec (h : Array (Array U32 u8) u4)
    (b : Array (Array U8 u64) u4) :
    lanes.compress4 h b ⦃ h' =>
      ∀ i (hi : i < 4),
        wordsToState (h'.val[i]'(by rw [h'.property]; exact hi)) =
          BSlhDsa128.Sha256.compress
            (wordsToState (h.val[i]'(by rw [h.property]; exact hi)))
            (b_slh_dsa_128.toBytes (b.val[i]'(by rw [b.property]; exact hi)).val) ⦄ := by
  unfold lanes.compress4
  rw [spec_ok]
  intro i hi
  have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;>
    simpa [Array.from_val] using wordsToState_stateToWords _ (compress_size _ _)

private theorem array_index_mut_range_setSlice {n : Usize} (a : Array U8 n) (lo hi : Usize)
    (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ n.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) a { start := lo, «end» := hi }
    ⦃ (s, back) =>
      s.val = (a.val.drop lo.val).take (hi.val - lo.val) ∧
      s.length = hi.val - lo.val ∧
      ∀ s' : Slice U8, s'.length = hi.val - lo.val →
        (back s').val = a.val.take lo.val ++ s'.val ++ a.val.drop hi.val ⦄ := by
  have ha : a.val.length = n.val := a.property
  step*
  refine ⟨?_, ?_, ?_⟩
  · simp [s_post, List.slice]
  · simp [s_post, List.slice, ha]; omega
  · intro s' hs'
    rw [s_post2, setSlice!_eq _ _ _ (by simp [ha, hs']; omega)]
    rw [show s'.val.length = hi.val - lo.val from hs',
      show lo.val + (hi.val - lo.val) = hi.val by omega]

theorem array_index_mut_rangeFrom_setSlice {n : Usize} (a : Array U8 n) (lo : Usize)
    (hlo : lo.val ≤ n.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) a { start := lo }
    ⦃ (s, back) =>
      s.val = a.val.drop lo.val ∧
      s.length = n.val - lo.val ∧
      ∀ s' : Slice U8, s'.length = n.val - lo.val →
        (back s').val = a.val.take lo.val ++ s'.val ⦄ := by
  have ha : a.val.length = n.val := a.property
  step*
  refine ⟨?_, ?_, ?_⟩
  · simp [s_post]
  · simp [s_post, ha]
  · intro s' hs'
    rw [s_post2, setSlice!_eq _ _ _ (by simp [ha, hs']; omega)]
    rw [show s'.val.length = n.val - lo.val from hs',
      show lo.val + (n.val - lo.val) = n.val by omega]
    simp [ha]

theorem array_index_mut_rangeTo_setSlice {n : Usize} (a : Array U8 n) (hi : Usize)
    (hhi : hi.val ≤ n.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a { «end» := hi }
    ⦃ (s, back) =>
      s.val = a.val.take hi.val ∧
      s.length = hi.val ∧
      ∀ s' : Slice U8, s'.length = hi.val →
        (back s').val = s'.val ++ a.val.drop hi.val ⦄ := by
  have ha : a.val.length = n.val := a.property
  step*
  refine ⟨?_, ?_, ?_⟩
  · simp [s_post]
  · simp [s_post, ha]; omega
  · intro s' hs'
    rw [s_post2, setSlice!_eq _ _ _ (by simp [ha, hs']; omega)]
    simp [show s'.val.length = hi.val from hs']

/-- `lanes.State.update` absorbs an arbitrary byte slice into the streaming SHA-256 state. -/
theorem lanes_state_update_spec (st : lanes.State) (absorbed : Bytes) (data : Slice U8)
    (hinv : StateInv st absorbed) (hlen : absorbed.length + data.length ≤ U64.max) :
    lanes.State.update st data ⦃ st' => StateInv st' (absorbed ++ b_slh_dsa_128.toBytes data.val) ⦄ := by
  unfold lanes.State.update lanes.State.update_loop
  let target := absorbed ++ b_slh_dsa_128.toBytes data.val
  have htlen : target.length = absorbed.length + data.length := by
    simp [target]
  apply loop.spec_decr_nat
    (measure := fun (_, d) => d.length)
    (inv := fun (s, d) =>
      ∃ acc : Bytes,
        StateInv s acc ∧
        acc ++ b_slh_dsa_128.toBytes d.val = target)
  · rintro ⟨s, d⟩ ⟨acc, ⟨hslen, hstot, hsh, hsbuf⟩, hacc⟩
    dsimp only
    unfold lanes.State.update_loop.body
    have hd_len_le : acc.length + d.length = target.length := by
      have := congrArg List.length hacc
      simpa using this
    have hslt : s.len.val < 64 := by rw [hslen]; exact Nat.mod_lt _ (by decide)
    step as ⟨b, hb⟩
    split
    · rename_i hemp
      have hd0 : d.val = [] := by
        have : d.length = 0 := by rw [hb] at hemp; simpa using hemp
        exact List.eq_nil_of_length_eq_zero this
      rw [spec_ok]
      have hacc_eq : acc = target := by simpa [hd0, b_slh_dsa_128.toBytes] using hacc
      have : StateInv s acc := ⟨hslen, hstot, hsh, hsbuf⟩
      rwa [hacc_eq] at this
    · rename_i hne
      have hd_pos : 0 < d.length := by
        have : ¬ d.length = 0 := by intro h0; apply hne; rw [hb]; simpa using h0
        omega
      step as ⟨i, hi⟩
      step as ⟨take, htake⟩
      have htake_val : take.val = min (64 - s.len.val) d.length := by
        rw [htake]; simp [hi]
      have htake_pos : 0 < take.val := by omega
      have hi2_le : s.len.val + take.val ≤ 64 := by omega
      step as ⟨i2, hi2⟩
      apply spec_bind (array_index_mut_range_setSlice s.buf s.len i2 (by omega) (by scalar_tac))
      rintro ⟨sl, back⟩ ⟨_, hsl_len, hback⟩
      step as ⟨s1, hs1⟩
      have hs1_len : s1.length = take.val := by
        change s1.val.length = take.val
        rw [hs1, List.slice, List.length_take, List.length_drop, Nat.sub_zero]
        change min take.val d.length = take.val
        omega
      have hsl_eq : sl.length = s1.length := by omega
      step as ⟨s2, hs2⟩
      have hs2_len : s2.length = i2.val - s.len.val := by
        rw [hs2, hs1_len]; omega
      step as ⟨i3, hi3⟩
      have hi3_val : i3.val = take.val := by
        rw [hi3, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (by omega)]
      have hi4_le : s.total.val + i3.val ≤ U64.max := by omega
      step as ⟨i4, hi4⟩
      step as ⟨data1, hdata1⟩
      let chunk := b_slh_dsa_128.toBytes (d.val.take take.val)
      have hd_val_len : d.val.length = d.length := rfl
      have hchunk_len : chunk.length = take.val := by
        show (b_slh_dsa_128.toBytes (d.val.take take.val)).length = take.val
        rw [b_slh_dsa_128.toBytes, List.length_map, List.length_take, hd_val_len]; omega
      have hacc' : (acc ++ chunk) ++ b_slh_dsa_128.toBytes data1.val = target := by
        rw [← hacc, List.append_assoc]
        congr 1
        rw [hdata1, ← toBytes_append, List.take_append_drop]
      have hbuf_upd : (back s2).val = s.buf.val.take s.len.val ++ d.val.take take.val ++ s.buf.val.drop i2.val := by
        rw [hback s2 hs2_len, hs2, hs1, List.slice, List.drop_zero, Nat.sub_zero]
      have hdata1_lt : data1.length < d.length := by
        change data1.val.length < d.length
        rw [hdata1, List.length_drop, hd_val_len]; omega
      have hbuf_bytes : b_slh_dsa_128.toBytes ((back s2).val.take i2.val) =
          acc.drop (64 * (acc.length / 64)) ++ chunk := by
        rw [hbuf_upd, toBytes_take', toBytes_append, toBytes_append]
        have hlen1 : (b_slh_dsa_128.toBytes (s.buf.val.take s.len.val)).length = s.len.val := by
          simp; omega
        have hlen2 : (b_slh_dsa_128.toBytes (d.val.take take.val)).length = take.val := hchunk_len
        rw [List.take_append_of_le_length (by rw [List.length_append, hlen1, hlen2]; omega),
          List.take_of_length_le (by rw [List.length_append, hlen1, hlen2]; omega),
          hsbuf]
      split
      · rename_i h64
        have hi2_64 : i2.val = 64 := congrArg UScalar.val h64
        have hfull_blk : b_slh_dsa_128.toBytes (back s2).val =
            acc.drop (64 * (acc.length / 64)) ++ chunk := by
          have := hbuf_bytes
          rw [hi2_64, List.take_of_length_le (by rw [(back s2).property]; rfl)] at this
          exact this
        apply spec_bind (lanes_compress_spec s.h (back s2))
        intro a1 ha1
        rw [spec_ok]
        refine ⟨⟨acc ++ chunk, ⟨?_, ?_, ?_, ?_⟩, hacc'⟩, hdata1_lt⟩
        · change 0 = (acc ++ chunk).length % 64
          rw [List.length_append, hchunk_len]; omega
        · change i4.val = (acc ++ chunk).length
          rw [hi4, hstot, hi3_val, List.length_append, hchunk_len]
        · rw [ha1, hsh, hfull_blk]
          have hq : (acc ++ chunk).length / 64 = acc.length / 64 + 1 := by
            rw [List.length_append, hchunk_len]; omega
          have htake_all : (acc ++ chunk).take (64 * ((acc ++ chunk).length / 64)) = acc ++ chunk := by
            apply List.take_of_length_le
            rw [hq, List.length_append, hchunk_len]; omega
          rw [htake_all, hq]
          have hsplit : acc ++ chunk =
              acc.take (64 * (acc.length / 64)) ++ (acc.drop (64 * (acc.length / 64)) ++ chunk) := by
            rw [← List.append_assoc, List.take_append_drop]
          rw [hsplit]
          rw [blocks_append BSlhDsa128.Sha256.iv (acc.length / 64) _ _ 1 (by simp; omega)]
          exact (blocks_one _ _ (by simp [hchunk_len]; omega)).symm
        · have hdrop_all : (acc ++ chunk).drop (64 * ((acc ++ chunk).length / 64)) = [] := by
            apply List.drop_eq_nil_of_le
            rw [List.length_append, hchunk_len]; omega
          rw [hdrop_all]; rfl
      · rename_i hne64
        have hi2_lt : i2.val < 64 := by
          have : i2.val ≠ 64 := by intro heq; apply hne64; exact UScalar.eq_of_val_eq heq
          omega
        rw [spec_ok]
        refine ⟨⟨acc ++ chunk, ⟨?_, ?_, ?_, ?_⟩, hacc'⟩, hdata1_lt⟩
        · change i2.val = (acc ++ chunk).length % 64
          rw [List.length_append, hchunk_len]; omega
        · change i4.val = (acc ++ chunk).length
          rw [hi4, hstot, hi3_val, List.length_append, hchunk_len]
        · have hq : (acc ++ chunk).length / 64 = acc.length / 64 := by
            rw [List.length_append, hchunk_len]; omega
          rw [hsh, hq, List.take_append_of_le_length (by omega)]
        · have hq : (acc ++ chunk).length / 64 = acc.length / 64 := by
            rw [List.length_append, hchunk_len]; omega
          rw [hbuf_bytes, hq, List.drop_append_of_le_length (by omega)]
  · exact ⟨absorbed, hinv, rfl⟩

/-- `lanes.State.finish` pads and finalizes a streaming SHA-256 state, returning
`BSlhDsa128.Sha256.hash absorbed` for every message of length `< 2^61` bytes (`< 2^64` bits). -/
theorem lanes_state_finish_spec (st : lanes.State) (absorbed : Bytes)
    (hinv : StateInv st absorbed) (hlen : absorbed.length < 2 ^ 61) :
    lanes.State.finish st ⦃ (dg, _) =>
      b_slh_dsa_128.toBytes dg.val = (BSlhDsa128.Sha256.hash absorbed).toList ⦄ := by
  rcases hinv with ⟨hslen, hstot, hsh, hsbuf⟩
  have hslt : st.len.val < 64 := by rw [hslen]; exact Nat.mod_lt _ (by decide)
  have hbits_le : st.total.val * 8 ≤ U64.max := by rw [hstot]; scalar_tac
  unfold lanes.State.finish
  step as ⟨i, hi⟩
  step as ⟨bits, hbits⟩
  step as ⟨a, ha⟩
  step as ⟨i1, hi1⟩
  apply spec_bind (array_index_mut_rangeFrom_setSlice a i1 (by scalar_tac))
  rintro ⟨s, back⟩ ⟨_, hslen', hback⟩
  step as ⟨s1, hs1_len, hs1⟩
  have ha3_bytes : b_slh_dsa_128.toBytes (back s1).val =
      absorbed.drop (64 * (absorbed.length / 64)) ++ [128] ++ List.replicate (64 - (st.len.val + 1)) 0 := by
    rw [hback s1 (by rw [hs1_len, hslen']), hs1, toBytes_append, ha, Array.set_val_eq]
    have hlen_buf : st.buf.val.length = 64 := st.buf.property
    have htake_set : (st.buf.val.set st.len.val 128#u8).take i1.val =
        st.buf.val.take st.len.val ++ [128#u8] := by
      rw [hi1]
      apply List.ext_getElem
      · simp [hlen_buf]; omega
      · intro k hk1 hk2
        by_cases hlt : k < st.len.val
        · rw [List.getElem_take, List.getElem_set_ne (Nat.ne_of_gt hlt),
            List.getElem_append_left (by simp [hlen_buf]; omega), List.getElem_take]
        · have hk : k = st.len.val := by simp [hlen_buf] at hk1; omega
          subst hk
          simp [List.getElem_take, List.getElem_append_right, hlen_buf]
    rw [htake_set, toBytes_append, hsbuf, hslen', hi1]
    change absorbed.drop (64 * (absorbed.length / 64)) ++ b_slh_dsa_128.toBytes [128#u8] ++
      b_slh_dsa_128.toBytes (List.replicate (64 - (st.len.val + 1)) 0#u8) = _
    simp [b_slh_dsa_128.toBytes]
  have hbits_bytes : b_slh_dsa_128.toBytes bits.val = BSlhDsa128.Sha256.be (absorbed.length * 8) 8 := by
    rw [hbits, toBytes_mk_toBEBytes 8 i.bv, sha256_be_eq_be]
    change be i.val 8 = be (absorbed.length * 8) 8
    rw [hi, hstot]
  have hpad := sha256_padded_eq absorbed
  rcases hpad with ⟨hpad_eq, hfull_len, hlt56, hge56⟩
  refine spec_bind (Pₘ := fun (p : Array U32 8#usize × Array U8 64#usize) =>
    let tail := absorbed.drop (64 * (absorbed.length / 64)) ++ [128] ++
      List.replicate ((119 - absorbed.length % 64) % 64) 0 ++ BSlhDsa128.Sha256.be (absorbed.length * 8) 8
    (st.len.val < 56 ∧
      wordsToState p.1 = BSlhDsa128.Sha256.blocks BSlhDsa128.Sha256.iv (absorbed.length / 64)
        (absorbed.take (64 * (absorbed.length / 64))) ∧
      (b_slh_dsa_128.toBytes p.2.val).take 56 = tail.take 56) ∨
    (56 ≤ st.len.val ∧
      wordsToState p.1 = BSlhDsa128.Sha256.compress
        (BSlhDsa128.Sha256.blocks BSlhDsa128.Sha256.iv (absorbed.length / 64)
          (absorbed.take (64 * (absorbed.length / 64))))
        (tail.take 64) ∧
      (b_slh_dsa_128.toBytes p.2.val).take 56 = (tail.drop 64).take 56)) ?_ ?_
  · split
    · rename_i hge
      have hge' : 56 ≤ st.len.val := by scalar_tac
      apply spec_bind (lanes_compress_spec st.h (back s1))
      intro a4 ha4
      step as ⟨s2, back2, hs2, hback2⟩
      step as ⟨s3, hs3_len, hs3⟩
      refine Or.inr ⟨hge', ?_, ?_⟩
      · rw [ha4, hsh, ha3_bytes]
        congr 1
        have hz : (119 - absorbed.length % 64) % 64 = 119 - st.len.val := by rw [← hslen]; omega
        have hrem_len : (absorbed.drop (64 * (absorbed.length / 64))).length = st.len.val := by
          simp [hslen]; omega
        rw [hz]
        have hsplit_rep : List.replicate (119 - st.len.val) (0 : UInt8) =
            List.replicate (64 - (st.len.val + 1)) 0 ++ List.replicate 56 0 := by
          rw [← List.replicate_add]; congr 1; omega
        rw [hsplit_rep]
        have hpref64 : (absorbed.drop (64 * (absorbed.length / 64)) ++ [128] ++
            List.replicate (64 - (st.len.val + 1)) 0).length = 64 := by
          simp [hrem_len]; omega
        have hassoc : absorbed.drop (64 * (absorbed.length / 64)) ++ [128] ++
            (List.replicate (64 - (st.len.val + 1)) 0 ++ List.replicate 56 0) ++
            BSlhDsa128.Sha256.be (absorbed.length * 8) 8 =
            (absorbed.drop (64 * (absorbed.length / 64)) ++ [128] ++
              List.replicate (64 - (st.len.val + 1)) 0) ++
            (List.replicate 56 0 ++ BSlhDsa128.Sha256.be (absorbed.length * 8) 8) := by
          simp [List.append_assoc]
        rw [hassoc, List.take_left' hpref64]
      · have hs2_len : s2.length = 64 := by change s2.val.length = 64; rw [hs2]; simp
        have hback2_val : (back2 s3).val = List.replicate 64 0#u8 := by
          rw [hback2, Array.from_slice_val _ _ (by change s3.length = 64; rw [hs3_len, hs2_len]), hs3, hs2_len]
        rw [hback2_val, toBytes_replicate', List.take_replicate, toBytes_zero']
        have hmin : min 56 64 = 56 := rfl
        rw [hmin]
        have hz : (119 - absorbed.length % 64) % 64 = 119 - st.len.val := by rw [← hslen]; omega
        have hrem_len : (absorbed.drop (64 * (absorbed.length / 64))).length = st.len.val := by
          simp [hslen]; omega
        rw [hz]
        have hsplit_rep : List.replicate (119 - st.len.val) (0 : UInt8) =
            List.replicate (64 - (st.len.val + 1)) 0 ++ List.replicate 56 0 := by
          rw [← List.replicate_add]; congr 1; omega
        rw [hsplit_rep]
        have hpref64 : (absorbed.drop (64 * (absorbed.length / 64)) ++ [128] ++
            List.replicate (64 - (st.len.val + 1)) 0).length = 64 := by
          simp [hrem_len]; omega
        have hassoc : absorbed.drop (64 * (absorbed.length / 64)) ++ [128] ++
            (List.replicate (64 - (st.len.val + 1)) 0 ++ List.replicate 56 0) ++
            BSlhDsa128.Sha256.be (absorbed.length * 8) 8 =
            (absorbed.drop (64 * (absorbed.length / 64)) ++ [128] ++
              List.replicate (64 - (st.len.val + 1)) 0) ++
            (List.replicate 56 0 ++ BSlhDsa128.Sha256.be (absorbed.length * 8) 8) := by
          simp [List.append_assoc]
        rw [hassoc, List.drop_left' hpref64, List.take_left' (by simp)]
    · rename_i hlt
      have hlt' : st.len.val < 56 := by
        have : ¬ (56 ≤ st.len.val) := by intro h; apply hlt; scalar_tac
        omega
      rw [spec_ok]
      refine Or.inl ⟨hlt', hsh, ?_⟩
      rw [ha3_bytes]
      have hz : (119 - absorbed.length % 64) % 64 = 55 - st.len.val := by rw [← hslen]; omega
      have hrem_len : (absorbed.drop (64 * (absorbed.length / 64))).length = st.len.val := by
        simp [hslen]; omega
      rw [hz]
      have hsplit_rep : List.replicate (64 - (st.len.val + 1)) (0 : UInt8) =
          List.replicate (55 - st.len.val) 0 ++ List.replicate 8 0 := by
        rw [← List.replicate_add]; congr 1; omega
      rw [hsplit_rep]
      have h56 : (absorbed.drop (64 * (absorbed.length / 64)) ++ [128] ++
          List.replicate (55 - st.len.val) 0).length = 56 := by
        simp [hrem_len]; omega
      have hL : absorbed.drop (64 * (absorbed.length / 64)) ++ [128] ++
          (List.replicate (55 - st.len.val) 0 ++ List.replicate 8 0) =
          (absorbed.drop (64 * (absorbed.length / 64)) ++ [128] ++
            List.replicate (55 - st.len.val) 0) ++ List.replicate 8 0 := by
        simp [List.append_assoc]
      rw [hL, List.take_left' h56, List.take_left' h56]
  · rintro ⟨a1, a2⟩ hcase
    apply spec_bind (array_index_mut_rangeFrom_setSlice a2 56#usize (by decide))
    rintro ⟨s2, back1⟩ ⟨_, hs2_len, hback1⟩
    step as ⟨s3, hs3⟩
    step as ⟨s4, hs4⟩
    have ha3_fin : b_slh_dsa_128.toBytes (back1 s4).val =
        (b_slh_dsa_128.toBytes a2.val).take 56 ++ BSlhDsa128.Sha256.be (absorbed.length * 8) 8 := by
      have hs4_len : s4.length = (64#usize).val - (56#usize).val := by
        change s4.val.length = 8; rw [hs4, hs3, Array.val_to_slice]; simp
      rw [hback1 s4 hs4_len, toBytes_append, toBytes_take', hs4, hs3, Array.val_to_slice, hbits_bytes]
      rfl
    apply spec_bind (lanes_compress_spec a1 (back1 s4))
    intro a4 ha4
    apply spec_bind (lanes_digest_spec a4)
    intro a5 ha5
    rw [spec_ok]
    change b_slh_dsa_128.toBytes a5.val = (BSlhDsa128.Sha256.hash absorbed).toList
    rw [ha5, ha4]
    unfold BSlhDsa128.Sha256.hash
    dsimp only
    rw [hpad_eq]
    rcases hcase with ⟨hlt', ha1_eq, ha2_eq⟩ | ⟨hge', ha1_eq, ha2_eq⟩
    · have htail_len : (absorbed.drop (64 * (absorbed.length / 64)) ++ [128] ++
          List.replicate ((119 - absorbed.length % 64) % 64) 0 ++
          BSlhDsa128.Sha256.be (absorbed.length * 8) 8).length = 64 := hlt56 (by omega)
      have hdiv : (absorbed.take (64 * (absorbed.length / 64)) ++
          (absorbed.drop (64 * (absorbed.length / 64)) ++ [128] ++
            List.replicate ((119 - absorbed.length % 64) % 64) 0 ++
            BSlhDsa128.Sha256.be (absorbed.length * 8) 8)).length / 64 =
          absorbed.length / 64 + 1 := by
        rw [List.length_append, hfull_len, htail_len]; omega
      rw [hdiv, blocks_append _ _ _ _ 1 hfull_len, blocks_one _ _ htail_len]
      rw [ha1_eq, ha3_fin, ha2_eq]
      apply congrArg Vector.toList
      apply stateDigest_compress_congr rfl
      have hbe_len : (BSlhDsa128.Sha256.be (absorbed.length * 8) 8).length = 8 := by
        simp [BSlhDsa128.Sha256.be]
      have hpref56 : (absorbed.drop (64 * (absorbed.length / 64)) ++ [128] ++
          List.replicate ((119 - absorbed.length % 64) % 64) 0).length = 56 := by
        rw [List.length_append, hbe_len] at htail_len; omega
      rw [List.take_left' hpref56]
    · have htail_len : (absorbed.drop (64 * (absorbed.length / 64)) ++ [128] ++
          List.replicate ((119 - absorbed.length % 64) % 64) 0 ++
          BSlhDsa128.Sha256.be (absorbed.length * 8) 8).length = 128 := hge56 (by omega)
      have hdiv : (absorbed.take (64 * (absorbed.length / 64)) ++
          (absorbed.drop (64 * (absorbed.length / 64)) ++ [128] ++
            List.replicate ((119 - absorbed.length % 64) % 64) 0 ++
            BSlhDsa128.Sha256.be (absorbed.length * 8) 8)).length / 64 =
          absorbed.length / 64 + 2 := by
        rw [List.length_append, hfull_len, htail_len]; omega
      set tail := absorbed.drop (64 * (absorbed.length / 64)) ++ [128] ++
        List.replicate ((119 - absorbed.length % 64) % 64) 0 ++
        BSlhDsa128.Sha256.be (absorbed.length * 8) 8
      rw [hdiv, blocks_append _ _ _ _ 2 hfull_len]
      have ht_split : tail = tail.take 64 ++ tail.drop 64 := (List.take_append_drop 64 tail).symm
      conv_rhs => rw [ht_split]
      rw [blocks_two _ _ _ (by simp [htail_len]) (by simp [htail_len])]
      rw [ha1_eq, ha3_fin, ha2_eq]
      apply congrArg Vector.toList
      apply stateDigest_compress_congr rfl
      have hdrop_eq : tail.drop 64 = (tail.drop 64).take 56 ++ BSlhDsa128.Sha256.be (absorbed.length * 8) 8 := by
        have hbe_len : (BSlhDsa128.Sha256.be (absorbed.length * 8) 8).length = 8 := by
          simp [BSlhDsa128.Sha256.be]
        have hpref120 : (absorbed.drop (64 * (absorbed.length / 64)) ++ [128] ++
            List.replicate ((119 - absorbed.length % 64) % 64) 0).length = 120 := by
          rw [List.length_append, hbe_len] at htail_len; omega
        have hd : tail.drop 64 =
            (absorbed.drop (64 * (absorbed.length / 64)) ++ [128] ++
              List.replicate ((119 - absorbed.length % 64) % 64) 0).drop 64 ++
            BSlhDsa128.Sha256.be (absorbed.length * 8) 8 := by
          simp only [tail]
          exact List.drop_append_of_le_length (by omega)
        rw [hd, List.take_left' (by rw [List.length_drop, hpref120])]
      rw [← hdrop_eq]

private theorem evalSearch_eq_sha256 (sr : lanes.Search) (absorbed : Bytes) (endN : Nat)
    (hslen : sr.«at».val = absorbed.length % 64)
    (hsh : wordsToState sr.h = BSlhDsa128.Sha256.blocks BSlhDsa128.Sha256.iv (absorbed.length / 64)
      (absorbed.take (64 * (absorbed.length / 64))))
    (hend : endN = if sr.«at».val + 13 > 64 then 128 else 64)
    (htwo : sr.two = decide (sr.«at».val + 13 > 64))
    (hb : b_slh_dsa_128.toBytes sr.b.val =
      (absorbed.drop (64 * (absorbed.length / 64)) ++ [0, 0, 0, 0, 128] ++
        List.replicate (endN - 8 - (sr.«at».val + 5)) 0 ++
        BSlhDsa128.Sha256.be ((absorbed.length + 4) * 8) 8) ++
      List.replicate (128 - endN) 0)
    (ctr : U32) :
    evalSearch sr ctr = BSlhDsa128.Sha256.hash (absorbed ++ BSlhDsa128.be ctr.val 4) := by
  have hslt : sr.«at».val < 64 := by rw [hslen]; exact Nat.mod_lt _ (by decide)
  have hrem_len : (absorbed.drop (64 * (absorbed.length / 64))).length = sr.«at».val := by
    simp [hslen]; omega
  unfold evalSearch
  dsimp only
  rw [hb]
  have hctr_len : (BSlhDsa128.be ctr.val 4).length = 4 := BSlhDsa128.be_length _ _
  have hbe8 : (BSlhDsa128.Sha256.be ((absorbed.length + 4) * 8) 8).length = 8 := by
    simp [BSlhDsa128.Sha256.be]
  have hb3_len : ((absorbed.drop (64 * (absorbed.length / 64)) ++ [0, 0, 0, 0, 128] ++
        List.replicate (endN - 8 - (sr.«at».val + 5)) 0 ++
        BSlhDsa128.Sha256.be ((absorbed.length + 4) * 8) 8) ++
      List.replicate (128 - endN) 0).length = 128 := by
    simp [hrem_len, hbe8]; rw [hend]; split <;> omega
  rw [setSlice!_eq _ _ _ (by omega)]
  have htake_at : ((absorbed.drop (64 * (absorbed.length / 64)) ++ [0, 0, 0, 0, 128] ++
        List.replicate (endN - 8 - (sr.«at».val + 5)) 0 ++
        BSlhDsa128.Sha256.be ((absorbed.length + 4) * 8) 8) ++
      List.replicate (128 - endN) 0).take sr.«at».val =
      absorbed.drop (64 * (absorbed.length / 64)) := by
    simp only [List.append_assoc]
    exact List.take_left' hrem_len
  have hdrop_at4 : ((absorbed.drop (64 * (absorbed.length / 64)) ++ [0, 0, 0, 0, 128] ++
        List.replicate (endN - 8 - (sr.«at».val + 5)) 0 ++
        BSlhDsa128.Sha256.be ((absorbed.length + 4) * 8) 8) ++
      List.replicate (128 - endN) 0).drop (sr.«at».val + 4) =
      [128] ++ List.replicate (endN - 8 - (sr.«at».val + 5)) 0 ++
        BSlhDsa128.Sha256.be ((absorbed.length + 4) * 8) 8 ++
        List.replicate (128 - endN) 0 := by
    have h4 : (absorbed.drop (64 * (absorbed.length / 64)) ++ [0, 0, 0, 0]).length = sr.«at».val + 4 := by
      simp [hrem_len]
    have hre : (absorbed.drop (64 * (absorbed.length / 64)) ++ [0, 0, 0, 0, 128] ++
        List.replicate (endN - 8 - (sr.«at».val + 5)) 0 ++
        BSlhDsa128.Sha256.be ((absorbed.length + 4) * 8) 8) ++
      List.replicate (128 - endN) 0 =
      (absorbed.drop (64 * (absorbed.length / 64)) ++ [0, 0, 0, 0]) ++
      ([128] ++ List.replicate (endN - 8 - (sr.«at».val + 5)) 0 ++
        BSlhDsa128.Sha256.be ((absorbed.length + 4) * 8) 8 ++
        List.replicate (128 - endN) 0) := by
      simp [List.append_assoc]
    rw [hre, List.drop_left' h4]
  rw [hctr_len, htake_at, hdrop_at4]
  set m := absorbed ++ BSlhDsa128.be ctr.val 4
  have hm_len : m.length = absorbed.length + 4 := by simp [m, hctr_len]
  unfold BSlhDsa128.Sha256.hash
  dsimp only
  rw [hm_len]
  have hq_full : m.take (64 * (absorbed.length / 64)) = absorbed.take (64 * (absorbed.length / 64)) := by
    simp only [m]
    exact List.take_append_of_le_length (by omega)
  have hq_drop : m.drop (64 * (absorbed.length / 64)) =
      absorbed.drop (64 * (absorbed.length / 64)) ++ BSlhDsa128.be ctr.val 4 := by
    simp only [m]
    exact List.drop_append_of_le_length (by omega)
  have hfull_len : (absorbed.take (64 * (absorbed.length / 64))).length = 64 * (absorbed.length / 64) := by
    simp; omega
  have hm_split : m ++ [128] ++ List.replicate ((119 - (absorbed.length + 4) % 64) % 64) 0 ++
      BSlhDsa128.Sha256.be ((absorbed.length + 4) * 8) 8 =
      absorbed.take (64 * (absorbed.length / 64)) ++
      (absorbed.drop (64 * (absorbed.length / 64)) ++ BSlhDsa128.be ctr.val 4 ++ [128] ++
        List.replicate ((119 - (absorbed.length + 4) % 64) % 64) 0 ++
        BSlhDsa128.Sha256.be ((absorbed.length + 4) * 8) 8) := by
    have hm_eq : m = absorbed.take (64 * (absorbed.length / 64)) ++
        (absorbed.drop (64 * (absorbed.length / 64)) ++ BSlhDsa128.be ctr.val 4) := by
      rw [← hq_full, ← hq_drop, List.take_append_drop]
    have h1 := congrArg (fun x => x ++ [128] ++ List.replicate ((119 - (absorbed.length + 4) % 64) % 64) 0 ++
        BSlhDsa128.Sha256.be ((absorbed.length + 4) * 8) 8) hm_eq
    simp only [List.append_assoc] at h1 ⊢
    exact h1
  rw [hm_split]
  by_cases hgt : sr.«at».val + 13 > 64
  · have hend128 : endN = 128 := by rw [hend, ite_eq_left hgt]
    have htwo_t : sr.two = true := by rw [htwo]; simp [hgt]
    have hz : (119 - (absorbed.length + 4) % 64) % 64 = 128 - 8 - (sr.«at».val + 5) := by
      rw [Nat.add_mod, ← hslen]; omega
    simp only [hend128, Nat.sub_self, List.replicate_zero, List.append_nil, htwo_t, ↓reduceIte, hz]
    set tail := absorbed.drop (64 * (absorbed.length / 64)) ++ BSlhDsa128.be ctr.val 4 ++ [128] ++
      List.replicate (128 - 8 - (sr.«at».val + 5)) 0 ++
      BSlhDsa128.Sha256.be ((absorbed.length + 4) * 8) 8
    have htail_len : tail.length = 128 := by simp [tail, hrem_len, hctr_len, hbe8]; omega
    have hdiv : (absorbed.take (64 * (absorbed.length / 64)) ++ tail).length / 64 =
        absorbed.length / 64 + 2 := by
      rw [List.length_append, hfull_len, htail_len]; omega
    rw [hdiv, blocks_append _ _ _ _ 2 hfull_len]
    have htail_eq : absorbed.drop (64 * (absorbed.length / 64)) ++ BSlhDsa128.be ctr.val 4 ++
        ([128] ++ List.replicate (128 - 8 - (sr.«at».val + 5)) 0 ++
          BSlhDsa128.Sha256.be ((absorbed.length + 4) * 8) 8) = tail := by
      simp [tail, List.append_assoc]
    have hts : tail = tail.take 64 ++ tail.drop 64 := (List.take_append_drop 64 tail).symm
    have hb2 : BSlhDsa128.Sha256.blocks (BSlhDsa128.Sha256.blocks BSlhDsa128.Sha256.iv
        (absorbed.length / 64) (absorbed.take (64 * (absorbed.length / 64)))) 2 tail =
        BSlhDsa128.Sha256.compress
          (BSlhDsa128.Sha256.compress (BSlhDsa128.Sha256.blocks BSlhDsa128.Sha256.iv
            (absorbed.length / 64) (absorbed.take (64 * (absorbed.length / 64)))) (tail.take 64))
          (tail.drop 64) := by
      conv_lhs => rw [hts]
      exact blocks_two _ _ _ (by simp [htail_len]) (by simp [htail_len])
    rw [hb2]
    apply stateDigest_compress_congr
    · exact congrArg₂ BSlhDsa128.Sha256.compress hsh (congrArg (List.take 64) htail_eq)
    · exact congrArg (List.drop 64) htail_eq
  · have hend64 : endN = 64 := by rw [hend, ite_eq_right hgt]
    have htwo_f : sr.two = false := by rw [htwo]; simp [hgt]
    have hz : (119 - (absorbed.length + 4) % 64) % 64 = 64 - 8 - (sr.«at».val + 5) := by
      rw [Nat.add_mod, ← hslen]; omega
    simp only [hend64, htwo_f, Bool.false_eq_true, ↓reduceIte, hz]
    set tail := absorbed.drop (64 * (absorbed.length / 64)) ++ BSlhDsa128.be ctr.val 4 ++ [128] ++
      List.replicate (64 - 8 - (sr.«at».val + 5)) 0 ++
      BSlhDsa128.Sha256.be ((absorbed.length + 4) * 8) 8
    have htail_len : tail.length = 64 := by simp [tail, hrem_len, hctr_len, hbe8]; omega
    have hdiv : (absorbed.take (64 * (absorbed.length / 64)) ++ tail).length / 64 =
        absorbed.length / 64 + 1 := by
      rw [List.length_append, hfull_len, htail_len]; omega
    rw [hdiv, blocks_append _ _ _ _ 1 hfull_len, blocks_one _ _ htail_len]
    have htake64 : (absorbed.drop (64 * (absorbed.length / 64)) ++ BSlhDsa128.be ctr.val 4 ++
        ([128] ++ List.replicate (64 - 8 - (sr.«at».val + 5)) 0 ++
          BSlhDsa128.Sha256.be ((absorbed.length + 4) * 8) 8 ++
          List.replicate (128 - 64) 0)).take 64 = tail := by
      have hre : absorbed.drop (64 * (absorbed.length / 64)) ++ BSlhDsa128.be ctr.val 4 ++
          ([128] ++ List.replicate (64 - 8 - (sr.«at».val + 5)) 0 ++
            BSlhDsa128.Sha256.be ((absorbed.length + 4) * 8) 8 ++
            List.replicate (128 - 64) 0) = tail ++ List.replicate (128 - 64) 0 := by
        simp [tail, List.append_assoc]
      rw [hre, List.take_left' htail_len]
    exact stateDigest_compress_congr hsh htake64

set_option maxHeartbeats 400000 in
/-- `lanes.State.search` builds the exact 1-block or 2-block SHA-256 template for appending any
4-byte big-endian counter `ctr` to `absorbed`, for every `absorbed.length + 4 < 2^61`. -/
theorem lanes_state_search_spec (st : lanes.State) (absorbed : Bytes)
    (hinv : StateInv st absorbed) (hlen : absorbed.length + 4 < 2 ^ 61) :
    lanes.State.search st ⦃ sr =>
      sr.«at» = st.len ∧
      sr.two = decide (st.len.val + 13 > 64) ∧
      ∀ ctr : U32, evalSearch sr ctr = BSlhDsa128.Sha256.hash (absorbed ++ BSlhDsa128.be ctr.val 4) ⦄ := by
  rcases hinv with ⟨hslen, hstot, hsh, hsbuf⟩
  have hslt : st.len.val < 64 := by rw [hslen]; exact Nat.mod_lt _ (by decide)
  unfold lanes.State.search
  let b0 := Array.repeat 128#usize 0#u8
  apply spec_bind (array_index_mut_rangeTo_setSlice b0 st.len (by scalar_tac))
  rintro ⟨s, back⟩ ⟨_, hslen', hback⟩
  step as ⟨s1, hs1⟩
  have hs1_len : s1.length = st.len.val := by
    change s1.val.length = st.len.val
    rw [hs1]; simp; omega
  step as ⟨s2, hs2⟩
  have hs2_len : s2.length = st.len.val := by rw [hs2, hs1_len]
  step as ⟨i, hi⟩
  step as ⟨b2, hb2⟩
  step as ⟨i1, hi1⟩
  refine spec_bind (Pₘ := fun endIdx : Usize =>
    endIdx.val = if st.len.val + 13 > 64 then 128 else 64) ?_ ?_
  · split
    · rename_i hgt
      rw [spec_ok, ite_eq_left (by scalar_tac)]; rfl
    · rename_i hle
      rw [spec_ok, ite_eq_right (by scalar_tac)]; rfl
  · intro endIdx hend
    have hend_ge : 8 ≤ endIdx.val := by rw [hend]; split <;> omega
    have hend_le : endIdx.val ≤ 128 := by rw [hend]; split <;> omega
    step as ⟨i2, hi2⟩
    apply spec_bind (array_index_mut_range_setSlice b2 i2 endIdx (by omega) (by scalar_tac))
    rintro ⟨s3, back1⟩ ⟨_, hs3_len, hback1⟩
    have hi3_le : st.total.val + 4 ≤ U64.max := by rw [hstot]; scalar_tac
    step as ⟨i3, hi3⟩
    have hi4_le : i3.val * 8 ≤ U64.max := by rw [hi3, hstot]; scalar_tac
    step as ⟨i4, hi4⟩
    step as ⟨a, ha⟩
    step as ⟨s4, hs4⟩
    step as ⟨s5, hs5⟩
    have htwo : decide (i1 > 64#usize) = decide (st.len.val + 13 > 64) := by
      apply decide_eq_decide.mpr
      constructor <;> intro h' <;> scalar_tac
    refine ⟨by simpa using htwo, ?_⟩
    intro ctr
    have hs5_len : s5.length = endIdx.val - i2.val := by
      change s5.val.length = endIdx.val - i2.val
      rw [hs5, hs4, Array.val_to_slice]; simp; omega
    have hb1_bytes : b_slh_dsa_128.toBytes (back s2).val =
        absorbed.drop (64 * (absorbed.length / 64)) ++ List.replicate (128 - st.len.val) 0 := by
      rw [hback s2 hs2_len, hs2, hs1, List.slice, List.drop_zero, Nat.sub_zero, Array.val_to_slice,
        toBytes_append, hsbuf]
      have hdrop_b0 : b0.val.drop st.len.val = List.replicate (128 - st.len.val) 0#u8 := by
        show (Array.repeat 128#usize 0#u8).val.drop st.len.val = List.replicate (128 - st.len.val) 0#u8
        rw [array_repeat_128_val, List.drop_replicate]
      rw [hdrop_b0, toBytes_replicate', toBytes_zero']
    have hrem_len : (absorbed.drop (64 * (absorbed.length / 64))).length = st.len.val := by
      simp [hslen]; omega
    have hb2_bytes : b_slh_dsa_128.toBytes b2.val =
        absorbed.drop (64 * (absorbed.length / 64)) ++ [0, 0, 0, 0, 128] ++
        List.replicate (128 - (st.len.val + 5)) 0 := by
      rw [hb2, Array.set_val_eq, toBytes_set', hb1_bytes, toBytes_128']
      rw [List.set_append_right _ _ (by omega), hrem_len, hi, show st.len.val + 4 - st.len.val = 4 by omega]
      have hrep : List.replicate (128 - st.len.val) (0 : UInt8) =
          [0, 0, 0, 0, 0] ++ List.replicate (128 - (st.len.val + 5)) 0 := by
        have : 128 - st.len.val = 5 + (128 - (st.len.val + 5)) := by omega
        rw [this, List.replicate_add]; rfl
      rw [hrep, List.set_append_left _ _ (by decide)]
      simp [List.append_assoc]
    have ha_bytes : b_slh_dsa_128.toBytes a.val =
        BSlhDsa128.Sha256.be ((absorbed.length + 4) * 8) 8 := by
      rw [ha, toBytes_mk_toBEBytes 8 i4.bv, sha256_be_eq_be]
      change be i4.val 8 = be ((absorbed.length + 4) * 8) 8
      rw [hi4, hi3, hstot]
    have hb3_bytes : b_slh_dsa_128.toBytes (back1 s5).val =
        (absorbed.drop (64 * (absorbed.length / 64)) ++ [0, 0, 0, 0, 128] ++
          List.replicate (endIdx.val - 8 - (st.len.val + 5)) 0 ++
          BSlhDsa128.Sha256.be ((absorbed.length + 4) * 8) 8) ++
        List.replicate (128 - endIdx.val) 0 := by
      rw [hback1 s5 hs5_len, toBytes_append, toBytes_append, toBytes_take', toBytes_drop',
        hs5, hs4, Array.val_to_slice, ha_bytes, hb2_bytes]
      have h5_le : st.len.val + 5 ≤ i2.val := by rw [hi2, hend]; split <;> omega
      have hpref_len : (absorbed.drop (64 * (absorbed.length / 64)) ++ [0, 0, 0, 0, 128]).length = st.len.val + 5 := by
        simp [hrem_len]
      have h5_end : (absorbed.drop (64 * (absorbed.length / 64)) ++ [0, 0, 0, 0, 128]).length ≤ endIdx.val := by
        rw [hpref_len]; omega
      rw [List.take_append, List.take_of_length_le (by omega), hpref_len, List.take_replicate,
        show min (i2.val - (st.len.val + 5)) (128 - (st.len.val + 5)) = endIdx.val - 8 - (st.len.val + 5) by omega]
      rw [List.drop_append, List.drop_eq_nil_of_le h5_end, List.nil_append, hpref_len, List.drop_replicate,
        show 128 - (st.len.val + 5) - (endIdx.val - (st.len.val + 5)) = 128 - endIdx.val by omega]
    exact evalSearch_eq_sha256
      { h := st.h, b := back1 s5, «at» := st.len, two := decide (i1 > 64#usize) }
      absorbed endIdx.val hslen hsh hend htwo hb3_bytes ctr

/-- Pure `Array.map` specification for stateless `FnMut` instances (`call_mut` leaves state unchanged). -/
theorem array_map_stateless_spec {T F U : Type _} {N : Usize}
    (inst : core.ops.function.FnMut F T U) (P : T → U → Prop)
    (a : Array T N) (f : F)
    (hcall : ∀ x ∈ a.val, inst.call_mut f x ⦃ (y, f') => P x y ∧ f' = f ⦄) :
    b_slh_dsa_128_sign.core.array.Array.map inst a f ⦃ out =>
      ∀ i (hi : i < N.val),
        P (a.val[i]'(by rw [a.property]; exact hi)) (out.val[i]'(by rw [out.property]; exact hi)) ⦄ := by
  have hlist : ∀ (xs : List T),
      (∀ x ∈ xs, inst.call_mut f x ⦃ (y, f') => P x y ∧ f' = f ⦄) →
      b_slh_dsa_128_sign.mapListM inst xs f ⦃ res =>
        res.2 = f ∧ ∀ i (hi : i < xs.length), P (xs[i]'hi) (res.1.val[i]'(by rw [res.1.property]; exact hi)) ⦄ := by
    intro xs
    induction xs with
    | nil =>
      intro _
      simp [b_slh_dsa_128_sign.mapListM, spec_ok]
    | cons x xs ih =>
      intro hc
      unfold b_slh_dsa_128_sign.mapListM
      apply spec_bind (hc x (List.mem_cons_self ..))
      rintro ⟨y, f1⟩ ⟨hxy, hf1⟩
      subst hf1
      apply spec_bind (ih (fun z hz => hc z (List.mem_cons_of_mem _ hz)))
      rintro ⟨⟨ys, hys⟩, f2⟩ ⟨hf2, hall⟩
      rw [spec_ok]
      refine ⟨hf2, fun i hi => ?_⟩
      cases i with
      | zero => simpa using hxy
      | succ j => simpa using hall j (Nat.lt_of_succ_lt_succ hi)
  unfold b_slh_dsa_128_sign.core.array.Array.map
  apply spec_bind (hlist a.val hcall)
  rintro ⟨⟨ys, hys⟩, _⟩ ⟨_, hall⟩
  rw [spec_ok]
  intro i hi
  simpa [Array.from_val] using hall i (by rw [a.property]; exact hi)

/-- `lanes.hash4` computes `BSlhDsa128.Sha256.hash` independently on all four lanes for every
message length `L ≤ 119`. -/
theorem lanes_hash4_spec {L : Usize} (hL : L.val ≤ 119) (m : Array (Array U8 L) 4#usize) :
    lanes.hash4 m ⦃ out =>
      ∀ i (hi : i < 4),
        b_slh_dsa_128.toBytes (out.val[i]'(by rw [out.property]; exact hi)).val =
          (BSlhDsa128.Sha256.hash (b_slh_dsa_128.toBytes (m.val[i]'(by rw [m.property]; exact hi)).val)).toList ⦄ := by
  unfold lanes.hash4
  step as ⟨i, hi⟩
  refine spec_bind (Pₘ := fun endIdx : Usize =>
    endIdx.val = if L.val + 9 > 64 then 128 else 64) ?_ ?_
  · split
    · rename_i hgt
      rw [spec_ok, ite_eq_left (by scalar_tac)]; rfl
    · rename_i hle
      rw [spec_ok, ite_eq_right (by scalar_tac)]; rfl
  · intro endIdx hend
    have hend_ge : 8 ≤ endIdx.val := by rw [hend]; split <;> omega
    have hend_le : endIdx.val ≤ 128 := by rw [hend]; split <;> omega
    let P0 : Array U8 L → Array U8 128#usize → Prop := fun mi bi =>
      b_slh_dsa_128.toBytes bi.val =
        (b_slh_dsa_128.toBytes mi.val ++ [128] ++
          List.replicate (endIdx.val - 8 - (L.val + 1)) 0 ++
          BSlhDsa128.Sha256.be (L.val * 8) 8) ++
        List.replicate (128 - endIdx.val) 0
    have hclos0 : ∀ mi ∈ m.val,
        (lanes.hash4.closure.Insts.CoreOpsFunctionFnMutTupleArrayU8LArrayU8128 L).call_mut endIdx mi ⦃ (bi, c') =>
          P0 mi bi ∧ c' = endIdx ⦄ := by
      intro mi _
      change lanes.hash4.closure.Insts.CoreOpsFunctionFnMutTupleArrayU8LArrayU8128.call_mut endIdx mi ⦃ _ => _ ⦄
      unfold lanes.hash4.closure.Insts.CoreOpsFunctionFnMutTupleArrayU8LArrayU8128.call_mut
      let bi0 := Array.repeat 128#usize 0#u8
      apply spec_bind (array_index_mut_rangeTo_setSlice bi0 L (by scalar_tac))
      rintro ⟨s, back⟩ ⟨_, _, hback⟩
      step as ⟨s1, hs1⟩
      have hs1_len : s1.length = L.val := by
        change s1.val.length = L.val; rw [hs1, Array.val_to_slice]; exact mi.property
      step as ⟨s2, hs2⟩
      have hs2_len : s2.length = L.val := by rw [hs2, hs1_len]
      step as ⟨bi2, hbi2⟩
      step as ⟨i0, hi0⟩
      apply spec_bind (array_index_mut_range_setSlice bi2 i0 endIdx (by omega) (by scalar_tac))
      rintro ⟨s3, back1⟩ ⟨_, _, hback1⟩
      step as ⟨i1, hi1⟩
      have hi1_val : i1.val = L.val := by
        rw [hi1, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (by omega)]
      step as ⟨i2, hi2⟩
      step as ⟨a, ha⟩
      step as ⟨s4, hs4⟩
      step as ⟨s5, hs5⟩
      have hs5_len : s5.length = endIdx.val - i0.val := by
        change s5.val.length = endIdx.val - i0.val
        rw [hs5, hs4, Array.val_to_slice]; simp; omega
      have hmi_len : (b_slh_dsa_128.toBytes mi.val).length = L.val := by simp [mi.property]
      have hbi1 : b_slh_dsa_128.toBytes (back s2).val =
          b_slh_dsa_128.toBytes mi.val ++ List.replicate (128 - L.val) 0 := by
        rw [hback s2 hs2_len, hs2, hs1, Array.val_to_slice, toBytes_append]
        have hdrop_bi0 : bi0.val.drop L.val = List.replicate (128 - L.val) 0#u8 := by
          show (Array.repeat 128#usize 0#u8).val.drop L.val = List.replicate (128 - L.val) 0#u8
          rw [array_repeat_128_val, List.drop_replicate]
        rw [hdrop_bi0, toBytes_replicate', toBytes_zero']
      have hbi2_bytes : b_slh_dsa_128.toBytes bi2.val =
          b_slh_dsa_128.toBytes mi.val ++ [128] ++ List.replicate (128 - (L.val + 1)) 0 := by
        rw [hbi2, Array.set_val_eq, toBytes_set', hbi1, toBytes_128']
        rw [List.set_append_right _ _ (by omega), hmi_len, Nat.sub_self]
        have hrep : List.replicate (128 - L.val) (0 : UInt8) = 0 :: List.replicate (128 - (L.val + 1)) 0 := by
          rw [show 128 - L.val = (128 - (L.val + 1)) + 1 by omega, List.replicate_succ]
        rw [hrep, List.set_cons_zero]
        simp [List.append_assoc]
      have ha_bytes : b_slh_dsa_128.toBytes a.val = BSlhDsa128.Sha256.be (L.val * 8) 8 := by
        rw [ha, toBytes_mk_toBEBytes 8 i2.bv, sha256_be_eq_be]
        change be i2.val 8 = be (L.val * 8) 8
        rw [hi2, hi1_val, Nat.mul_comm]
      show b_slh_dsa_128.toBytes (back1 s5).val = _
      rw [hback1 s5 hs5_len, toBytes_append, toBytes_append, toBytes_take', toBytes_drop',
        hs5, hs4, Array.val_to_slice, ha_bytes, hbi2_bytes]
      have hL1_le : L.val + 1 ≤ i0.val := by rw [hi0, hend]; split <;> omega
      have hpref_len : (b_slh_dsa_128.toBytes mi.val ++ [128]).length = L.val + 1 := by simp [hmi_len]
      rw [List.take_append, List.take_of_length_le (by omega), hpref_len, List.take_replicate,
        show min (i0.val - (L.val + 1)) (128 - (L.val + 1)) = endIdx.val - 8 - (L.val + 1) by omega]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hpref_len, List.drop_replicate,
        show 128 - (L.val + 1) - (endIdx.val - (L.val + 1)) = 128 - endIdx.val by omega]
    apply spec_bind (array_map_stateless_spec
      (lanes.hash4.closure.Insts.CoreOpsFunctionFnMutTupleArrayU8LArrayU8128 L) P0 m endIdx hclos0)
    intro b hb
    let P1 : Array U8 128#usize → Array U8 64#usize → Prop := fun bi blk0 => blk0.val = bi.val.take 64
    have hclos1 : ∀ bi ∈ b.val,
        (lanes.hash4.closure_1.Insts.CoreOpsFunctionFnMutTupleArrayU8128ArrayU864 L).call_mut () bi ⦃ (blk0, u') =>
          P1 bi blk0 ∧ u' = () ⦄ := by
      intro bi _
      change lanes.hash4.closure_1.Insts.CoreOpsFunctionFnMutTupleArrayU8128ArrayU864.call_mut () bi ⦃ _ => _ ⦄
      unfold lanes.hash4.closure_1.Insts.CoreOpsFunctionFnMutTupleArrayU8128ArrayU864.call_mut
      step as ⟨s_sl, hs_sl⟩
      step as ⟨r_res, hr_res⟩
      have hr_ok : ∃ v, r_res = core.result.Result.Ok v := by cases r_res <;> simp_all
      step as ⟨blk0, hblk0⟩
      dsimp only [P1]
      have h1 : blk0.val = s_sl.val := by simpa [hblk0] using hr_res
      rw [h1, hs_sl, List.slice, List.drop_zero, Nat.sub_zero, Array.val_to_slice]
    apply spec_bind (array_map_stateless_spec
      (lanes.hash4.closure_1.Insts.CoreOpsFunctionFnMutTupleArrayU8128ArrayU864 L) P1 b () hclos1)
    intro a ha
    let h0 := Array.repeat 4#usize lanes.IV
    apply spec_bind (lanes_compress4_spec h0 a)
    intro h1 hh1
    refine spec_bind (Pₘ := fun h2 : Array (Array U32 u8) u4 =>
      ∀ j (hj : j < 4),
        wordsToState (h2.val[j]'(by rw [h2.property]; exact hj)) =
          let mj := b_slh_dsa_128.toBytes (m.val[j]'(by rw [m.property]; exact hj)).val
          let padded := mj ++ [128] ++ List.replicate ((119 - mj.length % 64) % 64) 0 ++
            BSlhDsa128.Sha256.be (mj.length * 8) 8
          BSlhDsa128.Sha256.blocks BSlhDsa128.Sha256.iv (padded.length / 64) padded) ?_ ?_
    · split
      · rename_i hgt
        have hgt' : L.val + 9 > 64 := by scalar_tac
        have hend128 : endIdx.val = 128 := by rw [hend, ite_eq_left hgt']
        let P2 : Array U8 128#usize → Array U8 64#usize → Prop := fun bi blk1 => blk1.val = bi.val.drop 64
        have hclos2 : ∀ bi ∈ b.val,
            (lanes.hash4.closure_2.Insts.CoreOpsFunctionFnMutTupleArrayU8128ArrayU864 L).call_mut () bi ⦃ (blk1, u') =>
              P2 bi blk1 ∧ u' = () ⦄ := by
          intro bi _
          change lanes.hash4.closure_2.Insts.CoreOpsFunctionFnMutTupleArrayU8128ArrayU864.call_mut () bi ⦃ _ => _ ⦄
          unfold lanes.hash4.closure_2.Insts.CoreOpsFunctionFnMutTupleArrayU8128ArrayU864.call_mut
          step as ⟨s_sl, hs_sl⟩
          step as ⟨r_res, hr_res⟩
          have hr_ok : ∃ v, r_res = core.result.Result.Ok v := by cases r_res <;> simp_all
          step as ⟨blk1, hblk1⟩
          dsimp only [P2]
          have h1 : blk1.val = s_sl.val := by simpa [hblk1] using hr_res
          rw [h1, hs_sl, Array.val_to_slice]
        apply spec_bind (array_map_stateless_spec
          (lanes.hash4.closure_2.Insts.CoreOpsFunctionFnMutTupleArrayU8128ArrayU864 L) P2 b () hclos2)
        intro a1 ha1
        apply spec_mono (lanes_compress4_spec h1 a1)
        intro h2 hh2 j hj
        have hlen_mj : (b_slh_dsa_128.toBytes (m.val[j]'(by rw [m.property]; exact hj)).val).length = L.val := by
          simp [(m.val[j]'(by rw [m.property]; exact hj)).property]
        have hz : (119 - L.val % 64) % 64 = 128 - 8 - (L.val + 1) := by omega
        have hbj : b_slh_dsa_128.toBytes (b.val[j]'(by rw [b.property]; exact hj)).val =
            b_slh_dsa_128.toBytes (m.val[j]'(by rw [m.property]; exact hj)).val ++ [128] ++
            List.replicate ((119 - L.val % 64) % 64) 0 ++ BSlhDsa128.Sha256.be (L.val * 8) 8 := by
          have := hb j hj
          simpa [P0, hend128, hz] using this
        have hbj_len : (b_slh_dsa_128.toBytes (b.val[j]'(by rw [b.property]; exact hj)).val).length = 128 := by
          simp [(b.val[j]'(by rw [b.property]; exact hj)).property]
        have hh0j : wordsToState (h0.val[j]'(by rw [h0.property]; exact hj)) = BSlhDsa128.Sha256.iv := by
          simp only [h0, Array.repeat_val, List.getElem_replicate]
          exact wordsToState_IV
        rw [hh2 j hj, hh1 j hj, hh0j, ha j hj, ha1 j hj, toBytes_take', toBytes_drop']
        dsimp only
        rw [hlen_mj, ← hbj, hbj_len, show (128 : Nat) / 64 = 2 from rfl]
        have hs : b_slh_dsa_128.toBytes (b.val[j]'(by rw [b.property]; exact hj)).val =
            (b_slh_dsa_128.toBytes (b.val[j]'(by rw [b.property]; exact hj)).val).take 64 ++
            (b_slh_dsa_128.toBytes (b.val[j]'(by rw [b.property]; exact hj)).val).drop 64 :=
          (List.take_append_drop 64 _).symm
        conv_rhs => rw [hs]
        exact (blocks_two _ _ _ (by simp [hbj_len]) (by simp [hbj_len])).symm
      · rename_i hle
        have hle' : ¬ (L.val + 9 > 64) := by scalar_tac
        have hend64 : endIdx.val = 64 := by rw [hend, ite_eq_right hle']
        rw [spec_ok]
        intro j hj
        have hlen_mj : (b_slh_dsa_128.toBytes (m.val[j]'(by rw [m.property]; exact hj)).val).length = L.val := by
          simp [(m.val[j]'(by rw [m.property]; exact hj)).property]
        have hz : (119 - L.val % 64) % 64 = 64 - 8 - (L.val + 1) := by omega
        have hpad_len : (b_slh_dsa_128.toBytes (m.val[j]'(by rw [m.property]; exact hj)).val ++ [128] ++
            List.replicate ((119 - L.val % 64) % 64) 0 ++ BSlhDsa128.Sha256.be (L.val * 8) 8).length = 64 := by
          have hbe8 : (BSlhDsa128.Sha256.be (L.val * 8) 8).length = 8 := by simp [BSlhDsa128.Sha256.be]
          simp [hlen_mj, hz, hbe8]; omega
        have hbj_take : (b_slh_dsa_128.toBytes (b.val[j]'(by rw [b.property]; exact hj)).val).take 64 =
            b_slh_dsa_128.toBytes (m.val[j]'(by rw [m.property]; exact hj)).val ++ [128] ++
            List.replicate ((119 - L.val % 64) % 64) 0 ++ BSlhDsa128.Sha256.be (L.val * 8) 8 := by
          have := hb j hj
          simp only [P0, hend64] at this
          rw [this, ← hz, List.take_left' hpad_len]
        have hh0j : wordsToState (h0.val[j]'(by rw [h0.property]; exact hj)) = BSlhDsa128.Sha256.iv := by
          simp only [h0, Array.repeat_val, List.getElem_replicate]
          exact wordsToState_IV
        rw [hh1 j hj, hh0j, ha j hj, toBytes_take', hbj_take]
        dsimp only
        rw [hlen_mj, hpad_len, show (64 : Nat) / 64 = 1 from rfl]
        exact (blocks_one _ _ hpad_len).symm
    · intro h2 hh2
      let PD : Array U32 8#usize → Array U8 32#usize → Prop := fun w dg =>
        b_slh_dsa_128.toBytes dg.val = (BSlhDsa128.Sha256.stateDigest (wordsToState w)).toList
      have hclosD : ∀ w ∈ h2.val,
          P.Insts.CoreOpsFunctionFnMutTupleArrayU328ArrayU832.call_mut lanes.digest w ⦃ (dg, f') =>
            PD w dg ∧ f' = lanes.digest ⦄ := by
        intro w _
        unfold P.Insts.CoreOpsFunctionFnMutTupleArrayU328ArrayU832.call_mut
        apply spec_bind (lanes_digest_spec w)
        intro dg hdg
        rw [spec_ok]
        exact ⟨hdg, rfl⟩
      apply spec_mono (array_map_stateless_spec P.Insts.CoreOpsFunctionFnMutTupleArrayU328ArrayU832 PD h2 lanes.digest hclosD)
      intro out hout j hj
      rw [hout j hj, hh2 j hj]
      rfl

/-- `lanes.block44` writes the exact FIPS 180-4 1-block padded 44-byte message `prefix ∥ value`. -/
theorem lanes_block44_spec (b : Array U8 64#usize) (pre : Array U8 28#usize) (val : Array U8 16#usize) :
    lanes.block44 b pre val ⦃ b' =>
      b_slh_dsa_128.toBytes b'.val =
        b_slh_dsa_128.toBytes pre.val ++ b_slh_dsa_128.toBytes val.val ++
        [128] ++ List.replicate 17 0 ++ [1, 96] ⦄ := by
  unfold lanes.block44
  apply spec_bind (array_index_mut_rangeTo_setSlice b 28#usize (by decide))
  rintro ⟨s, back⟩ ⟨_, _, hback⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  have hb1 : (back s2).val = pre.val ++ b.val.drop 28 := by
    have hs2_len : s2.length = (28#usize).val := by
      change s2.val.length = 28; rw [hs2, hs1, Array.val_to_slice]; exact pre.property
    rw [hback s2 hs2_len, hs2, hs1, Array.val_to_slice]; rfl
  apply spec_bind (array_index_mut_range_setSlice (back s2) 28#usize 44#usize (by scalar_tac) (by scalar_tac))
  rintro ⟨s3, back1⟩ ⟨_, _, hback1⟩
  step as ⟨s4, hs4⟩
  step as ⟨s5, hs5⟩
  have hb2 : (back1 s5).val = pre.val ++ val.val ++ b.val.drop 44 := by
    have hs5_len : s5.length = (44#usize).val - (28#usize).val := by
      change s5.val.length = 16; rw [hs5, hs4, Array.val_to_slice]; exact val.property
    rw [hback1 s5 hs5_len, hs5, hs4, Array.val_to_slice]
    change (back s2).val.take 28 ++ val.val ++ (back s2).val.drop 44 = _
    have hpre28 : pre.val.length = 28 := pre.property
    rw [hb1, List.take_left' hpre28, List.drop_append, List.drop_eq_nil_of_le (by omega),
      List.nil_append, hpre28, List.drop_drop]
  step as ⟨b3, hb3⟩
  apply spec_bind (array_index_mut_range_setSlice b3 45#usize 62#usize (by scalar_tac) (by scalar_tac))
  rintro ⟨s6, back2⟩ ⟨_, hs6_len, hback2⟩
  step as ⟨s7, hs7_len, hs7⟩
  step as ⟨b5, hb5⟩
  step as ⟨b6, hb6⟩
  have hb3_val : b3.val = pre.val ++ val.val ++ [128#u8] ++ b.val.drop 45 := by
    rw [hb3, Array.set_val_eq, hb2]
    change (pre.val ++ val.val ++ b.val.drop 44).set 44 128#u8 = _
    have h44 : (pre.val ++ val.val).length = 44 := by simp
    rw [List.set_append_right _ _ (by omega), h44, Nat.sub_self]
    have h44lt : 44 < b.val.length := by rw [b.property]; decide
    rw [List.drop_eq_getElem_cons h44lt, List.set_cons_zero]
    simp [List.append_assoc]
  have hb4_val : (back2 s7).val = pre.val ++ val.val ++ [128#u8] ++ List.replicate 17 0#u8 ++ b.val.drop 62 := by
    rw [hback2 s7 (by rw [hs7_len, hs6_len]), hs7, hs6_len]
    change b3.val.take 45 ++ List.replicate 17 0#u8 ++ b3.val.drop 62 = _
    rw [hb3_val]
    have h45 : (pre.val ++ val.val ++ [128#u8]).length = 45 := by simp
    rw [List.take_left' h45]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, h45,
      show 62 - 45 = 17 by rfl, List.drop_drop]
  have hb5_val : b5.val = pre.val ++ val.val ++ [128#u8] ++ List.replicate 17 0#u8 ++ [1#u8] ++ b.val.drop 63 := by
    rw [hb5, Array.set_val_eq, hb4_val]
    change (pre.val ++ val.val ++ [128#u8] ++ List.replicate 17 0#u8 ++ b.val.drop 62).set 62 1#u8 = _
    have h62 : (pre.val ++ val.val ++ [128#u8] ++ List.replicate 17 0#u8).length = 62 := by simp
    rw [List.set_append_right _ _ (by omega), h62, Nat.sub_self]
    have h62lt : 62 < b.val.length := by rw [b.property]; decide
    rw [List.drop_eq_getElem_cons h62lt, List.set_cons_zero]
    simp [List.append_assoc]
  have hb6_val : b6.val = pre.val ++ val.val ++ [128#u8] ++ List.replicate 17 0#u8 ++ [1#u8, 96#u8] := by
    rw [hb6, Array.set_val_eq, hb5_val]
    change (pre.val ++ val.val ++ [128#u8] ++ List.replicate 17 0#u8 ++ [1#u8] ++ b.val.drop 63).set 63 96#u8 = _
    have h63 : (pre.val ++ val.val ++ [128#u8] ++ List.replicate 17 0#u8 ++ [1#u8]).length = 63 := by simp
    rw [List.set_append_right _ _ (by omega), h63, Nat.sub_self]
    have h63lt : 63 < b.val.length := by rw [b.property]; decide
    rw [List.drop_eq_getElem_cons h63lt, List.set_cons_zero]
    have hdrop64 : b.val.drop 64 = [] := List.drop_eq_nil_of_le (by rw [b.property]; rfl)
    rw [hdrop64]
    simp [List.append_assoc]
  rw [hb6_val]
  simp [b_slh_dsa_128.toBytes, List.append_assoc]

/-- `lanes.step` hashes a padded 44-byte block `pre ∥ val` with SHA-256 and replaces bytes
`28..44` with `Trunc16(SHA-256(pre ∥ val))`, leaving `pre` and the padding untouched. -/
theorem lanes_step_spec (h : Array U32 8#usize) (b : Array U8 64#usize) (pre val : Bytes)
    (hpre : pre.length = 28) (hval : val.length = 16)
    (hb : b_slh_dsa_128.toBytes b.val = pre ++ val ++ [128] ++ List.replicate 17 0 ++ [1, 96]) :
    lanes.step h b ⦃ (_, b') =>
      b_slh_dsa_128.toBytes b'.val =
        pre ++ (BSlhDsa128.Sha256.hash (pre ++ val)).toList.take 16 ++
        [128] ++ List.replicate 17 0 ++ [1, 96] ⦄ := by
  unfold lanes.step
  apply spec_bind (lanes_compress_spec lanes.IV b)
  intro h1 hh1
  apply spec_bind (lanes_put_value_spec b h1)
  intro b1 hb1
  rw [spec_ok]
  change b_slh_dsa_128.toBytes b1.val = _
  rw [hb1, hh1, wordsToState_IV, hb]
  have h44 : (pre ++ val).length = 44 := by simp [hpre, hval]
  have hpad44 : pre ++ val ++ [128] ++ List.replicate ((119 - (pre ++ val).length % 64) % 64) 0 ++
      BSlhDsa128.Sha256.be ((pre ++ val).length * 8) 8 =
      pre ++ val ++ [128] ++ List.replicate 17 0 ++ [1, 96] := by
    rw [h44]
    have hbe : BSlhDsa128.Sha256.be (44 * 8) 8 = [0, 0, 0, 0, 0, 0, 1, 96] := by decide
    rw [hbe]
    have hrep : List.replicate ((119 - 44 % 64) % 64) (0 : UInt8) ++ [0, 0, 0, 0, 0, 0, 1, 96] =
        List.replicate 17 0 ++ [1, 96] := by decide
    simp only [List.append_assoc, hrep]
  have hhash : BSlhDsa128.Sha256.stateDigest (BSlhDsa128.Sha256.compress BSlhDsa128.Sha256.iv
      (pre ++ val ++ [128] ++ List.replicate 17 0 ++ [1, 96])) =
      BSlhDsa128.Sha256.hash (pre ++ val) := by
    unfold BSlhDsa128.Sha256.hash
    dsimp only
    rw [hpad44]
    have hlen64 : (pre ++ val ++ [128] ++ List.replicate 17 0 ++ [1, 96]).length = 64 := by
      simp [hpre, hval]
    rw [hlen64, show (64 : Nat) / 64 = 1 from rfl, blocks_one _ _ hlen64]
  rw [hhash]
  have htake28 : (pre ++ val ++ [128] ++ List.replicate 17 0 ++ [1, 96]).take 28 = pre := by
    simp only [List.append_assoc]; exact List.take_left' hpre
  have hdrop44 : (pre ++ val ++ [128] ++ List.replicate 17 0 ++ [1, 96]).drop 44 =
      [128] ++ List.replicate 17 0 ++ [1, 96] := by
    have hre : pre ++ val ++ [128] ++ List.replicate 17 0 ++ [1, 96] =
        (pre ++ val) ++ ([128] ++ List.replicate 17 0 ++ [1, 96]) := by simp [List.append_assoc]
    rw [hre, List.drop_left' h44]
  rw [htake28, hdrop44]
  simp [List.append_assoc]


end BSlhDsa128.Refine
