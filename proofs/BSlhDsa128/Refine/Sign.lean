import BSlhDsa128.Refine.SignLanes
import BSlhDsa128.Spec.Sign
import BSlhDsa128.Theorems.Merkle
import BSlhDsa128.Theorems.Shape
import BSlhDsa128.Theorems.Wots

/-! # Refinement: the Aeneas-translated signer core (`sign/src/lib.rs`)

Specifications for the 17 functions extracted from `sign/src/lib.rs`, under their stated hypotheses,
plus a successful-return theorem for `Signer.sign`. These build on the 7 functions and `lanes::IV`
from `sign/src/lanes.rs` proved in `BSlhDsa128.Refine.SignLanes`, against `BSlhDsa128`,
`BSlhDsa128.Sha256`, `BSlhDsa128.Security`, and `BSlhDsa128.Refine`:

1. **Tree shapes, truncation, 4-lane hash wrapper, and lane-rotation invariance**:
   `Shape.{levels, s, arity}`, `Signer.shape`, `trunc`, `h4`, `lane_order`.
2. **Public key, addressed hash inputs, SPEC randomiser, WOTS+C search, FORS secret, WOTS+C chain,
   and authentication path**:
   `Signer.{public_key, prefix, pre, input, randomizer, wots_search, fors_sk, chain}`, `auth`.
3. **Top-level signing wrapper and self-check integrity**:
   `Signer.sign`: context rejection, conditional randomness and signature-result handling, and, for
   every `HashModel` and `SignEnv`, successful-return acceptance by `BSlhDsa128.verify` under the
   stated cached-root hypotheses. Termination and successful signing are not proved.

Trusted items (external or unextracted from `sign/src`): `lanes::{compress, compress4, arm::compress4}`
(`sha2::compress256` and AArch64 NEON SHA-2 intrinsics) and `lanes::{digest, put_value, hmac}`, modelled
by hand; `lanes::{Search::hash4, State::finish4, step4}` (iterator `zip` / region join), which have no
model or refinement theorem; `zeroize` memory erasure on
drop, `getrandom`, `rayon` parallelism (`grind`, `build`, `part`, `Signer::{new, fors, tree_part,
first_counter, wots_leaves, fors_leaves, nodes4}`), and `Signer::signature` (early returns inside
loops, unsupported in Aeneas). -/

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

/-! ## Section 3: `Shape`, `trunc`, `h4`, `lane_order`, and `Signer` address/key helpers -/

/-- `Shape.levels` returns `h − q`, the number of tree levels above the leaves. -/
theorem shape_levels_spec (sh : Shape) (h : sh.q.val ≤ sh.h.val) :
    Shape.levels sh ⦃ r => r.val = sh.h.val - sh.q.val ⦄ := by
  unfold Shape.levels
  step*

/-- `Shape.s` returns `s(t) = 2t` for `t ≤ q` and `q + t` for `t > q` (SPEC "Trees"). -/
theorem shape_s_spec (sh : Shape) (t : Usize)
    (h1 : 2 * t.val ≤ Usize.max) (h2 : sh.q.val + t.val ≤ Usize.max) :
    Shape.s sh t ⦃ r => r.val = if t.val ≤ sh.q.val then 2 * t.val else sh.q.val + t.val ⦄ := by
  unfold Shape.s
  split
  · step*
  · step*

/-- `Shape.arity` returns `4` for quaternary levels `t ≤ q` and `2` for binary levels `t > q`. -/
theorem shape_arity_spec (sh : Shape) (t : Usize) :
    Shape.arity sh t ⦃ r => r.val = if t.val ≤ sh.q.val then 4 else 2 ⦄ := by
  unfold Shape.arity
  split
  · rename_i hle
    rw [spec_ok, ite_eq_left (by scalar_tac)]; rfl
  · rename_i hgt
    rw [spec_ok, ite_eq_right (by scalar_tac)]; rfl

/-- `Signer.shape` reads tree height and quaternary level count for layer `j < 2`. -/
theorem signer_shape_spec (self : Signer) (j : Usize) (hj : j.val < 2) :
    Signer.shape self j ⦃ sh =>
      sh.h.val = (self.p.tree_heights.val[j.val]'(by rw [self.p.tree_heights.property]; exact hj)).val ∧
      sh.q.val = (self.p.tree_quat.val[j.val]'(by rw [self.p.tree_quat.property]; exact hj)).val ⦄ := by
  unfold Signer.shape
  step*

/-- `b_slh_dsa_128_sign.trunc` returns the first 16 bytes (`Trunc16`) of a 32-byte digest. -/
theorem trunc_spec (d : Array U8 32#usize) :
    b_slh_dsa_128_sign.trunc d ⦃ r => b_slh_dsa_128.toBytes r.val = (b_slh_dsa_128.toBytes d.val).take 16 ⦄ := by
  unfold b_slh_dsa_128_sign.trunc b_slh_dsa_128_sign.b_slh_dsa_128.hash.N _root_.b_slh_dsa_128.hash.N
  rw [bind_ok]
  step as ⟨s, hs⟩
  step as ⟨r_res, hr_res⟩
  have hr_ok : ∃ v, r_res = core.result.Result.Ok v := by cases r_res <;> simp_all
  step as ⟨out, hout⟩
  have h1 : out.val = s.val := by simpa [hout] using hr_res
  rw [← toBytes_take', h1, hs, List.slice, List.drop_zero, Nat.sub_zero, Array.val_to_slice]

/-- `h4` evaluates `Trunc16(SHA-256(input(i)))` for `i = 0, 1, 2, 3` and any `L ≤ 119`. -/
theorem h4_spec {T1 : Type _} {L : Usize} (hL : L.val ≤ 119)
    (inst : core.ops.function.Fn T1 Usize (Array U8 L))
    (input : T1) (f : Nat → Bytes)
    (hcall : ∀ k : Usize, k.val < 4 →
      inst.FnMutInst.call_mut input k ⦃ (a, inp') => b_slh_dsa_128.toBytes a.val = f k.val ∧ inp' = input ⦄) :
    h4 inst input ⦃ out =>
      ∀ i (hi : i < 4),
        b_slh_dsa_128.toBytes (out.val[i]'(by rw [out.property]; exact hi)).val =
          (BSlhDsa128.Sha256.hash (f i)).toList.take 16 ⦄ := by
  unfold h4
  let idxs : Array Usize 4#usize := Array.make 4#usize [0#usize, 1#usize, 2#usize, 3#usize]
  let P1 : Usize → Array U8 L → Prop := fun x a => b_slh_dsa_128.toBytes a.val = f x.val
  have hmap1 : ∀ x ∈ idxs.val,
      inst.FnMutInst.call_mut input x ⦃ (a, inp') => P1 x a ∧ inp' = input ⦄ := by
    intro x hx
    simp only [idxs, Array.make_val, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact hcall _ (by decide)
  apply spec_bind (array_map_stateless_spec inst.FnMutInst P1 idxs input hmap1)
  intro a ha
  apply spec_bind (lanes_hash4_spec hL a)
  intro a1 ha1
  let P2 : Array U8 32#usize → Array U8 16#usize → Prop := fun d t =>
    b_slh_dsa_128.toBytes t.val = (b_slh_dsa_128.toBytes d.val).take 16
  have hmap2 : ∀ d ∈ a1.val,
      P.Insts.CoreOpsFunctionFnMutTupleArrayU832ArrayU816.call_mut b_slh_dsa_128_sign.trunc d ⦃ (t, f') =>
        P2 d t ∧ f' = b_slh_dsa_128_sign.trunc ⦄ := by
    intro d _
    unfold P.Insts.CoreOpsFunctionFnMutTupleArrayU832ArrayU816.call_mut
    apply spec_bind (trunc_spec d)
    intro t ht
    rw [spec_ok]
    exact ⟨ht, rfl⟩
  apply spec_mono (array_map_stateless_spec P.Insts.CoreOpsFunctionFnMutTupleArrayU832ArrayU816 P2 a1 b_slh_dsa_128_sign.trunc hmap2)
  intro out hout i hi
  rw [hout i hi, ha1 i hi, ha i hi]
  have hidx : (idxs.val[i]'(by rw [idxs.property]; exact hi)).val = i := by
    have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl <;> rfl
  rw [hidx]

/-- `lane_order` is invariant under the lane-rotation flag `rot` for any 4-lane permutation-equivariant
computation `f` (SPEC "Signer integrity": computing a value twice with `rot = false` and `rot = true`
gives identical results in the absence of faults). -/
theorem lane_order_spec {T0 : Type _}
    (inst : core.ops.function.FnOnce T0 (Array Usize u4) (Array (Array U8 u16) u4))
    (rot : Bool) (f : T0) (g : Nat → Array U8 u16)
    (hf : ∀ o : Array Usize u4,
      inst.call_once f o ⦃ v =>
        ∀ i (hi : i < 4),
          v.val[i]'(by rw [v.property]; exact hi) = g (o.val[i]'(by rw [o.property]; exact hi)).val ⦄) :
    lane_order inst rot f ⦃ v => v.val = [g 0, g 1, g 2, g 3] ⦄ := by
  unfold lane_order
  cases rot with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply spec_mono (hf (Array.make 4#usize [0#usize, 1#usize, 2#usize, 3#usize]))
    intro v hv
    apply List.ext_getElem
    · simp [v.property]
    · intro i hi1 hi2
      have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [v.property] at hi1; omega
      rcases h4 with rfl | rfl | rfl | rfl <;> exact hv _ (by decide)
  | true =>
    simp only [↓reduceIte]
    apply spec_bind (hf (Array.make 4#usize [1#usize, 2#usize, 3#usize, 0#usize]))
    intro v hv
    step as ⟨s, back, hs, hback⟩
    have hv_eq : v.val = [g 1, g 2, g 3, g 0] := by
      apply List.ext_getElem
      · simp [v.property]
      · intro i hi1 hi2
        have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [v.property] at hi1; omega
        rcases h4 with rfl | rfl | rfl | rfl <;> exact hv _ (by decide)
    have hrot : b_slh_dsa_128_sign.core.slice.Slice.rotate_right s 1#usize ⦃ s1 =>
        s1.val = [g 0, g 1, g 2, g 3] ⦄ := by
      unfold b_slh_dsa_128_sign.core.slice.Slice.rotate_right
      have hsl : s.val.length = 4 := by rw [hs, hv_eq]; rfl
      rw [dite_eq_left (by simp [hsl]), spec_ok, Slice.from_val, hs, hv_eq]
      rfl
    apply spec_bind hrot
    intro s1 hs1
    rw [spec_ok, hback, Array.from_slice_val _ _ (by rw [hs1]; rfl), hs1]

/-- `Signer.public_key` returns `PK.seed ∥ PK.root` (32 bytes) when `self.top` has a non-empty root
level. -/
theorem signer_public_key_spec (self : Signer) (last : alloc.vec.Vec (Array U8 u16))
    (root : Array U8 u16)
    (hlast : self.top.val.getLast? = some last)
    (hroot : last.val[0]? = some root) :
    Signer.public_key self ⦃ pk =>
      b_slh_dsa_128.toBytes pk.val =
        b_slh_dsa_128.toBytes self.pk_seed.val ++ b_slh_dsa_128.toBytes root.val ⦄ := by
  unfold Signer.public_key b_slh_dsa_128_sign.b_slh_dsa_128.hash.N _root_.b_slh_dsa_128.hash.N
  dsimp only
  rw [bind_ok]
  let pk0 := Array.repeat 32#usize 0#u8
  apply spec_bind (array_index_mut_rangeTo_setSlice pk0 16#usize (by decide))
  rintro ⟨s, back⟩ ⟨_, _, hback⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  have hpk1 : (back s2).val = self.pk_seed.val ++ pk0.val.drop 16 := by
    have hs2_len : s2.length = (16#usize).val := by
      change s2.val.length = 16; rw [hs2, hs1, Array.val_to_slice]; exact self.pk_seed.property
    rw [hback s2 hs2_len, hs2, hs1, Array.val_to_slice]; rfl
  apply spec_bind (array_index_mut_rangeFrom_setSlice (back s2) 16#usize (by decide))
  rintro ⟨s3, back1⟩ ⟨_, _, hback1⟩
  have hlast_spec : b_slh_dsa_128_sign.core.slice.Slice.last (alloc.vec.Vec.deref self.top) ⦃ o => o = some last ⦄ := by
    unfold b_slh_dsa_128_sign.core.slice.Slice.last
    rw [spec_ok]
    simpa [alloc.vec.Vec.deref] using hlast
  apply spec_bind hlast_spec
  intro o ho
  subst ho
  have hlast_pos : 0 < last.val.length := by
    cases h : last.val with
    | nil => simp [h] at hroot
    | cons _ _ => simp
  step as ⟨v, hv⟩
  cases hv
  step as ⟨a, ha⟩
  have ha_eq : a = root := by
    have : last.val[0]? = some a := by
      rw [List.getElem?_eq_getElem hlast_pos]
      exact congrArg some ha.symm
    rw [hroot] at this
    exact Option.some.inj this.symm
  subst ha_eq
  step as ⟨s5, hs5⟩
  step as ⟨s6, hs6⟩
  have hs6_len : s6.length = (32#usize).val - (16#usize).val := by
    change s6.val.length = 16; rw [hs6, hs5, Array.val_to_slice]; exact a.property
  rw [hback1 s6 hs6_len, toBytes_append, hs6, hs5, Array.val_to_slice,
    show (16#usize).val = 16 from rfl, hpk1, List.take_left' (by simp)]

/-- `Signer.prefix` builds the 28-byte `PK.seed′ ∥ ADRS` prefix with bytes 7..12 zeroed. -/
theorem signer_prefix_spec (self : Signer) (typ layer : U8) (index : U64) :
    Signer.prefix self typ layer index ⦃ r =>
      b_slh_dsa_128.toBytes r.val =
        b_slh_dsa_128.toBytes self.seed.val ++
        be typ.val 1 ++ be layer.val 1 ++ be index.val 5 ++ [0, 0, 0, 0, 0] ⦄ := by
  unfold Signer.prefix b_slh_dsa_128_sign.b_slh_dsa_128.hash.N _root_.b_slh_dsa_128.hash.N
    b_slh_dsa_128_sign.b_slh_dsa_128.hash.set_adrs
  dsimp only
  rw [bind_ok]
  let pre0 := Array.repeat 28#usize 0#u8
  apply spec_bind (array_index_mut_rangeTo_setSlice pre0 16#usize (by decide))
  rintro ⟨s, back⟩ ⟨_, _, hback⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  have hpre1 : (back s2).val = self.seed.val ++ pre0.val.drop 16 := by
    have hs2_len : s2.length = (16#usize).val := by
      change s2.val.length = 16; rw [hs2, hs1, Array.val_to_slice]; exact self.seed.property
    rw [hback s2 hs2_len, hs2, hs1, Array.val_to_slice]; rfl
  step as ⟨s3, back1, hs3, hback1⟩
  have hs3_len : 28 ≤ s3.length := by change 28 ≤ s3.val.length; rw [hs3]; simp
  apply spec_bind (set_adrs_spec s3 typ layer index hs3_len)
  intro s4 hs4
  have hs4_len : s4.val.length = 28 := by
    rw [hs4, hs3]
    have h16 : (back s2).val.length = 28 := (back s2).property
    simp [h16]
  rw [spec_ok, hback1, Array.from_slice_val _ _ hs4_len, hs4, hs3, hpre1]
  have htake16 : (self.seed.val ++ pre0.val.drop 16).take 16 = self.seed.val :=
    List.take_left' (by simp)
  have hdrop28 : (self.seed.val ++ pre0.val.drop 16).drop 28 = [] :=
    List.drop_eq_nil_of_le (by simp [pre0, Array.repeat_val])
  rw [htake16, hdrop28, List.append_nil]
  simp only [b_slh_dsa_128.toBytes, List.map_append, List.map_cons, List.map_nil, List.map_drop]
  rw [show (core.num.U64.to_be_bytes index).val.map (fun b => UInt8.ofBitVec b.bv) = be index.val (3 + 5)
    from toBytes_u64 index, be_drop]
  have ht := toBytes_one typ
  have hl := toBytes_one layer
  simp only [b_slh_dsa_128.toBytes, List.map_cons, List.map_nil] at ht hl
  simp [← ht, ← hl, List.append_assoc]

/-- `Signer.pre` writes the full 28-byte `PK.seed′ ∥ ADRS.encode` prefix for any `Adrs`. -/
theorem signer_pre_spec (self : Signer) (a : Adrs) (typ layer b7 : U8) (index : U64) (b8 : U32)
    (hf : a.fields = (typ.val, layer.val, index.val, b7.val, b8.val)) :
    Signer.pre self typ layer index b7 b8 ⦃ r =>
      b_slh_dsa_128.toBytes r.val = b_slh_dsa_128.toBytes self.seed.val ++ a.encode ⦄ := by
  unfold Signer.pre b_slh_dsa_128_sign.b_slh_dsa_128.hash.set_b7
    b_slh_dsa_128_sign.b_slh_dsa_128.hash.set_b8
  apply spec_bind (signer_prefix_spec self typ layer index)
  intro p hp
  step as ⟨s, back1, hs, hback1⟩
  have hs_len : 28 ≤ s.length := by change 28 ≤ s.val.length; rw [hs]; simp
  apply spec_bind (set_b7_spec s b7 hs_len)
  intro s1 hs1
  have hs1_len : s1.val.length = 28 := by rw [hs1, hs]; simp
  have hp1 : b_slh_dsa_128.toBytes (back1 s1).val =
      b_slh_dsa_128.toBytes self.seed.val ++
      be typ.val 1 ++ be layer.val 1 ++ be index.val 5 ++ be b7.val 1 ++ [0, 0, 0, 0] := by
    rw [hback1, Array.from_slice_val _ _ hs1_len, hs1, toBytes_append, toBytes_append,
      toBytes_take', toBytes_drop', hs, hp]
    have h23 : (b_slh_dsa_128.toBytes self.seed.val ++ be typ.val 1 ++ be layer.val 1 ++ be index.val 5).length = 23 := by
      simp [be_length]
    have h24 : (b_slh_dsa_128.toBytes self.seed.val ++ be typ.val 1 ++ be layer.val 1 ++ be index.val 5 ++ [0]).length = 24 := by
      simp [be_length]
    have hsplit : b_slh_dsa_128.toBytes self.seed.val ++ be typ.val 1 ++ be layer.val 1 ++ be index.val 5 ++ [0, 0, 0, 0, 0] =
        (b_slh_dsa_128.toBytes self.seed.val ++ be typ.val 1 ++ be layer.val 1 ++ be index.val 5 ++ [0]) ++ [0, 0, 0, 0] := by
      simp [List.append_assoc]
    rw [List.take_left' h23, hsplit, List.drop_left' h24, toBytes_one]
  step as ⟨s2, back2, hs2, hback2⟩
  have hs2_len : 28 ≤ s2.length := by change 28 ≤ s2.val.length; rw [hs2]; simp
  apply spec_bind (set_b8_spec s2 b8 hs2_len)
  intro s3 hs3
  have hs3_len : s3.val.length = 28 := by rw [hs3, hs2]; simp
  rw [spec_ok, hback2, Array.from_slice_val _ _ hs3_len, hs3, toBytes_append, toBytes_append,
    toBytes_take', toBytes_drop', hs2, hp1, toBytes_u32]
  have h24 : (b_slh_dsa_128.toBytes self.seed.val ++ be typ.val 1 ++ be layer.val 1 ++
      be index.val 5 ++ be b7.val 1).length = 24 := by
    simp [be_length]
  have h28 : (b_slh_dsa_128.toBytes self.seed.val ++ be typ.val 1 ++ be layer.val 1 ++
      be index.val 5 ++ be b7.val 1 ++ [0, 0, 0, 0]).length = 28 := by
    simp [be_length]
  rw [List.take_left' h24, List.drop_eq_nil_of_le (by omega), List.append_nil]
  simp [Adrs.encode, hf, List.append_assoc]

/-- `Signer.input` constructs `BSlhDsa128.tweakInput PK.seed′ adrs payload` in an `L`-byte array. -/
theorem signer_input_spec (L : Usize) (self : Signer) (a : Adrs) (typ layer b7 : U8)
    (index : U64) (b8 : U32) (payload : Slice U8)
    (hf : a.fields = (typ.val, layer.val, index.val, b7.val, b8.val))
    (hL : L.val = 28 + payload.length) :
    Signer.input L self typ layer index b7 b8 payload ⦃ r =>
      b_slh_dsa_128.toBytes r.val =
        BSlhDsa128.tweakInput (b_slh_dsa_128.toBytes self.seed.val) a (b_slh_dsa_128.toBytes payload.val) ⦄ := by
  unfold Signer.input b_slh_dsa_128_sign.b_slh_dsa_128.hash.PREFIX
    _root_.b_slh_dsa_128.hash.PREFIX _root_.b_slh_dsa_128.hash.N
  step as ⟨i_pre, hi_pre⟩
  have hi28 : i_pre.val = 28 := by scalar_tac
  let b0 := Array.repeat L 0#u8
  apply spec_bind (array_index_mut_rangeTo_setSlice b0 i_pre (by omega))
  rintro ⟨s, back⟩ ⟨_, _, hback⟩
  apply spec_bind (signer_pre_spec self a typ layer b7 index b8 hf)
  intro pre hpre
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  have hb1 : (back s2).val = pre.val ++ b0.val.drop 28 := by
    have hs2_len : s2.length = i_pre.val := by
      change s2.val.length = i_pre.val; rw [hs2, hs1, Array.val_to_slice, pre.property]; exact hi28.symm
    rw [hback s2 hs2_len, hs2, hs1, Array.val_to_slice, hi28]
  apply spec_bind (array_index_mut_rangeFrom_setSlice (back s2) i_pre (by omega))
  rintro ⟨s3, back1⟩ ⟨_, hs3_len, hback1⟩
  step as ⟨s4, hs4⟩
  have hs4_len : s4.length = L.val - i_pre.val := by rw [hs4]; omega
  rw [hback1 s4 hs4_len, hs4, hi28, hb1, List.take_left' (by simp), toBytes_append, hpre]
  simp [BSlhDsa128.tweakInput, List.append_assoc]

/-! ## Section 4: SPEC randomiser, WOTS+C search, FORS secret, WOTS+C chain, authentication path -/

/-- `Signer.randomizer` computes `BSlhDsa128.Security.specRandomiser` for every `HashModel` and
every context of at most 255 bytes. -/
theorem signer_randomizer_spec [HashModel] (self : Signer) (rand : Array U8 16#usize)
    (outer : U32) (ctx msg : Slice U8) (hctx : ctx.length ≤ 255) :
    Signer.randomizer self rand outer ctx msg ⦃ r =>
      b_slh_dsa_128.toBytes r.val =
        BSlhDsa128.Security.specRandomiser
          (b_slh_dsa_128.toBytes self.sk_prf.val.val)
          (b_slh_dsa_128.toBytes rand.val)
          outer.val
          (b_slh_dsa_128.toBytes ctx.val)
          (b_slh_dsa_128.toBytes msg.val) ⦄ := by
  unfold Signer.randomizer
    b_slh_dsa_128_sign.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
    b_slh_dsa_128_sign.zeroize.Zeroizing.new
    b_slh_dsa_128_sign.lanes.hmac
    b_slh_dsa_128_sign.b_slh_dsa_128.hash.N _root_.b_slh_dsa_128.hash.N
  step as ⟨s, hs⟩
  step as ⟨a1, ha1⟩
  step as ⟨s1, hs1⟩
  step as ⟨i1, hi1⟩
  step as ⟨s2, hs2⟩
  step as ⟨s3, hs3⟩
  step as ⟨s4, hs4⟩
  step as ⟨r_res, hr_res⟩
  have hr_ok : ∃ v, r_res = core.result.Result.Ok v := by cases r_res <;> simp_all
  step as ⟨out, hout⟩
  have hi1_val : i1.val = ctx.length := by
    rw [hi1, UScalar.cast_val_eq, UScalarTy.U8_numBits_eq, Slice.len_val,
      Nat.mod_eq_of_lt (by omega)]
  have hflat : b_slh_dsa_128.toBytes (s3.val.flatMap Slice.val) =
      BSlhDsa128.Security.randomiserMsg (b_slh_dsa_128.toBytes rand.val) outer.val
        (b_slh_dsa_128.toBytes ctx.val) (b_slh_dsa_128.toBytes msg.val) := by
    rw [hs3, Array.val_to_slice, Array.make_val]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, toBytes_append,
      hs, hs1, hs2, Array.val_to_slice, Array.make_val, ha1, toBytes_mk_toBEBytes 4 outer.bv]
    have h01 : b_slh_dsa_128.toBytes [0#u8, i1] = [0, UInt8.ofNat ctx.length] := by
      simp only [b_slh_dsa_128.toBytes, List.map_cons, List.map_nil, toBytes_zero']
      congr 2
      apply UInt8.toNat_inj.mp
      change i1.val = ctx.length % 256
      rw [hi1_val, Nat.mod_eq_of_lt (by omega)]
    rw [h01]
    simp [BSlhDsa128.Security.randomiserMsg, List.append_assoc]
  have h1 : out.val = s4.val := by simpa [hout] using hr_res
  rw [h1, hs4, List.slice, List.drop_zero, Nat.sub_zero, Array.val_to_slice, Array.from_val,
    toBytes_take', b_slh_dsa_128.toBytes_ofBytes, hflat]
  rfl

/-- `Signer.wots_search` prepares the exact `lanes.Search` state whose counter evaluation at `ctr`
equals `SHA-256(wotsDigestInput PK.seed′ j g P_j (be ctr 4))`. -/
theorem signer_wots_search_spec (self : Signer) (j : Usize) (g : U64) (pj : Slice U8)
    (hj : j.val < 256) (hpj : pj.length + 32 < 2 ^ 61) :
    Signer.wots_search self j g pj ⦃ sr =>
      ∀ ctr : U32,
        evalSearch sr ctr =
          BSlhDsa128.Sha256.hash
            (BSlhDsa128.wotsDigestInput (b_slh_dsa_128.toBytes self.seed.val) j.val g.val
              (b_slh_dsa_128.toBytes pj.val) (BSlhDsa128.be ctr.val 4)) ⦄ := by
  unfold Signer.wots_search b_slh_dsa_128_sign.b_slh_dsa_128.hash.WOTS_DIGEST
    _root_.b_slh_dsa_128.hash.WOTS_DIGEST
  apply spec_bind lanes_state_new_spec
  intro st hst
  step as ⟨i, hi⟩
  have hi_val : i.val = j.val := by
    rw [hi, UScalar.cast_val_eq, UScalarTy.U8_numBits_eq, Nat.mod_eq_of_lt (by omega)]
  apply spec_bind (signer_prefix_spec self 5#u8 i g)
  intro a ha
  step as ⟨s, hs⟩
  have hs_len : s.length = 28 := by change s.val.length = 28; rw [hs, Array.val_to_slice]; exact a.property
  apply spec_bind (lanes_state_update_spec st [] s hst (by simp [hs_len]; scalar_tac))
  intro st1 hst1
  simp only [List.nil_append] at hst1
  apply spec_bind (lanes_state_update_spec st1 (b_slh_dsa_128.toBytes s.val) pj hst1 (by
    simp [hs_len]; scalar_tac))
  intro st2 hst2
  apply spec_mono (lanes_state_search_spec st2 _ hst2 (by
    simp only [List.length_append, b_slh_dsa_128.toBytes, List.length_map, hs_len]
    change 28 + pj.length + 4 < 2 ^ 61
    omega))
  intro sr ⟨_, _, hsr⟩ ctr
  rw [hsr ctr, hs, Array.val_to_slice, ha, hi_val]
  congr 1
  unfold BSlhDsa128.wotsDigestInput BSlhDsa128.tweakInput BSlhDsa128.Adrs.encode BSlhDsa128.Adrs.fields
  have hz : BSlhDsa128.be 0 1 ++ BSlhDsa128.be 0 4 = [0, 0, 0, 0, 0] := by decide
  simp [hz, List.append_assoc]

/-- `Signer.fors_sk` computes the exact FORS leaf secret `BSlhDsa128.forsSecret` under SHA-256. -/
theorem signer_fors_sk_spec (self : Signer) (g0 pos : U64) (hpos : pos.val < 2 ^ 32) :
    Signer.fors_sk self g0 pos ⦃ r =>
      b_slh_dsa_128.toBytes r.val =
        @BSlhDsa128.forsSecret ⟨BSlhDsa128.Sha256.hash⟩
          (b_slh_dsa_128.toBytes self.seed.val)
          (b_slh_dsa_128.toBytes self.sk_seed.val.val)
          g0.val pos.val ⦄ := by
  unfold Signer.fors_sk
    b_slh_dsa_128_sign.zeroize.Zeroizing.new
    b_slh_dsa_128_sign.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
    b_slh_dsa_128_sign.zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
    b_slh_dsa_128_sign.b_slh_dsa_128.hash.FORS_PRF _root_.b_slh_dsa_128.hash.FORS_PRF
    b_slh_dsa_128_sign.b_slh_dsa_128.hash.PREFIX _root_.b_slh_dsa_128.hash.PREFIX
    b_slh_dsa_128_sign.b_slh_dsa_128.hash.N _root_.b_slh_dsa_128.hash.N
  step as ⟨i, hi⟩
  have hi_val : i.val = pos.val := by
    rw [hi, UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt hpos]
  have hf : (Adrs.forsPrf g0.val pos.val).fields = ((8#u8).val, (0#u8).val, g0.val, (0#u8).val, i.val) := by
    simp [Adrs.fields, hi_val]
  apply spec_bind (signer_pre_spec self (.forsPrf g0.val pos.val) 8#u8 0#u8 0#u8 g0 i hf)
  intro a2 ha2
  apply spec_bind (lanes_block44_spec (Array.repeat 64#usize 0#u8) a2 self.sk_seed.val)
  intro a4 ha4
  apply spec_bind (lanes_step_spec (Array.repeat 8#usize 0#u32) a4
    (b_slh_dsa_128.toBytes a2.val) (b_slh_dsa_128.toBytes self.sk_seed.val.val)
    (by simp) (by simp) ha4)
  rintro ⟨_, a8⟩ ha8
  step as ⟨i2, hi2⟩
  step as ⟨i4, hi4⟩
  step as ⟨s, hs⟩
  step as ⟨r_res, hr_res⟩
  have hr_ok : ∃ v, r_res = core.result.Result.Ok v := by cases r_res <;> simp_all
  step as ⟨out, hout⟩
  have hres : b_slh_dsa_128.toBytes out.val = ((b_slh_dsa_128.toBytes a8.val).drop 28).take 16 := by
    rw [← toBytes_drop', ← toBytes_take']
    congr 1
    have h1 : out.val = s.val := by simpa [hout] using hr_res
    rw [h1]
    have hi2_val : i2.val = 28 := by scalar_tac
    have hi4_val : i4.val = 44 := by scalar_tac
    simpa [List.slice, hi2_val, hi4_val] using hs
  rw [hres, ha8, ha2]
  have h28 : (b_slh_dsa_128.toBytes self.seed.val ++ (Adrs.forsPrf g0.val pos.val).encode).length = 28 := by
    simp [Adrs.encode_length]
  have h16 : ((BSlhDsa128.Sha256.hash
      (b_slh_dsa_128.toBytes self.seed.val ++ (Adrs.forsPrf g0.val pos.val).encode ++
        b_slh_dsa_128.toBytes self.sk_seed.val.val)).toList.take 16).length = 16 := by
    simp
  have hre : b_slh_dsa_128.toBytes self.seed.val ++ (Adrs.forsPrf g0.val pos.val).encode ++
      (BSlhDsa128.Sha256.hash (b_slh_dsa_128.toBytes self.seed.val ++ (Adrs.forsPrf g0.val pos.val).encode ++
        b_slh_dsa_128.toBytes self.sk_seed.val.val)).toList.take 16 ++
      [128] ++ List.replicate 17 0 ++ [1, 96] =
      (b_slh_dsa_128.toBytes self.seed.val ++ (Adrs.forsPrf g0.val pos.val).encode) ++
      ((BSlhDsa128.Sha256.hash (b_slh_dsa_128.toBytes self.seed.val ++ (Adrs.forsPrf g0.val pos.val).encode ++
        b_slh_dsa_128.toBytes self.sk_seed.val.val)).toList.take 16 ++
        ([128] ++ List.replicate 17 0 ++ [1, 96])) := by simp [List.append_assoc]
  rw [hre, List.drop_left' h28, List.take_left' h16]
  simp [BSlhDsa128.forsSecret, BSlhDsa128.th, BSlhDsa128.hash, BSlhDsa128.tweakInput,
    List.append_assoc]

private theorem chain_succ_right' [HashModel] (seed : Bytes) (j g i : Nat) (x : Bytes) (s : Nat) :
    (BSlhDsa128.chain seed j g i x 0 (s + 1)).val =
      (BSlhDsa128.th seed (.wotsHash j g i s) (BSlhDsa128.chain seed j g i x 0 s).val).val := by
  have hadd := BSlhDsa128.chain_add seed j g i x 0 s 1
  have hv := congrArg Traced.val hadd
  simpa [BSlhDsa128.chain, Nat.zero_add] using hv

private theorem signer_chain_loop_spec
    (seed sk0 : Bytes) (hseed : seed.length = 16) (hsk0 : sk0.length = 16)
    (j : U8) (g : U64) (i : U8) (steps : U64) (hsteps : steps.val < 2 ^ 32)
    (b0 : Array U8 64#usize) (h0 : Array U32 8#usize)
    (hb0 : b_slh_dsa_128.toBytes b0.val =
      (seed ++ be 0 1 ++ be j.val 1 ++ be g.val 5 ++ be i.val 1) ++ be 0 4 ++
      (@BSlhDsa128.chain ⟨BSlhDsa128.Sha256.hash⟩ seed j.val g.val i.val sk0 0 0).val ++
      [128] ++ List.replicate 17 0 ++ [1, 96]) :
    Signer.chain_loop { start := 0#u64, «end» := steps } ⟨b0⟩ ⟨h0⟩ ⦃ b4 =>
      ∃ tail4 : Bytes, tail4.length = 4 ∧
        b_slh_dsa_128.toBytes b4.val.val =
          (seed ++ be 0 1 ++ be j.val 1 ++ be g.val 5 ++ be i.val 1) ++ tail4 ++
          (@BSlhDsa128.chain ⟨BSlhDsa128.Sha256.hash⟩ seed j.val g.val i.val sk0 0 steps.val).val ++
          [128] ++ List.replicate 17 0 ++ [1, 96] ⦄ := by
  let _ : HashModel := ⟨BSlhDsa128.Sha256.hash⟩
  unfold Signer.chain_loop
  apply loop.spec_decr_nat
    (measure := fun (it, _, _) => steps.val - it.start.val)
    (inv := fun (it, bz, _) =>
      it.start.val ≤ steps.val ∧ it.«end» = steps ∧
      ∃ tail4 : Bytes, tail4.length = 4 ∧
        b_slh_dsa_128.toBytes bz.val.val =
          (seed ++ be 0 1 ++ be j.val 1 ++ be g.val 5 ++ be i.val 1) ++ tail4 ++
          (BSlhDsa128.chain seed j.val g.val i.val sk0 0 it.start.val).val ++
          [128] ++ List.replicate 17 0 ++ [1, 96])
  · rintro ⟨it, bz, hz⟩ ⟨hstart, hend, tail4, htail4, hbz⟩
    dsimp only
    unfold Signer.chain_loop.body
      b_slh_dsa_128_sign.zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      b_slh_dsa_128_sign.b_slh_dsa_128.hash.set_b8
    by_cases hlt : it.start.val < it.«end».val
    · apply spec_bind (core.iter.range.IteratorRange.next_U64_some_spec it hlt)
      rintro ⟨opt, it1⟩ ⟨rfl, hit1_start, hit1_end⟩
      dsimp only; simp only [bind_ok]
      apply spec_bind (array_index_mut_rangeFull_spec bz.val)
      rintro ⟨s_all, back_all⟩ ⟨hs_all, hs_all_len0, hback_all⟩
      simp only [bind_ok, lift]
      have hpos32_val : (UScalar.cast .U32 it.start).val = it.start.val := by
        rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt (by omega)]
      have hs_all_len : 28 ≤ s_all.length := by rw [hs_all_len0]; scalar_tac
      apply spec_bind (set_b8_spec s_all (UScalar.cast .U32 it.start) hs_all_len)
      intro s1' hs1'
      have hs1'_len : s1'.length = (64#usize).val := by
        change s1'.val.length = 64; rw [hs1', hs_all]; simp
      have hcur_len : (BSlhDsa128.chain seed j.val g.val i.val sk0 0 it.start.val).val.length = 16 := by
        cases it.start.val with
        | zero => simpa [BSlhDsa128.chain] using hsk0
        | succ m => rw [chain_succ_right']; simp [BSlhDsa128.th, BSlhDsa128.hash]
      have h24 : (seed ++ be 0 1 ++ be j.val 1 ++ be g.val 5 ++ be i.val 1).length = 24 := by
        simp [hseed, be_length]
      have h28 : (seed ++ be 0 1 ++ be j.val 1 ++ be g.val 5 ++ be i.val 1 ++ tail4).length = 28 := by
        rw [List.length_append, h24, htail4]
      have ha2_bytes : b_slh_dsa_128.toBytes (back_all s1').val =
          (seed ++ (Adrs.wotsHash j.val g.val i.val it.start.val).encode) ++
          (BSlhDsa128.chain seed j.val g.val i.val sk0 0 it.start.val).val ++
          [128] ++ List.replicate 17 0 ++ [1, 96] := by
        rw [hback_all s1' hs1'_len, hs1', toBytes_append, toBytes_append,
          toBytes_take', toBytes_drop', hs_all, hbz, toBytes_u32, hpos32_val]
        have htake24 : ((seed ++ be 0 1 ++ be j.val 1 ++ be g.val 5 ++ be i.val 1) ++ tail4 ++
            (BSlhDsa128.chain seed j.val g.val i.val sk0 0 it.start.val).val ++
            [128] ++ List.replicate 17 0 ++ [1, 96]).take 24 =
            seed ++ be 0 1 ++ be j.val 1 ++ be g.val 5 ++ be i.val 1 := by
          have hre24 : (seed ++ be 0 1 ++ be j.val 1 ++ be g.val 5 ++ be i.val 1) ++ tail4 ++
              (BSlhDsa128.chain seed j.val g.val i.val sk0 0 it.start.val).val ++
              [128] ++ List.replicate 17 0 ++ [1, 96] =
              (seed ++ be 0 1 ++ be j.val 1 ++ be g.val 5 ++ be i.val 1) ++
              (tail4 ++ (BSlhDsa128.chain seed j.val g.val i.val sk0 0 it.start.val).val ++
                [128] ++ List.replicate 17 0 ++ [1, 96]) := by simp [List.append_assoc]
          rw [hre24, List.take_left' h24]
        have hdrop28 : ((seed ++ be 0 1 ++ be j.val 1 ++ be g.val 5 ++ be i.val 1) ++ tail4 ++
            (BSlhDsa128.chain seed j.val g.val i.val sk0 0 it.start.val).val ++
            [128] ++ List.replicate 17 0 ++ [1, 96]).drop 28 =
            (BSlhDsa128.chain seed j.val g.val i.val sk0 0 it.start.val).val ++
            [128] ++ List.replicate 17 0 ++ [1, 96] := by
          have hre : (seed ++ be 0 1 ++ be j.val 1 ++ be g.val 5 ++ be i.val 1) ++ tail4 ++
              (BSlhDsa128.chain seed j.val g.val i.val sk0 0 it.start.val).val ++
              [128] ++ List.replicate 17 0 ++ [1, 96] =
              ((seed ++ be 0 1 ++ be j.val 1 ++ be g.val 5 ++ be i.val 1) ++ tail4) ++
              ((BSlhDsa128.chain seed j.val g.val i.val sk0 0 it.start.val).val ++
                [128] ++ List.replicate 17 0 ++ [1, 96]) := by simp [List.append_assoc]
          rw [hre, List.drop_left' h28]
        rw [htake24, hdrop28]
        simp [Adrs.encode, Adrs.fields, List.append_assoc]
      apply spec_bind (lanes_step_spec hz.val (back_all s1')
        (seed ++ (Adrs.wotsHash j.val g.val i.val it.start.val).encode)
        (BSlhDsa128.chain seed j.val g.val i.val sk0 0 it.start.val).val
        (by simp [hseed, Adrs.encode_length]) hcur_len ha2_bytes)
      rintro ⟨a4, a5⟩ ha5'
      change b_slh_dsa_128.toBytes a5.val = _ at ha5'
      change ok (ControlFlow.cont (it1, zeroize.Zeroizing.mk a5, zeroize.Zeroizing.mk a4)) ⦃ _ => _ ⦄
      rw [spec_ok]; dsimp only
      refine ⟨⟨by rw [hit1_start]; rw [hend] at hlt; omega, by rw [hit1_end, hend],
        ⟨be it.start.val 4, be_length _ _, ?_⟩⟩, by rw [hit1_start]; rw [hend] at hlt; omega⟩
      rw [hit1_start, chain_succ_right', ha5']
      simp [Adrs.encode, Adrs.fields, BSlhDsa128.th, BSlhDsa128.hash, BSlhDsa128.tweakInput,
        List.append_assoc]
      rfl
    · apply spec_bind (core.iter.range.IteratorRange.next_U64_none_spec it (by omega))
      rintro ⟨opt, it1⟩ ⟨rfl, _⟩
      change ok (ControlFlow.done bz) ⦃ _ => _ ⦄
      rw [spec_ok]
      have heq : it.start.val = steps.val := by rw [hend] at hlt; omega
      exact ⟨tail4, htail4, heq ▸ hbz⟩
  · exact ⟨Nat.zero_le _, rfl, be 0 4, be_length _ _, hb0⟩

/-- `Signer.chain` computes the WOTS+C secret start (`wotsSecret`) and applies `steps` chain steps
(`BSlhDsa128.chain`) under SHA-256, for every `steps < 2^32`. -/
theorem signer_chain_spec (self : Signer) (j : U8) (g : U64) (i : U8) (steps : U64)
    (hsteps : steps.val < 2 ^ 32) :
    Signer.chain self j g i steps ⦃ r =>
      b_slh_dsa_128.toBytes r.val =
        (@BSlhDsa128.chain ⟨BSlhDsa128.Sha256.hash⟩
          (b_slh_dsa_128.toBytes self.seed.val) j.val g.val i.val
          (@BSlhDsa128.wotsSecret ⟨BSlhDsa128.Sha256.hash⟩
            (b_slh_dsa_128.toBytes self.seed.val)
            (b_slh_dsa_128.toBytes self.sk_seed.val.val) j.val g.val i.val)
          0 steps.val).val ⦄ := by
  let _ : HashModel := ⟨BSlhDsa128.Sha256.hash⟩
  generalize hseed_def : b_slh_dsa_128.toBytes self.seed.val = seed
  have hseed : seed.length = 16 := by rw [← hseed_def]; simp
  generalize hskSeed_def : b_slh_dsa_128.toBytes self.sk_seed.val.val = skSeed
  have hskSeed : skSeed.length = 16 := by rw [← hskSeed_def]; simp
  generalize hsk0_def : @BSlhDsa128.wotsSecret ⟨BSlhDsa128.Sha256.hash⟩ seed skSeed j.val g.val i.val = sk0
  have hsk0 : sk0.length = 16 := by
    rw [← hsk0_def]; simp [BSlhDsa128.wotsSecret, BSlhDsa128.th, BSlhDsa128.hash]
  unfold Signer.chain
    b_slh_dsa_128_sign.zeroize.Zeroizing.new
    b_slh_dsa_128_sign.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
    b_slh_dsa_128_sign.zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
    b_slh_dsa_128_sign.b_slh_dsa_128.hash.WOTS_PRF _root_.b_slh_dsa_128.hash.WOTS_PRF
    b_slh_dsa_128_sign.b_slh_dsa_128.hash.WOTS_HASH _root_.b_slh_dsa_128.hash.WOTS_HASH
    b_slh_dsa_128_sign.b_slh_dsa_128.hash.PREFIX _root_.b_slh_dsa_128.hash.PREFIX
    b_slh_dsa_128_sign.b_slh_dsa_128.hash.N _root_.b_slh_dsa_128.hash.N
  simp only [bind_ok]
  have hf_prf : (Adrs.wotsPrf j.val g.val i.val).fields = ((7#u8).val, j.val, g.val, i.val, (0#u32).val) := by
    simp [Adrs.fields]
  apply spec_bind (signer_pre_spec self (.wotsPrf j.val g.val i.val) 7#u8 j i g 0#u32 hf_prf)
  intro a3 ha3
  apply spec_bind (lanes_block44_spec (Array.repeat 64#usize 0#u8) a3 self.sk_seed.val)
  intro a5 ha5
  apply spec_bind (lanes_step_spec (Array.repeat 8#usize 0#u32) a5
    (b_slh_dsa_128.toBytes a3.val) skSeed (by simp) hskSeed (by rw [← hskSeed_def]; exact ha5))
  rintro ⟨a8, a9⟩ ha9
  have hsk0_eq : (BSlhDsa128.Sha256.hash (b_slh_dsa_128.toBytes a3.val ++ skSeed)).toList.take 16 = sk0 := by
    rw [ha3, hseed_def, ← hsk0_def]
    simp [BSlhDsa128.wotsSecret, BSlhDsa128.th, BSlhDsa128.hash, BSlhDsa128.tweakInput,
      List.append_assoc]
  rw [hsk0_eq] at ha9
  step as ⟨i2, hi2⟩
  have hi2_val : i2.val = 28 := by scalar_tac
  apply spec_bind (array_index_mut_rangeTo_setSlice a9 i2 (by scalar_tac))
  rintro ⟨s, back⟩ ⟨_, _, hback⟩
  have hf_hash0 : (Adrs.wotsHash j.val g.val i.val 0).fields = ((0#u8).val, j.val, g.val, i.val, (0#u32).val) := by
    simp [Adrs.fields]
  apply spec_bind (signer_pre_spec self (.wotsHash j.val g.val i.val 0) 0#u8 j i g 0#u32 hf_hash0)
  intro a11 ha11
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  have ha12_bytes : b_slh_dsa_128.toBytes (back s2).val =
      (seed ++ be 0 1 ++ be j.val 1 ++ be g.val 5 ++ be i.val 1) ++ be 0 4 ++
      (BSlhDsa128.chain seed j.val g.val i.val sk0 0 0).val ++
      [128] ++ List.replicate 17 0 ++ [1, 96] := by
    have hs2_len : s2.length = i2.val := by
      change s2.val.length = i2.val; rw [hs2, hs1, Array.val_to_slice, a11.property]; exact hi2_val.symm
    rw [hback s2 hs2_len, hs2, hs1, Array.val_to_slice, hi2_val,
      toBytes_append, toBytes_drop', ha11, hseed_def, ha9]
    have h28 : (b_slh_dsa_128.toBytes a3.val).length = 28 := by simp
    have hre : b_slh_dsa_128.toBytes a3.val ++ sk0 ++ [128] ++ List.replicate 17 0 ++ [1, 96] =
        b_slh_dsa_128.toBytes a3.val ++ (sk0 ++ [128] ++ List.replicate 17 0 ++ [1, 96]) := by
      simp [List.append_assoc]
    rw [hre, List.drop_left' h28]
    simp [Adrs.encode, Adrs.fields, BSlhDsa128.chain, List.append_assoc]
  apply spec_bind (signer_chain_loop_spec seed sk0 hseed hsk0 j g i steps hsteps (back s2) a8 ha12_bytes)
  rintro b4 ⟨tail4, htail4, hb4⟩
  step as ⟨i5, hi5⟩
  step as ⟨s3, hs3⟩
  step as ⟨r_res, hr_res⟩
  have hr_ok : ∃ v, r_res = core.result.Result.Ok v := by cases r_res <;> simp_all
  rcases hr_ok with ⟨out, rfl⟩
  unfold core.result.Result.unwrap
  rw [spec_ok]
  have hres : b_slh_dsa_128.toBytes out.val = ((b_slh_dsa_128.toBytes b4.val.val).drop 28).take 16 := by
    rw [← toBytes_drop', ← toBytes_take']
    apply congrArg b_slh_dsa_128.toBytes
    have h1 : out.val = s3.val := by simpa using hr_res
    rw [h1]
    have hi5_val : i5.val = 44 := by scalar_tac
    simpa [List.slice, hi2_val, hi5_val] using hs3
  rw [hres, hb4]
  have h28 : (seed ++ be 0 1 ++ be j.val 1 ++ be g.val 5 ++ be i.val 1 ++ tail4).length = 28 := by
    simp [hseed, be_length, htail4]
  have h16 : (BSlhDsa128.chain seed j.val g.val i.val sk0 0 steps.val).val.length = 16 := by
    cases steps.val with
    | zero => simpa [BSlhDsa128.chain] using hsk0
    | succ m => rw [chain_succ_right']; simp [BSlhDsa128.th, BSlhDsa128.hash]
  have hre : (seed ++ be 0 1 ++ be j.val 1 ++ be g.val 5 ++ be i.val 1) ++ tail4 ++
      (BSlhDsa128.chain seed j.val g.val i.val sk0 0 steps.val).val ++
      [128] ++ List.replicate 17 0 ++ [1, 96] =
      (seed ++ be 0 1 ++ be j.val 1 ++ be g.val 5 ++ be i.val 1 ++ tail4) ++
      ((BSlhDsa128.chain seed j.val g.val i.val sk0 0 steps.val).val ++
        ([128] ++ List.replicate 17 0 ++ [1, 96])) := by simp [List.append_assoc]
  rw [hre, List.drop_left' h28, List.take_left' h16]

/-! ### `auth` refinement against `BSlhDsa128.authPath` -/

private theorem sched_take_sum_shape (h q t : Nat) (hq : 2 * q ≤ h) (ht : t ≤ h - q) :
    ((BSlhDsa128.sched h q).take t).sum = if t ≤ q then 2 * t else q + t := by
  have := BSlhDsa128.sched_take_sum h q t hq
  rw [Nat.min_eq_left ht] at this
  unfold BSlhDsa128.shift at this
  by_cases hle : t ≤ q
  · simp [hle] at this ⊢; omega
  · simp [hle] at this ⊢; omega

private theorem sched_getElem_shape (h q t : Nat) (hq : 2 * q ≤ h) (ht : t < h - q) :
    2 ^ ((BSlhDsa128.sched h q)[t]'(by rw [BSlhDsa128.sched_length h q hq]; exact ht)) =
      if t + 1 ≤ q then 4 else 2 := by
  unfold BSlhDsa128.sched
  by_cases hle : t + 1 ≤ q
  · have hlt : t < q := by omega
    rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate, ite_eq_left hle]; rfl
  · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate, ite_eq_right hle]; rfl

private theorem length_filter_ne_range (n k : Nat) (hk : k < n) :
    ((List.range n).filter (· ≠ k)).length = n - 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.filter_append]
    by_cases hkm : k = m
    · subst hkm
      have hall : ∀ x ∈ List.range k, decide (x ≠ k) = true := by
        intro x hx; simp [Nat.ne_of_lt (List.mem_range.mp hx)]
      rw [List.filter_eq_self.mpr hall]
      simp
    · have hk' : k < m := by omega
      have hne : m ≠ k := Ne.symm hkm
      rw [List.filter_cons_of_pos (by simp [hne]), List.filter_nil, List.length_append,
        List.length_singleton, ih hk']
      omega

private theorem authPath_split [HashModel] (seed : Bytes) (adrs : Nat → Nat → Adrs)
    (leaf : Nat → Traced Bytes) (pos : Nat) :
    ∀ (bs1 bs2 pre : List Nat),
      BSlhDsa128.authPath seed adrs leaf (bs1 ++ bs2) pre pos =
        BSlhDsa128.authPath seed adrs leaf bs1 pre pos ++
        BSlhDsa128.authPath seed adrs leaf bs2 (pre ++ bs1) pos
  | [], bs2, pre => by simp [BSlhDsa128.authPath]
  | b :: bs1, bs2, pre => by
    simp only [List.cons_append, BSlhDsa128.authPath, List.append_assoc]
    rw [authPath_split seed adrs leaf pos bs1 bs2 (pre ++ [b])]
    simp [List.append_assoc]

set_option maxHeartbeats 400000 in
/-- `auth` walks levels `1 ..= sh.levels()` and appends the exact sibling nodes in increasing
position order, matching `BSlhDsa128.authPath` for every valid tree shape `(h, q)` (`2 * q ≤ h`,
`h < 64`, `pos < 2^h`). -/
theorem auth_spec [HashModel] {T0 : Type _}
    (inst : core.ops.function.Fn T0 (Usize × U64) (Array U8 16#usize))
    (sh : Shape) (pos : U64) (get : T0) (out : alloc.vec.Vec U8)
    (seed : Bytes) (adrs : Nat → Nat → Adrs) (leaf : Nat → Traced Bytes)
    (hq : 2 * sh.q.val ≤ sh.h.val) (hh : sh.h.val < 64)
    (hpos : pos.val < 2 ^ sh.h.val)
    (hroom : out.length + BSlhDsa128.pathLen (BSlhDsa128.sched sh.h.val sh.q.val) ≤ Usize.max)
    (hget : ∀ (t : Usize) (m : U64),
      t.val < sh.h.val - sh.q.val →
      m.val < 2 ^ (sh.h.val - ((BSlhDsa128.sched sh.h.val sh.q.val).take t.val).sum) →
      inst.call get (t, m) ⦃ node =>
        b_slh_dsa_128.toBytes node.val =
          (BSlhDsa128.treeNode seed adrs leaf
            ((BSlhDsa128.sched sh.h.val sh.q.val).take t.val).reverse m.val).val ⦄) :
    auth inst sh pos get out ⦃ out' =>
      b_slh_dsa_128.toBytes out'.val =
        b_slh_dsa_128.toBytes out.val ++
        BSlhDsa128.authPath seed adrs leaf (BSlhDsa128.sched sh.h.val sh.q.val) [] pos.val ⦄ := by
  let bs := BSlhDsa128.sched sh.h.val sh.q.val
  have hbs_len : bs.length = sh.h.val - sh.q.val := BSlhDsa128.sched_length _ _ hq
  have hsum_bs : bs.sum = sh.h.val := BSlhDsa128.sched_sum _ _ hq
  have hnode16 : ∀ t m, t < sh.h.val - sh.q.val → m < 2 ^ (sh.h.val - (bs.take t).sum) →
      (BSlhDsa128.treeNode seed adrs leaf (bs.take t).reverse m).val.length = 16 := by
    intro t m ht hm
    have hm_u : m ≤ U64.max := by
      have hpow : 2 ^ (sh.h.val - (bs.take t).sum) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
      scalar_tac
    have ht_u : t ≤ Usize.max := by scalar_tac
    have hc := hget (UScalar.ofNatCore t (by scalar_tac)) (UScalar.ofNatCore m (by scalar_tac))
      (by simpa using ht) (by simpa using hm)
    obtain ⟨nd, _, hnd⟩ := spec_exists hc
    change b_slh_dsa_128.toBytes nd.val =
      (BSlhDsa128.treeNode seed adrs leaf (bs.take t).reverse m).val at hnd
    rw [← hnd]; simp
  have hpathLen_eq : ∀ (k : Nat), k ≤ bs.length →
      (BSlhDsa128.authPath seed adrs leaf (bs.take k) [] pos.val).length ≤
        BSlhDsa128.pathLen bs := by
    intro k hk
    have hsplit : BSlhDsa128.authPath seed adrs leaf bs [] pos.val =
        BSlhDsa128.authPath seed adrs leaf (bs.take k) [] pos.val ++
        BSlhDsa128.authPath seed adrs leaf (bs.drop k) (bs.take k) pos.val := by
      conv_lhs => rw [← List.take_append_drop k bs]
      simpa using authPath_split seed adrs leaf pos.val (bs.take k) (bs.drop k) []
    have hlen_ap : ∀ (xs pre : List Nat),
        pre.length + xs.length ≤ bs.length →
        pre = bs.take pre.length →
        xs = (bs.drop pre.length).take xs.length →
        (BSlhDsa128.authPath seed adrs leaf xs pre pos.val).length = BSlhDsa128.pathLen xs := by
      intro xs
      induction xs with
      | nil => intro _ _ _ _; rfl
      | cons b xs ih =>
        intro pre hle hpre hxs
        simp only [BSlhDsa128.authPath, BSlhDsa128.pathLen, List.length_append]
        have hsib_len : (BSlhDsa128.siblings seed adrs leaf pre.reverse b
            ((pos.val / 2 ^ pre.sum) / 2 ^ b) ((pos.val / 2 ^ pre.sum) % 2 ^ b)).length =
            16 * (2 ^ b - 1) := by
          unfold BSlhDsa128.siblings
          rw [List.length_flatten]
          have hfilt_len : ((List.range (2 ^ b)).filter (· ≠ (pos.val / 2 ^ pre.sum) % 2 ^ b)).length =
              2 ^ b - 1 :=
            length_filter_ne_range (2 ^ b) _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
          have hpt : pre.length < sh.h.val - sh.q.val := by simp at hle; omega
          have hbq : b = bs[pre.length]'(by omega) := by
            have h0 := congrArg (·[0]?) hxs
            simp [show pre.length < bs.length by omega] at h0
            exact h0
          have hsum_le : pre.sum + b ≤ sh.h.val := by
            have htake_sum : (bs.take (pre.length + 1)).sum = pre.sum + b := by
              rw [List.take_succ_eq_append_getElem (by omega), List.sum_append, ← hpre, ← hbq]
              simp
            have hsp := congrArg List.sum (List.take_append_drop (pre.length + 1) bs)
            rw [List.sum_append, hsum_bs, htake_sum] at hsp
            omega
          have hall16 : ∀ z ∈ (((List.range (2 ^ b)).filter (· ≠ (pos.val / 2 ^ pre.sum) % 2 ^ b)).map
              fun c => (BSlhDsa128.treeNode seed adrs leaf pre.reverse
                ((pos.val / 2 ^ pre.sum) / 2 ^ b * 2 ^ b + c)).val).map List.length, z = 16 := by
            intro z hz
            simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hz
            rcases hz with ⟨_, ⟨c, ⟨hc_lt, _⟩, rfl⟩, rfl⟩
            have hdiv_lt : pos.val / 2 ^ pre.sum < 2 ^ (sh.h.val - pre.sum) := by
              rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add,
                show sh.h.val - pre.sum + pre.sum = sh.h.val by omega]
              exact hpos
            have hq_lt : (pos.val / 2 ^ pre.sum) / 2 ^ b < 2 ^ (sh.h.val - pre.sum - b) := by
              rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add,
                show sh.h.val - pre.sum - b + b = sh.h.val - pre.sum by omega]
              exact hdiv_lt
            have hmul : ((pos.val / 2 ^ pre.sum) / 2 ^ b + 1) * 2 ^ b ≤ 2 ^ (sh.h.val - pre.sum) := by
              have := Nat.mul_le_mul_right (2 ^ b) (Nat.succ_le_of_lt hq_lt)
              rwa [← Nat.pow_add, show sh.h.val - pre.sum - b + b = sh.h.val - pre.sum by omega] at this
            have hmul' : (pos.val / 2 ^ pre.sum) / 2 ^ b * 2 ^ b + 2 ^ b ≤ 2 ^ (sh.h.val - pre.sum) := by
              simpa [Nat.add_mul, Nat.one_mul] using hmul
            have hm_lt : (pos.val / 2 ^ pre.sum) / 2 ^ b * 2 ^ b + c < 2 ^ (sh.h.val - pre.sum) := by omega
            have hn := hnode16 pre.length ((pos.val / 2 ^ pre.sum) / 2 ^ b * 2 ^ b + c) hpt (by rw [← hpre]; exact hm_lt)
            rwa [← hpre] at hn
          have hsum_const : ∀ (l : List Nat), (∀ z ∈ l, z = 16) → l.sum = 16 * l.length := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons x xs ih =>
              intro hall
              simp [hall x (List.mem_cons_self ..), ih (fun z hz => hall z (List.mem_cons_of_mem _ hz))]
              omega
          rw [hsum_const _ hall16, List.length_map, List.length_map, hfilt_len]
        have hpre' : pre ++ [b] = bs.take (pre ++ [b]).length := by
          have hbq : b = bs[pre.length]'(by simp at hle; omega) := by
            have h0 := congrArg (·[0]?) hxs
            simp [show pre.length < bs.length by simp at hle; omega] at h0
            exact h0
          rw [List.length_append, List.length_singleton, List.take_succ_eq_append_getElem (by simp at hle; omega),
            ← hpre, ← hbq]
        have hxs' : xs = (bs.drop (pre ++ [b]).length).take xs.length := by
          apply List.ext_getElem
          · simp at hle ⊢; omega
          · intro idx hi1 hi2
            have hi_b : idx + 1 < (b :: xs).length := by simp; omega
            have hidx := congrArg (fun l => l[idx + 1]?) hxs
            rw [List.getElem?_eq_getElem hi_b,
              List.getElem?_take_of_lt (by simp; omega),
              List.getElem?_drop,
              List.getElem?_eq_getElem (by simp at hle ⊢; omega)] at hidx
            have heq := Option.some.inj hidx
            simp only [List.getElem_cons_succ, List.getElem_take, List.getElem_drop,
              List.length_append, List.length_singleton] at heq ⊢
            simpa [show pre.length + (idx + 1) = pre.length + 1 + idx by omega] using heq
        rw [hsib_len, ih (pre ++ [b]) (by simp at hle ⊢; omega) hpre' hxs']
        simp [BSlhDsa128.pathLen]
    have hlen_full : (BSlhDsa128.authPath seed adrs leaf bs [] pos.val).length = BSlhDsa128.pathLen bs :=
      hlen_ap bs [] (by simp) rfl (by simp)
    rw [← hlen_full, hsplit, List.length_append]
    omega
  unfold auth
  apply spec_bind (shape_levels_spec sh (by omega))
  intro lv hlv
  step as ⟨iter0, hiter0_s, hiter0_e, hiter0_ex⟩
  unfold auth_loop0
  apply loop.spec_decr_nat
    (measure := fun (it, _) => if it.exhausted ∨ it.«end».val < it.start.val then 0 else it.«end».val + 1 - it.start.val)
    (inv := fun (it, cur) =>
      it.«end» = lv ∧
      1 ≤ it.start.val ∧
      ((it.exhausted = false ∧ it.start.val ≤ lv.val + 1 ∧
          b_slh_dsa_128.toBytes cur.val =
            b_slh_dsa_128.toBytes out.val ++
            BSlhDsa128.authPath seed adrs leaf (bs.take (it.start.val - 1)) [] pos.val) ∨
       (it.exhausted = true ∧
          b_slh_dsa_128.toBytes cur.val =
            b_slh_dsa_128.toBytes out.val ++
            BSlhDsa128.authPath seed adrs leaf bs [] pos.val)))
  · rintro ⟨it, cur⟩ ⟨hend, hstart1, hstate⟩
    dsimp only
    unfold auth_loop0.body
    step as ⟨opt, it1, hnext⟩
    by_cases hdone : it.exhausted ∨ it.«end».val < it.start.val
    · simp only [hdone, ↓reduceIte] at hnext
      rcases hnext with ⟨hopt_none, _⟩
      rw [hopt_none]; dsimp only
      rw [spec_ok]; dsimp only
      rcases hstate with ⟨hexf, _, hcur⟩ | ⟨_, hcur⟩
      · have hgt : lv.val < it.start.val := by
          rcases hdone with h | h
          · rw [hexf] at h; cases h
          · rwa [hend] at h
        have htake : bs.take (it.start.val - 1) = bs :=
          List.take_of_length_le (by rw [hbs_len]; omega)
        rwa [htake] at hcur
      · exact hcur
    · simp only [hdone, ↓reduceIte] at hnext
      have hexf : it.exhausted = false := by
        cases h : it.exhausted <;> simp_all
      have hit_le : it.start.val ≤ lv.val := by
        have hnotlt : ¬ (it.«end».val < it.start.val) := fun h => hdone (Or.inr h)
        rw [hend] at hnotlt; omega
      have hcur : b_slh_dsa_128.toBytes cur.val =
          b_slh_dsa_128.toBytes out.val ++
          BSlhDsa128.authPath seed adrs leaf (bs.take (it.start.val - 1)) [] pos.val := by
        rcases hstate with ⟨_, _, h⟩ | ⟨ht, _⟩
        · exact h
        · rw [hexf] at ht; cases ht
      have hopt : opt = some it.start ∧
          ((it.start.val < lv.val ∧ it1.start.val = it.start.val + 1 ∧ it1.«end» = lv ∧ it1.exhausted = false) ∨
           (it.start.val = lv.val ∧ it1.start = it.start ∧ it1.«end» = lv ∧ it1.exhausted = true)) := by
        by_cases hlt : it.start.val < it.«end».val
        · simp only [hlt, ↓reduceIte] at hnext
          exact ⟨hnext.1, Or.inl ⟨by rw [← hend]; exact hlt, hnext.2.1, by rw [hnext.2.2.1, hend], hnext.2.2.2⟩⟩
        · simp only [hlt, ↓reduceIte] at hnext
          rw [hend] at hlt
          exact ⟨hnext.1, Or.inr ⟨by omega, hnext.2.1, by rw [hnext.2.2.1, hend], hnext.2.2.2⟩⟩
      rcases hopt with ⟨hopt_some, hit1_cases⟩
      rw [hopt_some]; dsimp only
      let t := it.start
      let lvl := t.val - 1
      have hlvl_lt : lvl < sh.h.val - sh.q.val := by dsimp only [lvl, t]; omega
      apply spec_bind (shape_arity_spec sh t)
      intro arU harU
      step as ⟨ar, har⟩
      have har_val : ar.val = if t.val ≤ sh.q.val then 4 else 2 := by
        rw [har, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, harU, Nat.mod_eq_of_lt (by split <;> omega)]
      step as ⟨i1, hi1⟩
      apply spec_bind (shape_s_spec sh i1 (by scalar_tac) (by scalar_tac))
      intro sVal hsVal
      have hsVal_eq : sVal.val = (bs.take lvl).sum := by
        rw [hsVal, hi1]
        exact (sched_take_sum_shape sh.h.val sh.q.val lvl hq (by omega)).symm
      have hsVal_lt64 : sVal.val < 64 := by
        have hsp := congrArg List.sum (List.take_append_drop lvl bs)
        rw [List.sum_append, hsum_bs] at hsp
        rw [hsVal_eq]; omega
      step as ⟨me, hme⟩
      have hme_val : me.val = pos.val / 2 ^ (bs.take lvl).sum := by
        rw [hme, Nat.shiftRight_eq_div_pow, hsVal_eq]
      have har_pos : 0 < ar.val := by rw [har_val]; split <;> omega
      step as ⟨i3, hi3⟩
      have hi3_val : i3.val = me.val / ar.val := by rw [hi3]
      have har_eq_pow : ar.val = 2 ^ (bs[lvl]'(by omega)) := by
        rw [har_val, show t.val = lvl + 1 by dsimp only [lvl, t]; omega]
        exact (sched_getElem_shape sh.h.val sh.q.val lvl hq hlvl_lt).symm
      have hsum_next : (bs.take lvl).sum + bs[lvl]'(by omega) ≤ sh.h.val := by
        have h1 : (bs.take (lvl + 1)).sum = (bs.take lvl).sum + bs[lvl]'(by omega) := by
          rw [List.take_succ_eq_append_getElem (by omega), List.sum_append]; simp
        have hsp := congrArg List.sum (List.take_append_drop (lvl + 1) bs)
        rw [List.sum_append, hsum_bs, h1] at hsp
        omega
      have hme_lt : me.val < 2 ^ (sh.h.val - (bs.take lvl).sum) := by
        rw [hme_val, Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add,
          show sh.h.val - (bs.take lvl).sum + (bs.take lvl).sum = sh.h.val by omega]
        exact hpos
      have hfirst_add_le : i3.val * ar.val + ar.val ≤ 2 ^ (sh.h.val - (bs.take lvl).sum) := by
        rw [hi3_val, har_eq_pow]
        have hq_lt : me.val / 2 ^ bs[lvl] < 2 ^ (sh.h.val - (bs.take lvl).sum - bs[lvl]) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add,
            show sh.h.val - (bs.take lvl).sum - bs[lvl] + bs[lvl] = sh.h.val - (bs.take lvl).sum by omega]
          exact hme_lt
        have := Nat.mul_le_mul_right (2 ^ bs[lvl]) (Nat.succ_le_of_lt hq_lt)
        rw [← Nat.pow_add, show sh.h.val - (bs.take lvl).sum - bs[lvl] + bs[lvl] = sh.h.val - (bs.take lvl).sum by omega] at this
        simpa [Nat.add_mul, Nat.one_mul] using this
      have h2pow_le : 2 ^ (sh.h.val - (bs.take lvl).sum) ≤ 2 ^ 63 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hfirst_le_u64 : i3.val * ar.val ≤ U64.max := by scalar_tac
      step as ⟨first, hfirst⟩
      have hi4_le_u64 : first.val + ar.val ≤ U64.max := by scalar_tac
      step as ⟨i4, hi4⟩
      have hinner : auth_loop0_loop0 inst { start := first, «end» := i4 } get cur t me ⦃ out1 =>
          b_slh_dsa_128.toBytes out1.val =
            b_slh_dsa_128.toBytes cur.val ++
            BSlhDsa128.siblings seed adrs leaf (bs.take lvl).reverse (bs[lvl]'(by omega))
              (me.val / ar.val) (me.val % ar.val) ⦄ := by
        unfold auth_loop0_loop0
        let sibPrefix (k : Nat) : Bytes :=
          (((List.range k).filter (· ≠ me.val % ar.val)).map fun c =>
            (BSlhDsa128.treeNode seed adrs leaf (bs.take lvl).reverse (first.val + c)).val).flatten
        have hcur_len_le : cur.length + 16 * (ar.val - 1) ≤ Usize.max := by
          have hcl : cur.length = out.length + (BSlhDsa128.authPath seed adrs leaf (bs.take lvl) [] pos.val).length := by
            have := congrArg List.length hcur; simpa using this
          have hnext_ap : (BSlhDsa128.authPath seed adrs leaf (bs.take (lvl + 1)) [] pos.val).length ≤
              BSlhDsa128.pathLen bs := hpathLen_eq (lvl + 1) (by omega)
          have hstep_len : (BSlhDsa128.authPath seed adrs leaf (bs.take (lvl + 1)) [] pos.val).length =
              (BSlhDsa128.authPath seed adrs leaf (bs.take lvl) [] pos.val).length + 16 * (ar.val - 1) := by
            rw [List.take_succ_eq_append_getElem (by omega), authPath_split, List.length_append]
            congr 1
            simp only [BSlhDsa128.authPath, List.nil_append, List.append_nil, BSlhDsa128.siblings,
              List.length_flatten, ← har_eq_pow, ← hme_val]
            have hall16 : ∀ z ∈ (((List.range ar.val).filter (· ≠ me.val % ar.val)).map
                fun c => (BSlhDsa128.treeNode seed adrs leaf (bs.take lvl).reverse
                  (me.val / ar.val * ar.val + c)).val).map List.length, z = 16 := by
              intro z hz
              simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hz
              rcases hz with ⟨_, ⟨c, ⟨hc, _⟩, rfl⟩, rfl⟩
              exact hnode16 lvl (me.val / ar.val * ar.val + c) hlvl_lt (by rw [← hi3_val]; omega)
            have hsum_const : ∀ (l : List Nat), (∀ z ∈ l, z = 16) → l.sum = 16 * l.length := by
              intro l
              induction l with
              | nil => intro _; simp
              | cons x xs ih =>
                intro hall
                simp [hall x (List.mem_cons_self ..), ih (fun z hz => hall z (List.mem_cons_of_mem _ hz))]
                omega
            rw [hsum_const _ hall16, List.length_map, List.length_map,
              length_filter_ne_range ar.val _ (Nat.mod_lt _ har_pos)]
          have hroom' : out.length + BSlhDsa128.pathLen bs ≤ Usize.max := hroom
          omega
        apply loop.spec_decr_nat
          (measure := fun (itM, _) => i4.val - itM.start.val)
          (inv := fun (itM, v) =>
            first.val ≤ itM.start.val ∧ itM.start.val ≤ i4.val ∧ itM.«end» = i4 ∧
            b_slh_dsa_128.toBytes v.val = b_slh_dsa_128.toBytes cur.val ++ sibPrefix (itM.start.val - first.val) ∧
            v.length ≤ cur.length + 16 * ((List.range (itM.start.val - first.val)).filter (· ≠ me.val % ar.val)).length)
        · rintro ⟨itM, v⟩ ⟨hlo, hhi, hm_end, hv, hvlen⟩
          dsimp only
          unfold auth_loop0_loop0.body
          step as ⟨optM, itM1, hnextM, hitM1_end⟩
          by_cases hltM : itM.start.val < itM.«end».val
          · simp only [hltM, ↓reduceIte] at hnextM
            rcases hnextM with ⟨hoptM, hitM1_start⟩
            rw [hoptM]; dsimp only
            let c := itM.start.val - first.val
            have hc_lt : c < ar.val := by rw [hm_end] at hltM; omega
            have hme_eq : me.val = first.val + me.val % ar.val := by
              rw [hfirst, hi3_val, Nat.mul_comm]
              exact (Nat.div_add_mod me.val ar.val).symm
            have hne_iff : itM.start ≠ me ↔ c ≠ me.val % ar.val := by
              constructor
              · intro hne heq; apply hne; apply UScalar.eq_of_val_eq; omega
              · intro hne heq; apply hne; have := congrArg UScalar.val heq; omega
            have hrange_succ : List.range (c + 1) = List.range c ++ [c] := List.range_succ
            split
            · rename_i hne_m
              have hc_ne : c ≠ me.val % ar.val :=
                hne_iff.mp (fun h => by simp [h] at hne_m)
              step as ⟨i1', hi1'⟩
              have hm_lt : itM.start.val < 2 ^ (sh.h.val - (bs.take lvl).sum) := by omega
              apply spec_bind (hget i1' itM.start (by rw [hi1']; exact hlvl_lt) (by rw [hi1']; exact hm_lt))
              intro nd hnd
              step as ⟨s_nd, hs_nd⟩
              have hv_room : v.length + s_nd.length ≤ Usize.max := by
                have hfl_lt : ((List.range c).filter (· ≠ me.val % ar.val)).length + 1 ≤ ar.val - 1 := by
                  have hsub_len : ((List.range (c + 1)).filter (· ≠ me.val % ar.val)).length ≤
                      ((List.range ar.val).filter (· ≠ me.val % ar.val)).length := by
                    have hsp : List.range ar.val = List.range (c + 1) ++ (List.range ar.val).drop (c + 1) := by
                      conv_lhs =>
                        rw [← List.take_append_drop (c + 1) (List.range ar.val), List.take_range,
                          Nat.min_eq_left (by omega)]
                    rw [hsp, List.filter_append, List.length_append]; omega
                  have hfull_filt : ((List.range ar.val).filter (· ≠ me.val % ar.val)).length = ar.val - 1 :=
                    length_filter_ne_range ar.val _ (Nat.mod_lt _ har_pos)
                  rw [hrange_succ, List.filter_append, List.filter_cons_of_pos (by simp [hc_ne]),
                    List.filter_nil, List.length_append, List.length_singleton] at hsub_len
                  omega
                have hs_nd_len : s_nd.length = 16 := by
                  change s_nd.val.length = 16; rw [hs_nd, Array.val_to_slice]; exact nd.property
                have hvlen' : v.length ≤ cur.length + 16 * ((List.range c).filter (· ≠ me.val % ar.val)).length := hvlen
                omega
              have hfc_pos : List.filter (fun x => decide (x ≠ me.val % ar.val)) [c] = [c] := by
                simp [hc_ne]
              apply spec_bind (vec_extend_from_slice_u8_spec v s_nd hv_room)
              intro out1 hout1
              rw [spec_ok]; dsimp only
              refine ⟨by omega, by omega, by rw [hitM1_end, hm_end], ?_, ?_, by omega⟩
              · rw [hout1, toBytes_append, hv, hs_nd, Array.val_to_slice, hnd,
                  show itM1.start.val - first.val = c + 1 by omega]
                simp only [sibPrefix, hrange_succ, List.filter_append, hfc_pos,
                  List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
                  List.append_assoc, hi1', show first.val + c = itM.start.val by omega]; rfl
              · have hout1_len : out1.length = v.length + 16 := by
                  change out1.val.length = v.length + 16; rw [hout1, hs_nd, Array.val_to_slice]; simp
                rw [hout1_len, show itM1.start.val - first.val = c + 1 by omega,
                  hrange_succ, List.filter_append, hfc_pos,
                  List.length_append, List.length_singleton]
                have hvlen' : v.length ≤ cur.length + 16 * ((List.range c).filter (· ≠ me.val % ar.val)).length := hvlen
                omega
            · rename_i heq_m
              have hc_eq : c = me.val % ar.val := by
                by_contra hne
                apply heq_m
                have hne_u : itM.start ≠ me := hne_iff.mpr hne
                simpa using hne_u
              have hfc : List.filter (fun x => decide (x ≠ me.val % ar.val)) [c] = [] := by
                simp [hc_eq]
              rw [spec_ok]; dsimp only
              refine ⟨by omega, by omega, by rw [hitM1_end, hm_end], ?_, ?_, by omega⟩
              · rw [hv, show itM1.start.val - first.val = c + 1 by omega]
                simp only [sibPrefix, hrange_succ, List.filter_append, hfc, List.append_nil]; rfl
              · rw [show itM1.start.val - first.val = c + 1 by omega,
                  hrange_succ, List.filter_append, hfc, List.append_nil]
                exact hvlen
          · simp only [hltM, ↓reduceIte] at hnextM
            rcases hnextM with ⟨hoptM, _⟩
            rw [hoptM]; dsimp only
            rw [spec_ok]; dsimp only
            have hfin : itM.start.val - first.val = ar.val := by rw [hm_end] at hltM; omega
            rw [hv, hfin]
            simp only [sibPrefix, BSlhDsa128.siblings, hfirst, hi3_val, ← har_eq_pow]
        · dsimp only
          refine ⟨Nat.le_refl _, by omega, rfl, ?_, by simp⟩
          simp [sibPrefix]
      apply spec_bind hinner
      intro out1 hout1
      rw [spec_ok]; dsimp only
      have hout1_eq : b_slh_dsa_128.toBytes out1.val =
          b_slh_dsa_128.toBytes out.val ++
          BSlhDsa128.authPath seed adrs leaf (bs.take (lvl + 1)) [] pos.val := by
        rw [hout1, hcur, List.append_assoc]
        congr 1
        rw [List.take_succ_eq_append_getElem (by omega), authPath_split]
        congr 1
        simp only [BSlhDsa128.authPath, List.nil_append, List.append_nil, ← hme_val, ← har_eq_pow]
      rcases hit1_cases with ⟨hlt_lv, hit1_s, hit1_e, hit1_ex⟩ | ⟨heq_lv, hit1_s, hit1_e, hit1_ex⟩
      · refine ⟨hit1_e, by omega, Or.inl ⟨hit1_ex, by omega, ?_⟩, ?_⟩
        · simpa [show it1.start.val - 1 = lvl + 1 by dsimp only [lvl, t]; omega] using hout1_eq
        · have hnot1 : ¬ (it1.exhausted = true ∨ it1.«end».val < it1.start.val) := by
            simp [hit1_ex, hit1_e]; omega
          rw [ite_eq_right hnot1, ite_eq_right hdone, hit1_e, hend, hit1_s]; omega
      · refine ⟨hit1_e, by rw [hit1_s]; omega, Or.inr ⟨hit1_ex, ?_⟩, ?_⟩
        · have htake_all : bs.take (lvl + 1) = bs :=
            List.take_of_length_le (by rw [hbs_len]; dsimp only [lvl, t]; omega)
          rwa [htake_all] at hout1_eq
        · have hdone1 : it1.exhausted = true ∨ it1.«end».val < it1.start.val := Or.inl hit1_ex
          rw [ite_eq_left hdone1, ite_eq_right hdone, hend]; omega
  · refine ⟨hiter0_e, by rw [hiter0_s]; decide, Or.inl ⟨hiter0_ex, by rw [hiter0_s]; scalar_tac, ?_⟩⟩
    rw [hiter0_s]; simp [BSlhDsa128.authPath]

/-! ## Section 5: Top-level `Signer.sign` API & self-check integrity -/

/-- `Signer.sign` rejects any context longer than 255 bytes with `SignError.ContextTooLong` without
calling `getrandom` or `Signer::signature`, for every `HashModel` and every `SignEnv`. -/
theorem signer_sign_long_ctx_rejects [HashModel] [SignEnv]
    (self : Signer) (ctx msg : Slice U8) (rand : Option (Array U8 16#usize))
    (hctx : 255 < ctx.length) :
    Signer.sign self ctx msg rand ⦃ r => r = core.result.Result.Err SignError.ContextTooLong ⦄ := by
  unfold Signer.sign b_slh_dsa_128_sign.zeroize.Zeroizing.new
  simp only [bind_ok]
  split
  · rw [spec_ok]
  · rename_i hle; exfalso; apply hle; scalar_tac

/-- In hedged mode (`rand = none`), if `getrandom` fails, `Signer.sign` returns
`SignError.RandomUnavailable` for every `HashModel` and every `ctx.length ≤ 255`. -/
theorem signer_sign_hedged_rand_err [HashModel] [env : SignEnv]
    (self : Signer) (ctx msg : Slice U8) (hctx : ctx.length ≤ 255)
    (herr : ∀ s : Slice U8, s.length = 16 →
      env.getrandom s ⦃ (res, _) => ∃ e, res = core.result.Result.Err e ⦄) :
    Signer.sign self ctx msg none ⦃ r => r = core.result.Result.Err SignError.RandomUnavailable ⦄ := by
  unfold Signer.sign
    b_slh_dsa_128_sign.zeroize.Zeroizing.new
    b_slh_dsa_128_sign.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
    b_slh_dsa_128_sign.zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
    b_slh_dsa_128_sign.getrandom.getrandom
  simp only [bind_ok]
  rw [ite_eq_right (by scalar_tac)]
  apply spec_bind (array_index_mut_rangeFull_spec (Array.repeat 16#usize 0#u8))
  rintro ⟨s, back⟩ ⟨_, hsl, _⟩
  apply spec_bind (herr s hsl)
  rintro ⟨r1, s1⟩ ⟨e, rfl⟩
  unfold core.result.Result.map_err
    Signer.sign.closure.Insts.CoreOpsFunctionFnOnceTupleErrorSignError
    Signer.sign.closure.Insts.CoreOpsFunctionFnOnceTupleErrorSignError.call_once
    core.result.Result.Insts.CoreOpsTry.branch
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
    core.convert.FromSame core.convert.FromSame.from
  simp [bind_ok, spec_ok]

/-- Total-correctness characterization of `Signer.sign` with explicit randomness `rand = some x`
(including deterministic signing `x = PK.seed`), composed with `BSlhDsa128.Refine.verify_refines`:
- If `Signer::signature` returns `Err e`, `Signer.sign` returns `Err e`.
- If `Signer::signature` returns `Ok z`, `Signer.sign` returns `Ok z.val` when `self.p` is canonical
  and `BSlhDsa128.verify` accepts `z.val`, and `Err SelfCheckFailed` otherwise. -/
theorem signer_sign_some_spec [HashModel] [env : SignEnv]
    (self : Signer) (ctx msg : Slice U8) (x : Array U8 u16)
    (last : alloc.vec.Vec (Array U8 u16)) (root : Array U8 u16)
    (hctx : ctx.length ≤ 255)
    (hlast : self.top.val.getLast? = some last) (hroot : last.val[0]? = some root)
    (resSig : core.result.Result (zeroize.Zeroizing (alloc.vec.Vec U8)) SignError)
    (hsig : env.signature self ctx msg x ⦃ r => r = resSig ⦄) :
    Signer.sign self ctx msg (some x) ⦃ r =>
      match resSig with
      | .Err e => r = .Err e
      | .Ok z =>
        let ok := canonical (toVerifyParams self.p) &&
          BSlhDsa128.verify (toSpec (toVerifyParams self.p))
            (b_slh_dsa_128.toBytes self.pk_seed.val ++ b_slh_dsa_128.toBytes root.val)
            (b_slh_dsa_128.toBytes ctx.val)
            (b_slh_dsa_128.toBytes msg.val)
            (b_slh_dsa_128.toBytes z.val.val)
        r = if ok then .Ok z.val else .Err .SelfCheckFailed ⦄ := by
  unfold Signer.sign
    b_slh_dsa_128_sign.zeroize.Zeroizing.new
    b_slh_dsa_128_sign.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
    b_slh_dsa_128_sign.zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
    b_slh_dsa_128_sign.Signer.signature
    b_slh_dsa_128_sign.b_slh_dsa_128.verify
    b_slh_dsa_128_sign.core.mem.take
    b_slh_dsa_128_sign.alloc.vec.Vec.Insts.CoreDefaultDefault
    b_slh_dsa_128_sign.alloc.vec.Vec.Insts.CoreDefaultDefault.default
  simp only [bind_ok]
  rw [ite_eq_right (by scalar_tac)]
  step as ⟨s, back, hs, hback⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  have hx_eq : back s2 = x := by
    apply Aeneas.Std.Array.ext
    rw [hback, Array.from_slice_val _ _ (by change s2.val.length = 16; rw [hs2, hs1, Array.val_to_slice]; exact x.property),
      hs2, hs1, Array.val_to_slice]
  rw [hx_eq]
  apply spec_bind hsig
  intro r2 hr2
  subst hr2
  cases r2 with
  | Err e =>
    unfold core.result.Result.Insts.CoreOpsTry.branch
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      core.convert.FromSame core.convert.FromSame.from
    simp [bind_ok, spec_ok]
  | Ok z =>
    unfold core.result.Result.Insts.CoreOpsTry.branch
    simp only [bind_ok]
    apply spec_bind (signer_public_key_spec self last root hlast hroot)
    intro pk hpk
    apply spec_bind (verify_refines (toVerifyParams self.p) pk ctx msg (alloc.vec.Vec.deref z.val))
    intro b hb
    have hb_eq : b = (canonical (toVerifyParams self.p) &&
        BSlhDsa128.verify (toSpec (toVerifyParams self.p))
          (b_slh_dsa_128.toBytes self.pk_seed.val ++ b_slh_dsa_128.toBytes root.val)
          (b_slh_dsa_128.toBytes ctx.val)
          (b_slh_dsa_128.toBytes msg.val)
          (b_slh_dsa_128.toBytes z.val.val)) := by
      simpa [hpk, alloc.vec.Vec.deref] using hb
    cases b with
    | true =>
      simp only [↓reduceIte, spec_ok, ← hb_eq]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, ← hb_eq]

private theorem bind_eq_ok_elim {α β : Type _} {m : Result α} {k : α → Result β} {y : β}
    (h : Std.bind m k = .ok y) : ∃ x, m = .ok x ∧ k x = .ok y := by
  have hspec : Std.bind m k ⦃ r => r = y ⦄ := by rw [h, spec_ok]
  cases hm : m with
  | ret x =>
    rw [hm] at h
    have h1 : Std.bind (ok x) k = ok y := h
    rw [bind_ok] at h1
    exact ⟨x, rfl, h1⟩
  | vis e f =>
    change m = Result.vis e f at hm
    rw [hm, bind_vis, spec_vis] at hspec
    exact False.elim hspec
  | div =>
    change m = Result.div at hm
    rw [hm, bind_div, spec_div] at hspec
    exact False.elim hspec

/-- **Signer self-check integrity**: for EVERY `HashModel`, EVERY `SignEnv` (making zero assumptions
on `getrandom` or `Signer::signature`, even under arbitrary faults in `Signer::signature`), and every
`Signer` with non-empty root level, whenever `Signer.sign` succeeds and releases `sig`, the context
has at most 255 bytes, `self.p` is canonical, and `BSlhDsa128.verify` accepts `(pk, ctx, msg, sig)`. -/
theorem signer_sign_ok_implies_verify [HashModel] [env : SignEnv]
    (self : Signer) (ctx msg : Slice U8) (rand : Option (Array U8 u16))
    (last : alloc.vec.Vec (Array U8 u16)) (root : Array U8 u16)
    (hlast : self.top.val.getLast? = some last) (hroot : last.val[0]? = some root)
    (sig : alloc.vec.Vec U8)
    (hok : Signer.sign self ctx msg rand = .ok (core.result.Result.Ok sig)) :
    ctx.length ≤ 255 ∧
    canonical (toVerifyParams self.p) = true ∧
    BSlhDsa128.verify (toSpec (toVerifyParams self.p))
      (b_slh_dsa_128.toBytes self.pk_seed.val ++ b_slh_dsa_128.toBytes root.val)
      (b_slh_dsa_128.toBytes ctx.val)
      (b_slh_dsa_128.toBytes msg.val)
      (b_slh_dsa_128.toBytes sig.val) = true := by
  by_cases hctx : ctx.length ≤ 255
  · refine ⟨hctx, ?_⟩
    have hpost : ∀ (r : Array U8 u16),
        Std.bind (env.signature self ctx msg r) (fun r4 =>
          Std.bind (core.result.Result.Insts.CoreOpsTry.branch r4) (fun cf1 =>
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val =>
              Std.bind (Signer.public_key self) (fun a4 =>
                Std.bind (_root_.b_slh_dsa_128.verify (toVerifyParams self.p) a4 ctx msg val.val.deref) (fun b =>
                  if b then ok (core.result.Result.Ok val.val)
                  else ok (core.result.Result.Err SignError.SelfCheckFailed)))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (alloc.vec.Vec U8) (core.convert.FromSame SignError) residual)) =
          .ok (core.result.Result.Ok sig) →
        canonical (toVerifyParams self.p) = true ∧
        BSlhDsa128.verify (toSpec (toVerifyParams self.p))
          (b_slh_dsa_128.toBytes self.pk_seed.val ++ b_slh_dsa_128.toBytes root.val)
          (b_slh_dsa_128.toBytes ctx.val)
          (b_slh_dsa_128.toBytes msg.val)
          (b_slh_dsa_128.toBytes sig.val) = true := by
      intro r hdo
      obtain ⟨r4, _, hr4⟩ := bind_eq_ok_elim hdo
      cases r4 with
      | Err e =>
        unfold core.result.Result.Insts.CoreOpsTry.branch
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          core.convert.FromSame core.convert.FromSame.from at hr4
        dsimp only at hr4
        rw [bind_ok] at hr4
        dsimp only at hr4
        rw [bind_tc_ok] at hr4
        cases ok_inj hr4
      | Ok val =>
        unfold core.result.Result.Insts.CoreOpsTry.branch at hr4
        dsimp only at hr4
        rw [bind_ok] at hr4
        dsimp only at hr4
        have hspec : (Std.bind (Signer.public_key self) (fun a4 =>
            Std.bind (_root_.b_slh_dsa_128.verify (toVerifyParams self.p) a4 ctx msg val.val.deref) (fun b =>
              if b then ok (core.result.Result.Ok val.val)
              else ok (core.result.Result.Err SignError.SelfCheckFailed)))) ⦃ out =>
            out = .Ok sig →
              canonical (toVerifyParams self.p) = true ∧
              BSlhDsa128.verify (toSpec (toVerifyParams self.p))
                (b_slh_dsa_128.toBytes self.pk_seed.val ++ b_slh_dsa_128.toBytes root.val)
                (b_slh_dsa_128.toBytes ctx.val)
                (b_slh_dsa_128.toBytes msg.val)
                (b_slh_dsa_128.toBytes sig.val) = true ⦄ := by
          apply spec_bind (signer_public_key_spec self last root hlast hroot)
          intro pk hpk
          apply spec_bind (verify_refines (toVerifyParams self.p) pk ctx msg (alloc.vec.Vec.deref val.val))
          intro b hb
          cases b with
          | true =>
            rw [ite_eq_left rfl, spec_ok]
            intro heq
            cases heq
            have hbt : (canonical (toVerifyParams self.p) &&
                BSlhDsa128.verify (toSpec (toVerifyParams self.p))
                  (b_slh_dsa_128.toBytes self.pk_seed.val ++ b_slh_dsa_128.toBytes root.val)
                  (b_slh_dsa_128.toBytes ctx.val)
                  (b_slh_dsa_128.toBytes msg.val)
                  (b_slh_dsa_128.toBytes val.val.val)) = true := by
              simpa [hpk, alloc.vec.Vec.deref] using hb.symm
            exact Bool.and_eq_true _ _ |>.mp hbt
          | false =>
            rw [ite_eq_right (by decide), spec_ok]
            intro heq; cases heq
        rw [hr4, spec_ok] at hspec
        exact hspec rfl
    unfold Signer.sign
      b_slh_dsa_128_sign.zeroize.Zeroizing.new
      b_slh_dsa_128_sign.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      b_slh_dsa_128_sign.zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      b_slh_dsa_128_sign.Signer.signature
      b_slh_dsa_128_sign.getrandom.getrandom
      b_slh_dsa_128_sign.b_slh_dsa_128.verify
      b_slh_dsa_128_sign.core.mem.take
      b_slh_dsa_128_sign.alloc.vec.Vec.Insts.CoreDefaultDefault
      b_slh_dsa_128_sign.alloc.vec.Vec.Insts.CoreDefaultDefault.default at hok
    simp only [bind_ok] at hok
    rw [ite_eq_right (by scalar_tac)] at hok
    cases rand with
    | some x =>
      dsimp only at hok
      obtain ⟨p1, _, hp1⟩ := bind_eq_ok_elim hok
      obtain ⟨s1, _, hs1⟩ := bind_eq_ok_elim hp1
      obtain ⟨s2, _, hs2⟩ := bind_eq_ok_elim hs1
      exact hpost (p1.2 s2) hs2
    | none =>
      dsimp only at hok
      obtain ⟨p1, _, hp1⟩ := bind_eq_ok_elim hok
      obtain ⟨⟨r1, s1⟩, _, hr1⟩ := bind_eq_ok_elim hp1
      dsimp only at hr1
      obtain ⟨r2, hr2_eq, hr2⟩ := bind_eq_ok_elim hr1
      obtain ⟨cf, hcf_eq, hcf⟩ := bind_eq_ok_elim hr2
      cases r1 with
      | Err e =>
        unfold core.result.Result.map_err
          Signer.sign.closure.Insts.CoreOpsFunctionFnOnceTupleErrorSignError
          Signer.sign.closure.Insts.CoreOpsFunctionFnOnceTupleErrorSignError.call_once at hr2_eq
        dsimp only at hr2_eq
        rw [bind_tc_ok] at hr2_eq
        have hr2_err := ok_inj hr2_eq
        subst hr2_err
        unfold core.result.Result.Insts.CoreOpsTry.branch at hcf_eq
        dsimp only at hcf_eq
        have hcf_brk := ok_inj hcf_eq
        subst hcf_brk
        unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          core.convert.FromSame core.convert.FromSame.from at hcf
        dsimp only at hcf
        rw [bind_tc_ok] at hcf
        cases ok_inj hcf
      | Ok u =>
        unfold core.result.Result.map_err at hr2_eq
        dsimp only at hr2_eq
        have hr2_ok := ok_inj hr2_eq
        subst hr2_ok
        unfold core.result.Result.Insts.CoreOpsTry.branch at hcf_eq
        dsimp only at hcf_eq
        have hcf_cont := ok_inj hcf_eq
        subst hcf_cont
        exact hpost (p1.2 s1) hcf
  · have hrej := signer_sign_long_ctx_rejects self ctx msg rand (by omega)
    rw [hok, spec_ok] at hrej
    cases hrej

end BSlhDsa128.Refine
