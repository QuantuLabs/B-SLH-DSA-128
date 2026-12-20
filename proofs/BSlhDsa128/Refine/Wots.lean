import BSlhDsa128.Refine.Steps
import BSlhDsa128.Refine.Digest
import BSlhDsa128.Theorems.Wots

/-! # Refinement: WOTS+C loops (`chain_w16`, `chain_into`, `wots_one`, `wots_word16`, `wots_layer`)

Proves total correctness of every WOTS+C function of `verify/src/lib.rs` against `BSlhDsa128.Spec.Wots`
(`BSlhDsa128.chain`, `BSlhDsa128.chainEnds`, `BSlhDsa128.digits`) under range and buffer hypotheses that the calls from `verify`
meet (all `1 ≤ lgw ≤ 8`, both the unrolled `w = 16, l = 32` fast path and the generic loop); the proof of
`BSlhDsa128.Refine.verify_refines` discharges them. -/

open Aeneas Aeneas.Std Result WP

set_option linter.concreteInstances false

namespace BSlhDsa128.Refine

/-! ### Pure chain and buffer helpers -/

/-- Before `set_b7`, each 76-byte half of `uv` holds `PK.seed′`, type, layer and key index in bytes
0..23 and zeros in bytes 24..27. Byte 23 is the chain index. -/
def wotsHalfPre (buf seed : Bytes) (j g : Nat) : Prop :=
  buf.take 23 = seed ++ be 0 1 ++ be j 1 ++ be g 5 ∧ BSlhDsa128.slice buf 24 3 = be 0 3

/-- The 27-byte invariant of a 76-byte half after `set_b7 i`. -/
def wotsChainPre (buf seed : Bytes) (j g i : Nat) : Prop :=
  buf.take 27 = BSlhDsa128.Loop.chainPre seed j g i ++ be 0 3

theorem wotsHalfPre_of_chainPre {buf seed : Bytes} {j g i : Nat} (hseed : seed.length = 16)
    (h : wotsChainPre buf seed j g i) : wotsHalfPre buf seed j g := by
  have h23 : (seed ++ be 0 1 ++ be j 1 ++ be g 5).length = 23 := by simp [hseed, be_length]
  have h24 : (BSlhDsa128.Loop.chainPre seed j g i).length = 24 := by simp [BSlhDsa128.Loop.chainPre, hseed, be_length]
  constructor
  · have := congrArg (List.take 23) h
    rw [List.take_take, Nat.min_eq_left (by omega)] at this
    rw [this, BSlhDsa128.Loop.chainPre, List.append_assoc, List.take_left' h23]
  · have := congrArg (List.drop 24) h
    rw [show (27 : Nat) = 24 + 3 from rfl, ← BSlhDsa128.Loop.slice_eq] at this
    rw [this, List.drop_left' h24]

theorem wotsChainPre_setB7 {buf seed : Bytes} {j g i : Nat} (hlen : buf.length = 76)
    (h : wotsHalfPre buf seed j g) : wotsChainPre (BSlhDsa128.Loop.setB7 buf i) seed j g i := by
  have h24 : (buf.take 23 ++ be i 1).length = 24 := by simp [hlen, be_length]
  unfold wotsChainPre BSlhDsa128.Loop.setB7 BSlhDsa128.Loop.writeAt
  rw [be_length, show (27 : Nat) = 24 + 3 from rfl, List.take_add, List.take_left' h24,
    List.drop_left' h24, h.1, ← BSlhDsa128.slice, h.2, BSlhDsa128.Loop.chainPre]

theorem wotsHalfPre_of_adrs {buf seed : Bytes} {j g : Nat} (hseed : seed.length = 16)
    (h : buf.take 28 = seed ++ (be 0 1 ++ be j 1 ++ be g 5 ++ be 0 1 ++ be 0 4)) :
    wotsHalfPre buf seed j g := by
  have h23 : (seed ++ be 0 1 ++ be j 1 ++ be g 5).length = 23 := by simp [hseed, be_length]
  have h24 : (seed ++ be 0 1 ++ be j 1 ++ be g 5 ++ be 0 1).length = 24 := by simp [hseed, be_length]
  have hbe : seed ++ (be 0 1 ++ be j 1 ++ be g 5 ++ be 0 1 ++ be 0 4) =
      (seed ++ be 0 1 ++ be j 1 ++ be g 5 ++ be 0 1) ++ be 0 4 := by simp [List.append_assoc]
  rw [hbe] at h
  constructor
  · have := congrArg (List.take 23) h
    rw [List.take_take, Nat.min_eq_left (by omega)] at this
    rw [this, List.append_assoc, List.take_left' h23]
  · have := congrArg (fun l => (l.drop 24).take 3) h
    rw [List.drop_take, show 28 - 24 = 4 from rfl, List.take_take, Nat.min_eq_left (by omega),
      List.drop_left' h24] at this
    rw [BSlhDsa128.slice, this]; decide

theorem wotsChainPre_put28 {buf src seed : Bytes} {j g i so : Nat} (hlen : buf.length = 76)
    (h : wotsChainPre buf seed j g i) : wotsChainPre (BSlhDsa128.Loop.put buf 28 src so) seed j g i := by
  unfold wotsChainPre BSlhDsa128.Loop.put
  rw [BSlhDsa128.Loop.take_writeAt _ _ _ _ (by omega) (by omega)]
  exact h

theorem slice_put28 {buf src : Bytes} {so : Nat} (hlen : buf.length = 76)
    (hso : so + 16 ≤ src.length) :
    BSlhDsa128.slice (BSlhDsa128.Loop.put buf 28 src so) 28 16 = BSlhDsa128.slice src so 16 := by
  have hs : (BSlhDsa128.slice src so 16).length = 16 := by simp [BSlhDsa128.slice]; omega
  unfold BSlhDsa128.Loop.put
  rw [BSlhDsa128.Loop.slice_writeAt _ _ _ _ (by omega) (by omega), List.take_of_length_le hs.le]

theorem chain_succ_right [HashModel] (seed : Bytes) (j g i : Nat) (x : Bytes) (c s : Nat) :
    (BSlhDsa128.chain seed j g i x c (s + 1)).val =
      (BSlhDsa128.th seed (.wotsHash j g i (c + s)) (BSlhDsa128.chain seed j g i x c s).val).val := by
  rw [BSlhDsa128.chain_add]
  simp [BSlhDsa128.chain, Traced.val_bind, Traced.val_pure]

theorem chain_val_zero [HashModel] (seed : Bytes) (j g i : Nat) (x : Bytes) (c : Nat) :
    (BSlhDsa128.chain seed j g i x c 0).val = x := rfl

theorem chainEnds_append [HashModel] (p : Params) (seed : Bytes) (j g : Nat)
    (cs1 cs2 : List Nat) (vals : Bytes) (i : Nat) :
    (BSlhDsa128.chainEnds p seed j g (cs1 ++ cs2) vals i).val =
      (BSlhDsa128.chainEnds p seed j g cs1 vals i).val ++
        (BSlhDsa128.chainEnds p seed j g cs2 (vals.drop (16 * cs1.length)) (i + cs1.length)).val := by
  induction cs1 generalizing vals i with
  | nil => simp [BSlhDsa128.chainEnds]
  | cons c cs ih =>
    simp only [List.cons_append, BSlhDsa128.chainEnds, Traced.val_bind, Traced.val_pure, List.length_cons]
    rw [ih (vals.drop 16) (i + 1), List.drop_drop,
      show 16 + 16 * cs.length = 16 * (cs.length + 1) by omega,
      show i + 1 + cs.length = i + (cs.length + 1) by omega]

theorem chainEnds_snoc [HashModel] (p : Params) (seed : Bytes) (j g : Nat)
    (cs : List Nat) (c : Nat) (vals : Bytes) (base : Nat) :
    (BSlhDsa128.chainEnds p seed j g (cs ++ [c]) vals base).val.flatten =
      (BSlhDsa128.chainEnds p seed j g cs vals base).val.flatten ++
        (BSlhDsa128.chain seed j g (base + cs.length) (BSlhDsa128.slice vals (16 * cs.length) 16) c (p.w - 1 - c)).val := by
  rw [chainEnds_append]
  simp [BSlhDsa128.chainEnds, Traced.val_bind, Traced.val_pure, BSlhDsa128.slice]

theorem chainEnds_val_length [HashModel] (p : Params) (seed : Bytes) (j g : Nat)
    (cs : List Nat) (vals : Bytes) (i : Nat) (hvals : 16 * cs.length ≤ vals.length) :
    (BSlhDsa128.chainEnds p seed j g cs vals i).val.flatten.length = 16 * cs.length := by
  induction cs generalizing vals i with
  | nil => simp [BSlhDsa128.chainEnds]
  | cons c cs ih =>
    simp only [BSlhDsa128.chainEnds, Traced.val_bind, Traced.val_pure, List.flatten_cons, List.length_append,
      List.length_cons] at hvals ⊢
    have hc16 : (BSlhDsa128.chain seed j g i (vals.take 16) c (p.w - 1 - c)).val.length = 16 := by
      have htake : (vals.take 16).length = 16 := by simp; omega
      generalize p.w - 1 - c = s
      generalize hcur : vals.take 16 = cur at htake ⊢
      clear hcur
      induction s generalizing cur c with
      | zero => exact htake
      | succ s ihs =>
        simp only [BSlhDsa128.chain, Traced.val_bind]
        exact ihs (c + 1) _ (th_length ..)
    have hdrop := ih (vals.drop 16) (i + 1) (by simp; omega)
    rw [hc16, hdrop]; omega

/-- Work-buffer projections for the 2244-byte workspace (`[0..76]` = X, `[76..152]` = Y, `[152..2244]` = buf). -/
def workX (work : Array U8 2244#usize) : Bytes := (b_slh_dsa_128.toBytes work.val).take 76
def workY (work : Array U8 2244#usize) : Bytes := BSlhDsa128.slice (b_slh_dsa_128.toBytes work.val) 76 76
def workBuf (work : Array U8 2244#usize) : Bytes := (b_slh_dsa_128.toBytes work.val).drop 152

theorem workBuf_length (work : Array U8 2244#usize) : (workBuf work).length = 2092 := by
  simp [workBuf]

/-- The `k`-th 4-bit nibble of a 64-bit word, MSB first (`k = 0` is `w >>> 60`). -/
def nibble (w : U64) (k : Nat) : Nat := (w.val / 2 ^ (60 - 4 * k)) % 16

theorem nibble_zero (w : U64) : nibble w 0 = w.val / 2 ^ 60 := by
  have hw : w.val < 2 ^ 64 := by scalar_tac
  unfold nibble
  exact Nat.mod_eq_of_lt (by omega)

theorem nibble_shl4 (w w1 : U64) (hw1 : w1.val = (w.val * 16) % 2 ^ 64) (m : Nat) (hm : m < 15) :
    nibble w1 m = nibble w (m + 1) := by
  unfold nibble
  rw [hw1]
  have h1 : 60 - 4 * m = 4 + (60 - 4 * (m + 1)) := by omega
  have h2 : (64 : Nat) = (60 - 4 * m) + (4 * m + 4) := by omega
  set r := 60 - 4 * (m + 1)
  have hdiv : (w.val * 16) % 2 ^ 64 / 2 ^ (4 + r) = (w.val / 2 ^ r) % 2 ^ (4 * m + 4) := by
    have h64 : (2 : Nat) ^ 64 = 2 ^ (4 * m + 4) * 2 ^ (4 + r) := by rw [← Nat.pow_add]; congr 1; omega
    have hr : (2 : Nat) ^ (4 + r) = 16 * 2 ^ r := by rw [Nat.pow_add]
    rw [h64, Nat.mod_mul_left_div_self, hr, Nat.mul_comm w.val 16,
      Nat.mul_div_mul_left _ _ (by decide : 0 < 16)]
  rw [h1, hdiv]
  have hdvd : 16 ∣ 2 ^ (4 * m + 4) := by
    rw [show 4 * m + 4 = 4 + 4 * m by omega, Nat.pow_add]
    exact Nat.dvd_mul_right 16 _
  exact Nat.mod_mod_of_dvd _ hdvd

theorem nibble_word (d : Array U8 32#usize) (w : U64) (wordIdx : Nat) (hwi : wordIdx < 2)
    (hw : w.val = bitsAt (digest40 d) (64 * wordIdx) 64) (k : Nat) (hk : k < 16) :
    nibble w k = bitsAt (b_slh_dsa_128.toBytes d.val) ((16 * wordIdx + k) * 4) 4 := by
  unfold nibble
  have hwin := bitsAt_window (digest40 d) (64 * wordIdx) 64 (60 - 4 * k) 4 (by omega)
    (by simp [digest40]; omega)
  rw [← hw, show 64 * wordIdx + 64 - (60 - 4 * k) - 4 = (16 * wordIdx + k) * 4 by omega,
    show (2 : Nat) ^ 4 = 16 from rfl] at hwin
  rw [hwin]
  exact bitsAt_append_zeros (b_slh_dsa_128.toBytes d.val) 8 _ 4 (by simp; omega)

/-! ### 1. `chain_w16` -/

private theorem chain_w16_load_u [HashModel] (seed : Bytes) (j g : Nat) (i : U8)
    (u v : Array U8 76#usize) (src : Array U8 16#usize)
    (hu : wotsChainPre (b_slh_dsa_128.toBytes u.val) seed j g i.val)
    (hv : wotsChainPre (b_slh_dsa_128.toBytes v.val) seed j g i.val) :
    (do
      let (s4, back) ← lift (Array.to_slice_mut u)
      let s5 ← lift (Array.to_slice src)
      let i1 ← b_slh_dsa_128.hash.PREFIX
      let s6 ← b_slh_dsa_128.put s4 i1 s5 0#usize
      ok (back s6, v)) ⦃ (u', v') =>
        wotsChainPre (b_slh_dsa_128.toBytes u'.val) seed j g i.val ∧
        wotsChainPre (b_slh_dsa_128.toBytes v'.val) seed j g i.val ∧
        BSlhDsa128.slice (b_slh_dsa_128.toBytes u'.val) 28 16 = b_slh_dsa_128.toBytes src.val ⦄ := by
  step*
  apply spec_bind (put_toBytes s4 i1 s5 0#usize (by simp [s4_post, i1_post]) (by simp [s5_post]))
  intro s6 ⟨hs6, hs6l⟩
  simp only [spec_ok]
  have hu' : b_slh_dsa_128.toBytes (back s6).val =
      BSlhDsa128.Loop.put (b_slh_dsa_128.toBytes u.val) 28 (b_slh_dsa_128.toBytes src.val) 0 := by
    rw [back_post, from_slice_val _ _ (by rw [hs6l]; simp [s4_post]), hs6, s4_post, i1_post, s5_post,
      show src.to_slice.val = src.val by simp, show (0#usize).val = 0 from rfl]
  refine ⟨?_, hv, ?_⟩
  · rw [hu']; exact wotsChainPre_put28 (by simp) hu
  · rw [hu', slice_put28 (by simp) (by simp)]
    simp [BSlhDsa128.slice]

private theorem chain_w16_load_v [HashModel] (seed : Bytes) (j g : Nat) (i : U8)
    (u v : Array U8 76#usize) (src : Array U8 16#usize)
    (hu : wotsChainPre (b_slh_dsa_128.toBytes u.val) seed j g i.val)
    (hv : wotsChainPre (b_slh_dsa_128.toBytes v.val) seed j g i.val) :
    (do
      let (s4, back) ← lift (Array.to_slice_mut v)
      let s5 ← lift (Array.to_slice src)
      let i1 ← b_slh_dsa_128.hash.PREFIX
      let s6 ← b_slh_dsa_128.put s4 i1 s5 0#usize
      ok (u, back s6)) ⦃ (u', v') =>
        wotsChainPre (b_slh_dsa_128.toBytes u'.val) seed j g i.val ∧
        wotsChainPre (b_slh_dsa_128.toBytes v'.val) seed j g i.val ∧
        BSlhDsa128.slice (b_slh_dsa_128.toBytes v'.val) 28 16 = b_slh_dsa_128.toBytes src.val ⦄ := by
  step*
  apply spec_bind (put_toBytes s4 i1 s5 0#usize (by simp [s4_post, i1_post]) (by simp [s5_post]))
  intro s6 ⟨hs6, hs6l⟩
  simp only [spec_ok]
  have hv' : b_slh_dsa_128.toBytes (back s6).val =
      BSlhDsa128.Loop.put (b_slh_dsa_128.toBytes v.val) 28 (b_slh_dsa_128.toBytes src.val) 0 := by
    rw [back_post, from_slice_val _ _ (by rw [hs6l]; simp [s4_post]), hs6, s4_post, i1_post, s5_post,
      show src.to_slice.val = src.val by simp, show (0#usize).val = 0 from rfl]
  refine ⟨hu, ?_, ?_⟩
  · rw [hv']; exact wotsChainPre_put28 (by simp) hv
  · rw [hv', slice_put28 (by simp) (by simp)]
    simp [BSlhDsa128.slice]

/-- Generic odd-target branch (`k` odd, `c ≤ k`): runs `inner` (reaching even position `k - 1` in `u`) then
`chain_step u v (k - 1)`, or loads `src` into `v` when `c = k`. -/
private theorem chain_w16_ite_odd [HashModel] (seed : Bytes) (j g : Nat) (i : U8)
    (u v : Array U8 76#usize) (src : Array U8 16#usize) (c : U64)
    (k : U64) (p : U8) (hp : p.val + 1 = k.val) (hc : c.val ≤ k.val)
    (hu : wotsChainPre (b_slh_dsa_128.toBytes u.val) seed j g i.val)
    (hv : wotsChainPre (b_slh_dsa_128.toBytes v.val) seed j g i.val)
    (inner : Result (Array U8 76#usize × Array U8 76#usize))
    (hinner : c.val < k.val → inner ⦃ (u1, v1) =>
      wotsChainPre (b_slh_dsa_128.toBytes u1.val) seed j g i.val ∧
      wotsChainPre (b_slh_dsa_128.toBytes v1.val) seed j g i.val ∧
      BSlhDsa128.slice (b_slh_dsa_128.toBytes u1.val) 28 16 =
        (BSlhDsa128.chain seed j g i.val (b_slh_dsa_128.toBytes src.val) c.val (p.val - c.val)).val ⦄) :
    (if c < k then do
        let (u1, v1) ← inner
        b_slh_dsa_128.chain_step u1 v1 p
      else do
        let (s4, back) ← lift (Array.to_slice_mut v)
        let s5 ← lift (Array.to_slice src)
        let i1 ← b_slh_dsa_128.hash.PREFIX
        let s6 ← b_slh_dsa_128.put s4 i1 s5 0#usize
        ok (u, back s6)) ⦃ (u', v') =>
      wotsChainPre (b_slh_dsa_128.toBytes u'.val) seed j g i.val ∧
      wotsChainPre (b_slh_dsa_128.toBytes v'.val) seed j g i.val ∧
      BSlhDsa128.slice (b_slh_dsa_128.toBytes v'.val) 28 16 =
        (BSlhDsa128.chain seed j g i.val (b_slh_dsa_128.toBytes src.val) c.val (k.val - c.val)).val ⦄ := by
  split
  · rename_i hlt
    have hlt' : c.val < k.val := by scalar_tac
    apply spec_bind (hinner hlt')
    rintro ⟨u1, v1⟩ ⟨hu1, hv1, hval⟩
    apply spec_mono (chain_step_th seed j g i.val u1 v1 p hu1 hv1)
    rintro ⟨u2, v2⟩ ⟨hu2, hv2, hstep⟩
    refine ⟨hu2, hv2, ?_⟩
    rw [hstep, hval, show k.val - c.val = (p.val - c.val) + 1 by omega, chain_succ_right,
      show c.val + (p.val - c.val) = p.val by omega]
  · rename_i hge
    have heq : c.val = k.val := by scalar_tac
    apply spec_mono (chain_w16_load_v seed j g i u v src hu hv)
    rintro ⟨u', v'⟩ ⟨hu', hv', hval⟩
    rw [heq, Nat.sub_self, chain_val_zero]
    exact ⟨hu', hv', hval⟩

/-- Generic even-target branch (`k` even, `c ≤ k`): runs `inner` (reaching odd position `k - 1` in `v`) then
`chain_step v u (k - 1)`, or loads `src` into `u` when `c = k`. -/
private theorem chain_w16_ite_even [HashModel] (seed : Bytes) (j g : Nat) (i : U8)
    (u v : Array U8 76#usize) (src : Array U8 16#usize) (c : U64)
    (k : U64) (p : U8) (hp : p.val + 1 = k.val) (hc : c.val ≤ k.val)
    (hu : wotsChainPre (b_slh_dsa_128.toBytes u.val) seed j g i.val)
    (hv : wotsChainPre (b_slh_dsa_128.toBytes v.val) seed j g i.val)
    (inner : Result (Array U8 76#usize × Array U8 76#usize))
    (hinner : c.val < k.val → inner ⦃ (u1, v1) =>
      wotsChainPre (b_slh_dsa_128.toBytes u1.val) seed j g i.val ∧
      wotsChainPre (b_slh_dsa_128.toBytes v1.val) seed j g i.val ∧
      BSlhDsa128.slice (b_slh_dsa_128.toBytes v1.val) 28 16 =
        (BSlhDsa128.chain seed j g i.val (b_slh_dsa_128.toBytes src.val) c.val (p.val - c.val)).val ⦄) :
    (if c < k then do
        let (u1, v1) ← inner
        let (v2, u2) ← b_slh_dsa_128.chain_step v1 u1 p
        ok (u2, v2)
      else do
        let (s4, back) ← lift (Array.to_slice_mut u)
        let s5 ← lift (Array.to_slice src)
        let i1 ← b_slh_dsa_128.hash.PREFIX
        let s6 ← b_slh_dsa_128.put s4 i1 s5 0#usize
        ok (back s6, v)) ⦃ (u', v') =>
      wotsChainPre (b_slh_dsa_128.toBytes u'.val) seed j g i.val ∧
      wotsChainPre (b_slh_dsa_128.toBytes v'.val) seed j g i.val ∧
      BSlhDsa128.slice (b_slh_dsa_128.toBytes u'.val) 28 16 =
        (BSlhDsa128.chain seed j g i.val (b_slh_dsa_128.toBytes src.val) c.val (k.val - c.val)).val ⦄ := by
  split
  · rename_i hlt
    have hlt' : c.val < k.val := by scalar_tac
    apply spec_bind (hinner hlt')
    rintro ⟨u1, v1⟩ ⟨hu1, hv1, hval⟩
    apply spec_bind (chain_step_th seed j g i.val v1 u1 p hv1 hu1)
    rintro ⟨v2, u2⟩ ⟨hv2, hu2, hstep⟩
    change ok (u2, v2) ⦃ _ => _ ⦄
    rw [spec_ok]
    refine ⟨hu2, hv2, ?_⟩
    rw [hstep, hval, show k.val - c.val = (p.val - c.val) + 1 by omega, chain_succ_right,
      show c.val + (p.val - c.val) = p.val by omega]
  · rename_i hge
    have heq : c.val = k.val := by scalar_tac
    apply spec_mono (chain_w16_load_u seed j g i u v src hu hv)
    rintro ⟨u', v'⟩ ⟨hu', hv', hval⟩
    rw [heq, Nat.sub_self, chain_val_zero]
    exact ⟨hu', hv', hval⟩

/-- `chain_w16` never panics for `c < 15`, preserves the first 23 bytes and zeros at offsets 24–26
in both halves of `uv`, and writes `(BSlhDsa128.chain seed j g i src c (15 - c)).val` into `dst[0..16]`. -/
theorem chain_w16_spec [HashModel] (seed : Bytes) (j g : Nat) (hseed : seed.length = 16)
    (uv : Array U8 152#usize) (src : Array U8 16#usize) (dst : Array U8 32#usize) (i : U8) (c : U64)
    (hc : c.val < 15) (hx : wotsHalfPre (halfX uv) seed j g) (hy : wotsHalfPre (halfY uv) seed j g) :
    b_slh_dsa_128.chain_w16 uv src dst i c ⦃ (uv1, dst1) =>
      wotsHalfPre (halfX uv1) seed j g ∧
      wotsHalfPre (halfY uv1) seed j g ∧
      (b_slh_dsa_128.toBytes dst1.val).take 16 =
        (BSlhDsa128.chain seed j g i.val (b_slh_dsa_128.toBytes src.val) c.val (15 - c.val)).val ⦄ := by
  unfold b_slh_dsa_128.chain_w16
  apply spec_bind (halves_spec uv)
  rintro ⟨⟨u, v⟩, halves_back⟩ ⟨hu_raw, hv_raw, hback⟩
  have hu_pre : wotsHalfPre (b_slh_dsa_128.toBytes u.val) seed j g := by rw [hu_raw]; exact hx
  have hv_pre : wotsHalfPre (b_slh_dsa_128.toBytes v.val) seed j g := by rw [hv_raw]; exact hy
  step as ⟨s, to_slice_mut_back, hs_raw, hback_s⟩
  have hslen : s.length = 76 := by change s.val.length = 76; rw [hs_raw]; simp
  apply spec_bind (set_b7_toBytes s i (by omega))
  intro s1 ⟨hs1, hs1l⟩
  have hu0 : wotsChainPre (b_slh_dsa_128.toBytes (to_slice_mut_back s1).val) seed j g i.val := by
    rw [hback_s, from_slice_val _ _ (by rw [hs1l, hslen]; rfl), hs1, hs_raw]
    exact wotsChainPre_setB7 (by simp) hu_pre
  refine spec_bind (Pₘ := fun (u1, v1) =>
    wotsChainPre (b_slh_dsa_128.toBytes u1.val) seed j g i.val ∧
    wotsHalfPre (b_slh_dsa_128.toBytes v1.val) seed j g ∧
    BSlhDsa128.slice (b_slh_dsa_128.toBytes u1.val) 28 16 =
      (BSlhDsa128.chain seed j g i.val (b_slh_dsa_128.toBytes src.val) c.val (14 - c.val)).val) ?_ ?_
  · by_cases hlt14 : c < 14#u64
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt14)]
      have hc13 : c.val ≤ 13 := by scalar_tac
      step as ⟨s2, to_slice_mut_back1, hs2_raw, hback_s1⟩
      have hs2len : s2.length = 76 := by change s2.val.length = 76; rw [hs2_raw]; simp
      apply spec_bind (set_b7_toBytes s2 i (by omega))
      intro s3 ⟨hs3, hs3l⟩
      have hv0 : wotsChainPre (b_slh_dsa_128.toBytes (to_slice_mut_back1 s3).val) seed j g i.val := by
        rw [hback_s1, from_slice_val _ _ (by rw [hs3l, hs2len]; rfl), hs3, hs2_raw]
        exact wotsChainPre_setB7 (by simp) hv_pre
      set u0 := to_slice_mut_back s1
      set v0 := to_slice_mut_back1 s3
      refine spec_bind (Pₘ := fun (u2, v2) =>
          wotsChainPre (b_slh_dsa_128.toBytes u2.val) seed j g i.val ∧
          wotsChainPre (b_slh_dsa_128.toBytes v2.val) seed j g i.val ∧
          BSlhDsa128.slice (b_slh_dsa_128.toBytes v2.val) 28 16 =
            (BSlhDsa128.chain seed j g i.val (b_slh_dsa_128.toBytes src.val) c.val (13 - c.val)).val) ?_ ?_
      · apply chain_w16_ite_odd seed j g i u0 v0 src c 13#u64 12#u8 rfl (by scalar_tac) hu0 hv0; intro hc12
        apply chain_w16_ite_even seed j g i u0 v0 src c 12#u64 11#u8 rfl (by scalar_tac) hu0 hv0; intro hc11
        apply chain_w16_ite_odd seed j g i u0 v0 src c 11#u64 10#u8 rfl (by scalar_tac) hu0 hv0; intro hc10
        apply chain_w16_ite_even seed j g i u0 v0 src c 10#u64 9#u8 rfl (by scalar_tac) hu0 hv0; intro hc9
        apply chain_w16_ite_odd seed j g i u0 v0 src c 9#u64 8#u8 rfl (by scalar_tac) hu0 hv0; intro hc8
        apply chain_w16_ite_even seed j g i u0 v0 src c 8#u64 7#u8 rfl (by scalar_tac) hu0 hv0; intro hc7
        apply chain_w16_ite_odd seed j g i u0 v0 src c 7#u64 6#u8 rfl (by scalar_tac) hu0 hv0; intro hc6
        apply chain_w16_ite_even seed j g i u0 v0 src c 6#u64 5#u8 rfl (by scalar_tac) hu0 hv0; intro hc5
        apply chain_w16_ite_odd seed j g i u0 v0 src c 5#u64 4#u8 rfl (by scalar_tac) hu0 hv0; intro hc4
        apply chain_w16_ite_even seed j g i u0 v0 src c 4#u64 3#u8 rfl (by scalar_tac) hu0 hv0; intro hc3
        apply chain_w16_ite_odd seed j g i u0 v0 src c 3#u64 2#u8 rfl (by scalar_tac) hu0 hv0; intro hc2
        apply chain_w16_ite_even seed j g i u0 v0 src c 2#u64 1#u8 rfl (by scalar_tac) hu0 hv0; intro hc1
        split
        · rename_i hc0
          have hc0' : c.val = 0 := by scalar_tac
          step as ⟨s4, to_slice_mut_back2, s4_post, to_slice_mut_back2_post⟩
          step as ⟨s5, s5_post⟩
          step as ⟨i1, i1_post⟩
          have hs4l : s4.length = 76 := by change s4.val.length = 76; rw [s4_post]; simp
          have hs5l : s5.length = 16 := by change s5.val.length = 16; rw [s5_post]; simp
          apply spec_bind (put_toBytes s4 i1 s5 0#usize (by rw [i1_post, hs4l]; decide) (by rw [hs5l]; decide))
          intro s6 ⟨hs6, hs6l⟩
          have hu16 : b_slh_dsa_128.toBytes (to_slice_mut_back2 s6).val =
              BSlhDsa128.Loop.put (b_slh_dsa_128.toBytes u0.val) 28 (b_slh_dsa_128.toBytes src.val) 0 := by
            rw [to_slice_mut_back2_post, from_slice_val _ _ (by rw [hs6l, hs4l]; rfl), hs6, s4_post,
              i1_post, s5_post, show src.to_slice.val = src.val by simp, show (0#usize).val = 0 from rfl]
          have hu16_pre : wotsChainPre (b_slh_dsa_128.toBytes (to_slice_mut_back2 s6).val) seed j g i.val := by
            rw [hu16]; exact wotsChainPre_put28 (by simp) hu0
          apply spec_mono (chain_step_th seed j g i.val (to_slice_mut_back2 s6) v0 0#u8 hu16_pre hv0)
          rintro ⟨u', v'⟩ ⟨hu', hv', hstep⟩
          refine ⟨hu', hv', ?_⟩
          rw [hstep, hu16, slice_put28 (by simp) (by simp), hc0', show (1#u8).val - 0 = 1 from rfl]
          simp [BSlhDsa128.chain, Traced.val_bind, Traced.val_pure, BSlhDsa128.slice, List.take_of_length_le]
        · rename_i hc1_ge
          have hc1' : c.val = 1 := by scalar_tac
          apply spec_mono (chain_w16_load_v seed j g i u0 v0 src hu0 hv0)
          rintro ⟨u', v'⟩ ⟨hu', hv', hval⟩
          exact ⟨hu', hv', by rw [hc1', show (1#u8).val - 1 = 0 from rfl, chain_val_zero]; exact hval⟩
      · rintro ⟨u2, v2⟩ ⟨hu2, hv2, hval⟩
        apply spec_bind (chain_step_th seed j g i.val v2 u2 13#u8 hv2 hu2)
        rintro ⟨v3, u3⟩ ⟨hv3, hu3, hstep⟩
        change ok (u3, v3) ⦃ _ => _ ⦄
        rw [spec_ok]
        refine ⟨hu3, wotsHalfPre_of_chainPre hseed hv3, ?_⟩
        rw [hstep, hval, show 14 - c.val = (13 - c.val) + 1 by omega, chain_succ_right,
          show c.val + (13 - c.val) = 13 by omega]
        rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt14)]
      have hc14 : c.val = 14 := by scalar_tac
      step as ⟨s2, to_slice_mut_back1, s2_post, to_slice_mut_back1_post⟩
      step as ⟨s3, s3_post⟩
      step as ⟨i1, i1_post⟩
      have hs2l : s2.length = 76 := by change s2.val.length = 76; rw [s2_post]; simp
      have hs3l : s3.length = 16 := by change s3.val.length = 16; rw [s3_post]; simp
      apply spec_bind (put_toBytes s2 i1 s3 0#usize (by rw [i1_post, hs2l]; decide) (by rw [hs3l]; decide))
      intro s4 ⟨hs4, hs4l⟩
      change ok (to_slice_mut_back1 s4, v) ⦃ _ => _ ⦄
      rw [spec_ok]
      have hu3 : b_slh_dsa_128.toBytes (to_slice_mut_back1 s4).val =
          BSlhDsa128.Loop.put (b_slh_dsa_128.toBytes (to_slice_mut_back s1).val) 28 (b_slh_dsa_128.toBytes src.val) 0 := by
        rw [to_slice_mut_back1_post, from_slice_val _ _ (by rw [hs4l, hs2l]; rfl), hs4, s2_post,
          i1_post, s3_post, show src.to_slice.val = src.val by simp, show (0#usize).val = 0 from rfl]
      refine ⟨?_, hv_pre, ?_⟩
      · rw [hu3]; exact wotsChainPre_put28 (by simp) hu0
      · rw [hu3, slice_put28 (by simp) (by simp), hc14, Nat.sub_self, chain_val_zero]
        simp [BSlhDsa128.slice]
  · rintro ⟨u1, v1⟩ ⟨hu1, hv1, hval⟩
    rw [hN_eq]
    step as ⟨i1, i1_post⟩
    step as ⟨i2, i2_post⟩
    step as ⟨u2, u2_post⟩
    step as ⟨i3, i3_post⟩
    step as ⟨s2, s2_post, _⟩
    step as ⟨s3, s3_post⟩
    step as ⟨s4, to_slice_mut_back1, s4_post, hback_dst⟩
    have hs4len : s4.length = 32 := by change s4.val.length = 32; rw [s4_post]; simp
    apply spec_bind (sha256_to_toBytes s3 s4 0#usize (by change 0 + 32 ≤ s4.length; omega))
    intro s5 ⟨hs5, hs5l⟩
    change ok (halves_back (u2, v1), to_slice_mut_back1 s5) ⦃ _ => _ ⦄
    rw [spec_ok]
    have hu2 : b_slh_dsa_128.toBytes u2.val = BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes u1.val) 27 (be 14 1) := by
      have hset : b_slh_dsa_128.toBytes u2.val =
          (b_slh_dsa_128.toBytes u1.val).set 27 (UInt8.ofBitVec (14#u8).bv) := by
        rw [u2_post, Array.set_val_eq, i2_post, i1_post]; simp [b_slh_dsa_128.toBytes, List.map_set]
      have hp1 : [UInt8.ofBitVec (14#u8).bv] = be 14 1 := toBytes_one 14#u8
      have hl : (b_slh_dsa_128.toBytes u1.val).length = 76 := by simp
      rw [hset, BSlhDsa128.Loop.writeAt, be_length, ← hp1]
      have hdrop : (b_slh_dsa_128.toBytes u1.val).drop 27 =
          (b_slh_dsa_128.toBytes u1.val)[27]'(by omega) :: (b_slh_dsa_128.toBytes u1.val).drop 28 :=
        List.drop_eq_getElem_cons (by omega)
      conv_lhs => rw [← List.take_append_drop 27 (b_slh_dsa_128.toBytes u1.val)]
      rw [hdrop, List.set_append_right _ _ (by simp [hl]), List.length_take_of_le (by omega),
        Nat.sub_self, List.set_cons_zero, List.append_assoc, List.singleton_append]
    have hlu : (b_slh_dsa_128.toBytes u1.val).length = 76 := by simp
    have hu2_pre : wotsChainPre (b_slh_dsa_128.toBytes u2.val) seed j g i.val := by
      unfold wotsChainPre; rw [hu2, BSlhDsa128.Loop.take_writeAt _ _ _ _ (Nat.le_refl _) (by omega)]; exact hu1
    have hbe4 : be 0 3 ++ be 14 1 = be 14 4 := by decide
    have hu2_28 : (b_slh_dsa_128.toBytes u2.val).take 28 = BSlhDsa128.Loop.chainPre seed j g i.val ++ be 14 4 := by
      have h28 := BSlhDsa128.Loop.take_writeAt_end (b_slh_dsa_128.toBytes u1.val) (be 14 1) 27 (by omega)
      rw [be_length] at h28; rw [hu2, h28, hu1, List.append_assoc, hbe4]
    have hu2_44 : (b_slh_dsa_128.toBytes u2.val).take 44 =
        tweakInput seed (.wotsHash j g i.val 14) (BSlhDsa128.slice (b_slh_dsa_128.toBytes u1.val) 28 16) := by
      rw [show (44 : Nat) = 28 + 16 from rfl, BSlhDsa128.Loop.take_add_slice, hu2_28, hu2,
        BSlhDsa128.Loop.slice_writeAt_after _ _ _ _ _ (by rw [be_length]) (by omega), BSlhDsa128.Loop.chainPre_input]
    have hs3 : b_slh_dsa_128.toBytes (s3.val.flatMap Slice.val) = (b_slh_dsa_128.toBytes u2.val).take 44 := by
      rw [s3_post]
      have hmk : (Array.make 1#usize [s2]).to_slice.val = [s2] := by simp
      have hs2 : b_slh_dsa_128.toBytes s2.val = (b_slh_dsa_128.toBytes u2.val).take 44 := by
        rw [s2_post, list_slice_eq, i3_post, i1_post, toBytes_slice]; simp [BSlhDsa128.slice]
      rw [hmk, flatMap_slice1, hs2]
    have hu2l : u2.val.length = 76 := by simp
    have hX : halfX (halves_back (u2, v1)) = b_slh_dsa_128.toBytes u2.val := by
      simp only [halfX, hback, List.take_left' hu2l]
    have hY : halfY (halves_back (u2, v1)) = b_slh_dsa_128.toBytes v1.val := by
      simp only [halfY, hback, List.drop_left' hu2l]
    refine ⟨?_, ?_, ?_⟩
    · rw [hX]; exact wotsHalfPre_of_chainPre hseed hu2_pre
    · rw [hY]; exact hv1
    · rw [hback_dst, from_slice_val _ _ (by rw [hs5l, hs4len]; rfl), hs5, hs3, hu2_44, hval,
        show (0#usize).val = 0 from rfl, BSlhDsa128.Loop.writeAt, List.take_zero, List.nil_append,
        List.take_append_of_le_length (by simp),
        show 15 - c.val = (14 - c.val) + 1 by omega, chain_succ_right,
        show c.val + (14 - c.val) = 14 by omega]
      rfl

/-! ### 2. `chain_into_loop` and `chain_into` -/

/-- `chain_into_loop` walks `p` up to `last` (alternating `u`/`v`), computing `last - p` steps of `BSlhDsa128.chain`. -/
theorem chain_into_loop_spec [HashModel] (seed : Bytes) (j g i : Nat) (x : Bytes) (c : Nat)
    (last : U64) (u v : Array U8 76#usize) (p : U64)
    (hlast : last.val < 256) (hlast_even : last.val % 2 = 0)
    (hcp : c ≤ p.val) (hpl : p.val ≤ last.val)
    (hu : wotsChainPre (b_slh_dsa_128.toBytes u.val) seed j g i)
    (hv : wotsChainPre (b_slh_dsa_128.toBytes v.val) seed j g i)
    (hcur : BSlhDsa128.slice (b_slh_dsa_128.toBytes (if p.val % 2 = 0 then u.val else v.val)) 28 16 =
      (BSlhDsa128.chain seed j g i x c (p.val - c)).val) :
    b_slh_dsa_128.chain_into_loop last u v p ⦃ (u', v') =>
      wotsChainPre (b_slh_dsa_128.toBytes u'.val) seed j g i ∧
      wotsChainPre (b_slh_dsa_128.toBytes v'.val) seed j g i ∧
      BSlhDsa128.slice (b_slh_dsa_128.toBytes u'.val) 28 16 =
        (BSlhDsa128.chain seed j g i x c (last.val - c)).val ⦄ := by
  unfold b_slh_dsa_128.chain_into_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, p') => last.val - p'.val)
    (inv := fun (u1, v1, p1) =>
      c ≤ p1.val ∧ p1.val ≤ last.val ∧
      wotsChainPre (b_slh_dsa_128.toBytes u1.val) seed j g i ∧
      wotsChainPre (b_slh_dsa_128.toBytes v1.val) seed j g i ∧
      BSlhDsa128.slice (b_slh_dsa_128.toBytes (if p1.val % 2 = 0 then u1.val else v1.val)) 28 16 =
        (BSlhDsa128.chain seed j g i x c (p1.val - c)).val)
  · rintro ⟨u1, v1, p1⟩ ⟨hcp1, hp1l, hu1, hv1, hcur1⟩
    dsimp only
    unfold b_slh_dsa_128.chain_into_loop.body
    split
    · rename_i hlt
      have hp1_lt : p1.val < last.val := by scalar_tac
      have hp1_cast : (UScalar.cast .U8 p1).val = p1.val := by
        rw [UScalar.cast_val_eq, UScalarTy.U8_numBits_eq, Nat.mod_eq_of_lt (by omega)]
      step as ⟨im, im_post⟩
      refine spec_bind (Pₘ := fun (u2, v2) =>
        wotsChainPre (b_slh_dsa_128.toBytes u2.val) seed j g i ∧
        wotsChainPre (b_slh_dsa_128.toBytes v2.val) seed j g i ∧
        BSlhDsa128.slice (b_slh_dsa_128.toBytes (if (p1.val + 1) % 2 = 0 then u2.val else v2.val)) 28 16 =
          (BSlhDsa128.chain seed j g i x c (p1.val + 1 - c)).val) ?_ ?_
      · split
        · rename_i hev
          have hp_ev : p1.val % 2 = 0 := by scalar_tac
          have hp1_odd : ¬ (p1.val + 1) % 2 = 0 := by omega
          simp only [hp_ev, ↓reduceIte] at hcur1
          step as ⟨i1, i1_post⟩
          apply spec_mono (chain_step_th seed j g i u1 v1 i1 hu1 hv1)
          rintro ⟨u2, v2⟩ ⟨hu2, hv2, hstep⟩
          refine ⟨hu2, hv2, ?_⟩
          simp only [hp1_odd, ↓reduceIte]
          rw [hstep, hcur1, i1_post, hp1_cast,
            show p1.val + 1 - c = (p1.val - c) + 1 by omega, chain_succ_right,
            show c + (p1.val - c) = p1.val by omega]
        · rename_i hodd
          have hp_odd : ¬ p1.val % 2 = 0 := by scalar_tac
          have hp1_ev : (p1.val + 1) % 2 = 0 := by omega
          simp only [hp_odd, ↓reduceIte] at hcur1
          step as ⟨i1, i1_post⟩
          apply spec_bind (chain_step_th seed j g i v1 u1 i1 hv1 hu1)
          rintro ⟨v2, u2⟩ ⟨hv2, hu2, hstep⟩
          change ok (u2, v2) ⦃ _ => _ ⦄
          rw [spec_ok]
          refine ⟨hu2, hv2, ?_⟩
          simp only [hp1_ev, ↓reduceIte]
          rw [hstep, hcur1, i1_post, hp1_cast,
            show p1.val + 1 - c = (p1.val - c) + 1 by omega, chain_succ_right,
            show c + (p1.val - c) = p1.val by omega]
      · rintro ⟨u2, v2⟩ ⟨hu2, hv2, hcur2⟩
        step as ⟨p2, hp2⟩
        refine ⟨by omega, by omega, hu2, hv2, ?_, by omega⟩
        simpa [hp2] using hcur2
    · rename_i hge
      simp only [spec_ok]
      have hpeq : p1.val = last.val := by scalar_tac
      rw [hpeq] at hcur1
      simp only [hlast_even, ↓reduceIte] at hcur1
      exact ⟨hu1, hv1, hcur1⟩
  · exact ⟨hcp, hpl, hu, hv, hcur⟩

/-- `chain_into` never panics for any valid WOTS chain (`c ≤ w1`, odd `w1 < 256`, `i < 256`), preserves
the first 23 bytes and zeros at offsets 24–26 in both halves of `uv` and the prefix `dst[0..do_off]`,
and writes `(BSlhDsa128.chain seed j g i src[so..so+16] c (w1 - c)).val` into `dst[do_off..do_off+16]`. -/
theorem chain_into_spec [HashModel] (seed : Bytes) (j g : Nat) (hseed : seed.length = 16)
    (uv : Array U8 152#usize) (src : Slice U8) (so i : Usize) (c w1 : U64)
    (dst : Slice U8) (do_off : Usize)
    (hso : so.val + 16 ≤ src.length) (hdo : do_off.val + 32 ≤ dst.length)
    (hi : i.val < 256) (hc : c.val ≤ w1.val) (hw1_pos : 1 ≤ w1.val)
    (hw1_lt : w1.val < 256) (hw1_odd : w1.val % 2 = 1)
    (hx : wotsHalfPre (halfX uv) seed j g) (hy : wotsHalfPre (halfY uv) seed j g) :
    b_slh_dsa_128.chain_into uv src so i c w1 dst do_off ⦃ (uv1, dst1) =>
      wotsHalfPre (halfX uv1) seed j g ∧
      wotsHalfPre (halfY uv1) seed j g ∧
      dst1.length = dst.length ∧
      (b_slh_dsa_128.toBytes dst1.val).take do_off.val = (b_slh_dsa_128.toBytes dst.val).take do_off.val ∧
      BSlhDsa128.slice (b_slh_dsa_128.toBytes dst1.val) do_off.val 16 =
        (BSlhDsa128.chain seed j g i.val (BSlhDsa128.slice (b_slh_dsa_128.toBytes src.val) so.val 16) c.val (w1.val - c.val)).val ⦄ := by
  unfold b_slh_dsa_128.chain_into
  have hmaxs : src.length ≤ Usize.max := src.property
  have hmaxd : dst.length ≤ Usize.max := dst.property
  have hi_cast : (UScalar.cast .U8 i).val = i.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U8_numBits_eq, Nat.mod_eq_of_lt (by omega)]
  have hdst_toBytes : (b_slh_dsa_128.toBytes dst.val).length = dst.length := b_slh_dsa_128.toBytes_length _
  rw [hN_eq]
  split
  · rename_i hcw
    have hcw' : c.val = w1.val := by rw [hcw]
    apply spec_bind (put_toBytes dst do_off src so (by omega) hso)
    intro dst1 ⟨hdst1, hlen⟩
    simp only [spec_ok]
    refine ⟨hx, hy, hlen, ?_, ?_⟩
    · rw [hdst1, BSlhDsa128.Loop.put, BSlhDsa128.Loop.take_writeAt _ _ _ _ (Nat.le_refl _) (by omega)]
    · have hs16 := slice_toBytes_len src so.val 16 hso
      rw [hdst1, BSlhDsa128.Loop.put, BSlhDsa128.Loop.slice_writeAt _ _ _ _ (by omega) (by omega),
        List.take_of_length_le hs16.le, hcw', Nat.sub_self, chain_val_zero]
  · rename_i hne
    have hclt : c.val < w1.val := by scalar_tac
    split
    · rename_i hw15
      have hw15' : w1.val = 15 := by rw [hw15]; rfl
      step as ⟨i1, i1_post⟩
      step as ⟨s, s_post, s_len⟩
      step as ⟨r, r_post⟩
      step as ⟨a, a_post⟩
      step as ⟨i2, i2_post⟩
      step as ⟨s1, index_mut_back, s1_post, s1_len, s1_post2⟩
      step as ⟨r1, try_from_back, r1_post, try_from_back_post⟩
      step as ⟨a1, unwrap_back, a1_post, unwrap_back_post⟩
      step as ⟨i3, i3_post⟩
      apply spec_bind (chain_w16_spec seed j g hseed uv a a1 i3 c (by omega) hx hy)
      rintro ⟨uv1, a2⟩ ⟨hx1, hy1, ha2⟩
      change ok (uv1, index_mut_back (try_from_back (unwrap_back a2))) ⦃ _ => _ ⦄
      rw [spec_ok]
      have ha_val : a.val = s.val := by
        have : r = core.result.Result.Ok a := a_post
        rw [r_post] at this
        have hae := core.result.Result.Ok.inj this.symm
        rw [hae]; simp
      have hsrc : b_slh_dsa_128.toBytes a.val = BSlhDsa128.slice (b_slh_dsa_128.toBytes src.val) so.val 16 := by
        rw [ha_val, s_post, list_slice_eq, i1_post, toBytes_slice]; simp [BSlhDsa128.slice]
      have ha2_len : a2.val.length = 32 := by simp
      have hdst1 : b_slh_dsa_128.toBytes (index_mut_back (try_from_back (unwrap_back a2))).val =
          BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes dst.val) do_off.val (b_slh_dsa_128.toBytes a2.val) := by
        rw [s1_post2, unwrap_back_post, try_from_back_post, Slice.setSlice!_val,
          toBytes_setSlice! _ _ _ (by change do_off.val + a2.val.length ≤ dst.length; omega)]
      have hdst1_len : (index_mut_back (try_from_back (unwrap_back a2))).length = dst.length := by
        change (index_mut_back (try_from_back (unwrap_back a2))).val.length = dst.length
        rw [s1_post2, unwrap_back_post, try_from_back_post, Slice.setSlice!_val, List.length_setSlice!]
      refine ⟨hx1, hy1, hdst1_len, ?_, ?_⟩
      · rw [hdst1, BSlhDsa128.Loop.take_writeAt _ _ _ _ (Nat.le_refl _) (by omega)]
      · rw [hdst1, BSlhDsa128.Loop.slice_writeAt _ _ _ _ (by simp) (by omega), ha2, hsrc, i3_post,
          hi_cast, hw15']
    · rename_i hnw15
      step as ⟨last, hlast⟩
      have hlast_lt : last.val < 256 := by omega
      have hlast_even : last.val % 2 = 0 := by omega
      have hlast_cast : (UScalar.cast .U8 last).val = last.val := by
        rw [UScalar.cast_val_eq, UScalarTy.U8_numBits_eq, Nat.mod_eq_of_lt (by omega)]
      apply spec_bind (halves_spec uv)
      rintro ⟨⟨u, v⟩, halves_back⟩ ⟨hu_raw, hv_raw, hback⟩
      have hu_pre : wotsHalfPre (b_slh_dsa_128.toBytes u.val) seed j g := by rw [hu_raw]; exact hx
      have hv_pre : wotsHalfPre (b_slh_dsa_128.toBytes v.val) seed j g := by rw [hv_raw]; exact hy
      step as ⟨s, to_slice_mut_back, s_post, hback_u⟩
      have hslen : s.length = 76 := by change s.val.length = 76; rw [s_post]; simp
      step as ⟨i1, i1_post⟩
      apply spec_bind (set_b7_toBytes s i1 (by omega))
      intro s1 ⟨hs1, hs1l⟩
      step as ⟨s2, to_slice_mut_back1, s2_post, hback_v⟩
      have hs2len : s2.length = 76 := by change s2.val.length = 76; rw [s2_post]; simp
      step as ⟨i2, i2_post⟩
      apply spec_bind (set_b7_toBytes s2 i2 (by omega))
      intro s3 ⟨hs3, hs3l⟩
      have hu0 : wotsChainPre (b_slh_dsa_128.toBytes (to_slice_mut_back s1).val) seed j g i.val := by
        rw [hback_u, from_slice_val _ _ (by rw [hs1l, hslen]; rfl), hs1, s_post, i1_post, hi_cast]
        exact wotsChainPre_setB7 (by simp) hu_pre
      have hv0 : wotsChainPre (b_slh_dsa_128.toBytes (to_slice_mut_back1 s3).val) seed j g i.val := by
        rw [hback_v, from_slice_val _ _ (by rw [hs3l, hs2len]; rfl), hs3, s2_post, i2_post, hi_cast]
        exact wotsChainPre_setB7 (by simp) hv_pre
      step as ⟨i3, i3_post⟩
      refine spec_bind (Pₘ := fun (u1, v1) =>
        wotsChainPre (b_slh_dsa_128.toBytes u1.val) seed j g i.val ∧
        wotsChainPre (b_slh_dsa_128.toBytes v1.val) seed j g i.val ∧
        BSlhDsa128.slice (b_slh_dsa_128.toBytes (if c.val % 2 = 0 then u1.val else v1.val)) 28 16 =
          BSlhDsa128.slice (b_slh_dsa_128.toBytes src.val) so.val 16) ?_ ?_
      · split
        · rename_i hev
          have hc_ev : c.val % 2 = 0 := by scalar_tac
          step as ⟨s4, to_slice_mut_back2, s4_post, to_slice_mut_back2_post⟩
          step as ⟨i4, i4_post⟩
          have hs4l : s4.length = 76 := by change s4.val.length = 76; rw [s4_post]; simp
          apply spec_bind (put_toBytes s4 i4 src so (by rw [i4_post, hs4l]; decide) hso)
          intro s5 ⟨hs5, hs5l⟩
          change ok (to_slice_mut_back2 s5, to_slice_mut_back1 s3) ⦃ _ => _ ⦄
          rw [spec_ok]
          have hu3 : b_slh_dsa_128.toBytes (to_slice_mut_back2 s5).val =
              BSlhDsa128.Loop.put (b_slh_dsa_128.toBytes (to_slice_mut_back s1).val) 28 (b_slh_dsa_128.toBytes src.val) so.val := by
            rw [to_slice_mut_back2_post, from_slice_val _ _ (by rw [hs5l, hs4l]; rfl), hs5, s4_post, i4_post]
          refine ⟨?_, hv0, ?_⟩
          · rw [hu3]; exact wotsChainPre_put28 (by simp) hu0
          · simp only [hc_ev, ↓reduceIte]
            rw [hu3, slice_put28 (by simp) (by rw [b_slh_dsa_128.toBytes_length]; exact hso)]
        · rename_i hodd
          have hc_odd : ¬ c.val % 2 = 0 := by scalar_tac
          step as ⟨s4, to_slice_mut_back2, s4_post, to_slice_mut_back2_post⟩
          step as ⟨i4, i4_post⟩
          have hs4l : s4.length = 76 := by change s4.val.length = 76; rw [s4_post]; simp
          apply spec_bind (put_toBytes s4 i4 src so (by rw [i4_post, hs4l]; decide) hso)
          intro s5 ⟨hs5, hs5l⟩
          change ok (to_slice_mut_back s1, to_slice_mut_back2 s5) ⦃ _ => _ ⦄
          rw [spec_ok]
          have hv3 : b_slh_dsa_128.toBytes (to_slice_mut_back2 s5).val =
              BSlhDsa128.Loop.put (b_slh_dsa_128.toBytes (to_slice_mut_back1 s3).val) 28 (b_slh_dsa_128.toBytes src.val) so.val := by
            rw [to_slice_mut_back2_post, from_slice_val _ _ (by rw [hs5l, hs4l]; rfl), hs5, s4_post, i4_post]
          refine ⟨hu0, ?_, ?_⟩
          · rw [hv3]; exact wotsChainPre_put28 (by simp) hv0
          · simp only [hc_odd, ↓reduceIte]
            rw [hv3, slice_put28 (by simp) (by rw [b_slh_dsa_128.toBytes_length]; exact hso)]
      · rintro ⟨u1, v1⟩ ⟨hu1, hv1, hcur1⟩
        apply spec_bind (chain_into_loop_spec seed j g i.val (BSlhDsa128.slice (b_slh_dsa_128.toBytes src.val) so.val 16)
          c.val last u1 v1 c hlast_lt hlast_even (Nat.le_refl _) (by omega) hu1 hv1
          (by rw [Nat.sub_self, chain_val_zero]; exact hcur1))
        rintro ⟨u2, v2⟩ ⟨hu2, hv2, hval2⟩
        step as ⟨i4, i4_post⟩
        step as ⟨i5, i5_post⟩
        step as ⟨i6, i6_post⟩
        step as ⟨u3, u3_post⟩
        step as ⟨i7, i7_post⟩
        step as ⟨s4, s4_post, _⟩
        step as ⟨s5, s5_post⟩
        apply spec_bind (sha256_to_toBytes s5 dst do_off hdo)
        intro dst1 ⟨hdst1, hlen⟩
        change ok (halves_back (u3, v2), dst1) ⦃ _ => _ ⦄
        rw [spec_ok]
        have hu3 : b_slh_dsa_128.toBytes u3.val = BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes u2.val) 27 (be i6.val 1) := by
          have hset : b_slh_dsa_128.toBytes u3.val =
              (b_slh_dsa_128.toBytes u2.val).set 27 (UInt8.ofBitVec i6.bv) := by
            rw [u3_post, Array.set_val_eq, i5_post, i4_post]; simp [b_slh_dsa_128.toBytes, List.map_set]
          have hp1 : [UInt8.ofBitVec i6.bv] = be i6.val 1 := toBytes_one i6
          have hl : (b_slh_dsa_128.toBytes u2.val).length = 76 := by simp
          rw [hset, BSlhDsa128.Loop.writeAt, be_length, ← hp1]
          have hdrop : (b_slh_dsa_128.toBytes u2.val).drop 27 =
              (b_slh_dsa_128.toBytes u2.val)[27]'(by omega) :: (b_slh_dsa_128.toBytes u2.val).drop 28 :=
            List.drop_eq_getElem_cons (by omega)
          conv_lhs => rw [← List.take_append_drop 27 (b_slh_dsa_128.toBytes u2.val)]
          rw [hdrop, List.set_append_right _ _ (by simp [hl]), List.length_take_of_le (by omega),
            Nat.sub_self, List.set_cons_zero, List.append_assoc, List.singleton_append]
        have hlu : (b_slh_dsa_128.toBytes u2.val).length = 76 := by simp
        have hu3_pre : wotsChainPre (b_slh_dsa_128.toBytes u3.val) seed j g i.val := by
          unfold wotsChainPre; rw [hu3, BSlhDsa128.Loop.take_writeAt _ _ _ _ (Nat.le_refl _) (by omega)]; exact hu2
        have hbe4 : be 0 3 ++ be i6.val 1 = be i6.val 4 := by
          have hp : i6.val < 256 := i6.hmax
          rw [show (4 : Nat) = 3 + 1 from rfl, be_add, Nat.pow_one, Nat.div_eq_of_lt hp]
        have hu3_28 : (b_slh_dsa_128.toBytes u3.val).take 28 = BSlhDsa128.Loop.chainPre seed j g i.val ++ be i6.val 4 := by
          have h28 := BSlhDsa128.Loop.take_writeAt_end (b_slh_dsa_128.toBytes u2.val) (be i6.val 1) 27 (by omega)
          rw [be_length] at h28; rw [hu3, h28, hu2, List.append_assoc, hbe4]
        have hu3_44 : (b_slh_dsa_128.toBytes u3.val).take 44 =
            tweakInput seed (.wotsHash j g i.val last.val) (BSlhDsa128.slice (b_slh_dsa_128.toBytes u2.val) 28 16) := by
          rw [show (44 : Nat) = 28 + 16 from rfl, BSlhDsa128.Loop.take_add_slice, hu3_28, hu3,
            BSlhDsa128.Loop.slice_writeAt_after _ _ _ _ _ (by rw [be_length]) (by omega),
            i6_post, hlast_cast, BSlhDsa128.Loop.chainPre_input]
        have hs5 : b_slh_dsa_128.toBytes (s5.val.flatMap Slice.val) = (b_slh_dsa_128.toBytes u3.val).take 44 := by
          rw [s5_post]
          have hmk : (Array.make 1#usize [s4]).to_slice.val = [s4] := by simp
          have hs4 : b_slh_dsa_128.toBytes s4.val = (b_slh_dsa_128.toBytes u3.val).take 44 := by
            rw [s4_post, list_slice_eq, i7_post, i4_post, toBytes_slice]; simp [BSlhDsa128.slice]
          rw [hmk, flatMap_slice1, hs4]
        have hu3l : u3.val.length = 76 := by simp
        have hX : halfX (halves_back (u3, v2)) = b_slh_dsa_128.toBytes u3.val := by
          simp only [halfX, hback, List.take_left' hu3l]
        have hY : halfY (halves_back (u3, v2)) = b_slh_dsa_128.toBytes v2.val := by
          simp only [halfY, hback, List.drop_left' hu3l]
        refine ⟨?_, ?_, hlen, ?_, ?_⟩
        · rw [hX]; exact wotsHalfPre_of_chainPre hseed hu3_pre
        · rw [hY]; exact wotsHalfPre_of_chainPre hseed hv2
        · rw [hdst1, BSlhDsa128.Loop.take_writeAt _ _ _ _ (Nat.le_refl _) (by omega)]
        · rw [hdst1, hs5, hu3_44, hval2, BSlhDsa128.Loop.slice_writeAt _ _ _ _ (by simp) (by omega),
            show w1.val - c.val = (last.val - c.val) + 1 by omega, chain_succ_right,
            show c.val + (last.val - c.val) = last.val by omega]
          rfl

/-! ### 3–4. `wots_one` and `wots_word16` -/

/-- `wots_one` runs `chain_into` for the top 4-bit nibble of `w` (`w = 16`), writes its 16-byte chain end
into `workBuf[28 + 16*i .. +16]`, preserves `workBuf[..28 + 16*i]` and the `uv` prefixes, and returns `w <<< 4`. -/
theorem wots_one_spec [HashModel] (seed : Bytes) (j g : Nat) (hseed : seed.length = 16)
    (work : Array U8 2244#usize) (src : Slice U8) (k i : Usize) (w : U64)
    (hk : k.val * 16 + 16 ≤ src.length) (hi : i.val < 128)
    (hx : wotsHalfPre (workX work) seed j g) (hy : wotsHalfPre (workY work) seed j g) :
    b_slh_dsa_128.wots_one work src k i w ⦃ (w1, work1) =>
      w1.val = (w.val * 16) % 2 ^ 64 ∧
      wotsHalfPre (workX work1) seed j g ∧
      wotsHalfPre (workY work1) seed j g ∧
      (workBuf work1).take (28 + 16 * i.val) = (workBuf work).take (28 + 16 * i.val) ∧
      BSlhDsa128.slice (workBuf work1) (28 + 16 * i.val) 16 =
        (BSlhDsa128.chain seed j g i.val (BSlhDsa128.slice (b_slh_dsa_128.toBytes src.val) (16 * k.val) 16)
          (nibble w 0) (15 - nibble w 0)).val ⦄ := by
  unfold b_slh_dsa_128.wots_one
  have hmaxs : src.length ≤ Usize.max := src.property
  rw [hN_eq]
  step as ⟨s, to_slice_mut_back, s_post, to_slice_mut_back_post⟩
  step as ⟨i1, i1_post⟩
  step as ⟨i2, i2_post⟩
  step as ⟨uv_s, buf, split_at_mut_back, hlen_uvs, hlen_buf, hsplit1, hsplit2, hsplit3⟩
  step as ⟨r, try_from_back, r_post, try_from_back_post⟩
  step as ⟨uv, unwrap_back, uv_post, unwrap_back_post⟩
  step as ⟨i3, i3_post⟩
  step as ⟨i4, i4_post, _⟩
  step as ⟨i5, i5_post⟩
  step as ⟨i6, i6_post⟩
  step as ⟨i7, i7_post⟩
  have huv_val : uv.val = uv_s.val := by rw [uv_post]; simp
  have huv_x : halfX uv = workX work := by
    rw [halfX, workX, huv_val, hsplit1, s_post, i2_post, i1_post,
      toBytes_array_take, toBytes_array_take, List.take_take, Nat.min_eq_left (by omega)]
  have huv_y : halfY uv = workY work := by
    rw [halfY, workY, huv_val, hsplit1, s_post, i2_post, i1_post,
      toBytes_array_drop, toBytes_array_take, BSlhDsa128.slice, List.drop_take]
  have hbuf : b_slh_dsa_128.toBytes buf.val = workBuf work := by
    rw [workBuf, hsplit2, s_post, i2_post, i1_post, toBytes_array_drop]
  have hbuf_len : buf.length = 2092 := by
    change buf.val.length = 2092; rw [hsplit2, s_post, i2_post, i1_post]; simp
  have hi4_val : i4.val = nibble w 0 := by
    rw [i4_post, Nat.shiftRight_eq_div_pow, nibble_zero]
  have hi4_le : i4.val ≤ 15 := by
    have hw : w.val < 2 ^ 64 := by scalar_tac
    rw [i4_post, Nat.shiftRight_eq_div_pow]; omega
  apply spec_bind (chain_into_spec seed j g hseed uv src i3 i i4 15#u64 buf i7
    (by rw [i3_post]; omega) (by rw [i7_post, i6_post, i5_post, hbuf_len]; omega)
    (by omega) hi4_le (by decide) (by decide) (by decide) (by rwa [huv_x]) (by rwa [huv_y]))
  rintro ⟨uv1, buf1⟩ ⟨hx1, hy1, hbuf1_len, hbuf1_pre, hbuf1_sl⟩
  step as ⟨i8, i8_post, _⟩
  have hwork1 : b_slh_dsa_128.toBytes (to_slice_mut_back (split_at_mut_back (try_from_back (unwrap_back uv1), buf1))).val =
      b_slh_dsa_128.toBytes uv1.val ++ b_slh_dsa_128.toBytes buf1.val := by
    have htry_val : (try_from_back (unwrap_back uv1)).val = uv1.val := by
      rw [unwrap_back_post, try_from_back_post]
    have htry_len : (try_from_back (unwrap_back uv1)).length = i2.val := by
      change (try_from_back (unwrap_back uv1)).val.length = i2.val; rw [htry_val, i2_post, i1_post]; simp
    have hs_len : s.length = 2244 := by change s.val.length = 2244; rw [s_post]; simp
    have hbuf1_len' : buf1.length = s.length - i2.val := by rw [hbuf1_len, hbuf_len, hs_len, i2_post, i1_post]
    obtain ⟨hsplit, hlen⟩ := hsplit3 (try_from_back (unwrap_back uv1)) buf1 htry_len hbuf1_len'
    rw [htry_val] at hsplit
    rw [to_slice_mut_back_post, from_slice_val _ _ (by rw [hlen, hs_len]; rfl), hsplit, toBytes_append]
  have huv1l : (b_slh_dsa_128.toBytes uv1.val).length = 152 := by simp
  have hX1 : workX (to_slice_mut_back (split_at_mut_back (try_from_back (unwrap_back uv1), buf1))) = halfX uv1 := by
    rw [workX, halfX, hwork1, List.take_append_of_le_length (by omega), toBytes_array_take]
  have hY1 : workY (to_slice_mut_back (split_at_mut_back (try_from_back (unwrap_back uv1), buf1))) = halfY uv1 := by
    rw [workY, halfY, hwork1, BSlhDsa128.slice, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), toBytes_array_drop]
  have hB1 : workBuf (to_slice_mut_back (split_at_mut_back (try_from_back (unwrap_back uv1), buf1))) =
      b_slh_dsa_128.toBytes buf1.val := by
    rw [workBuf, hwork1, List.drop_left' huv1l]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [i8_post, Nat.shiftLeft_eq, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]
  · rw [hX1]; exact hx1
  · rw [hY1]; exact hy1
  · rw [hB1, ← hbuf]
    simpa [i7_post, i6_post, i5_post, Nat.mul_comm] using hbuf1_pre
  · rw [hB1]
    simpa [i7_post, i6_post, i5_post, i3_post, hi4_val, Nat.mul_comm] using hbuf1_sl

/-- Accumulator step for `wots_word16`: advances from `k` chains written at `workBuf[28 + 16*base..]` to `k + 1`. -/
private theorem wots_one_step [HashModel] (p : Params) (hpw : p.w = 16)
    (seed : Bytes) (j g : Nat) (hseed : seed.length = 16)
    (base : Usize) (hbase : base.val + 16 ≤ 128)
    (work : Array U8 2244#usize) (src : Array U8 256#usize) (s : Slice U8) (hs : s = src.to_slice)
    (w0 w : U64) (k idx : Usize) (hk : k.val < 16) (hidx : idx.val = base.val + k.val)
    (pre : Bytes) (hpre : (workBuf work).take (28 + 16 * base.val) = pre)
    (hacc : BSlhDsa128.slice (workBuf work) (28 + 16 * base.val) (16 * k.val) =
      (BSlhDsa128.chainEnds p seed j g ((List.range k.val).map (nibble w0)) (b_slh_dsa_128.toBytes src.val) base.val).val.flatten)
    (hnib : ∀ m < 16 - k.val, nibble w m = nibble w0 (k.val + m))
    (hx : wotsHalfPre (workX work) seed j g) (hy : wotsHalfPre (workY work) seed j g) :
    b_slh_dsa_128.wots_one work s k idx w ⦃ (w', work1) =>
      (∀ m < 16 - (k.val + 1), nibble w' m = nibble w0 (k.val + 1 + m)) ∧
      wotsHalfPre (workX work1) seed j g ∧
      wotsHalfPre (workY work1) seed j g ∧
      (workBuf work1).take (28 + 16 * base.val) = pre ∧
      BSlhDsa128.slice (workBuf work1) (28 + 16 * base.val) (16 * (k.val + 1)) =
        (BSlhDsa128.chainEnds p seed j g ((List.range (k.val + 1)).map (nibble w0))
          (b_slh_dsa_128.toBytes src.val) base.val).val.flatten ⦄ := by
  apply spec_mono (wots_one_spec seed j g hseed work s k idx w (by simp [hs]; omega)
    (by omega) hx hy)
  rintro ⟨w', work1⟩ ⟨hw', hx1, hy1, hbuf_pre, hbuf_sl⟩
  have h16 : 28 + 16 * idx.val = (28 + 16 * base.val) + 16 * k.val := by rw [hidx]; omega
  refine ⟨?_, hx1, hy1, ?_, ?_⟩
  · intro m hm
    rw [nibble_shl4 w w' hw' m (by omega), hnib (m + 1) (by omega),
      show k.val + (m + 1) = k.val + 1 + m by omega]
  · have := congrArg (List.take (28 + 16 * base.val)) hbuf_pre
    rw [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at this
    rw [this, hpre]
  · have hkeep : BSlhDsa128.slice (workBuf work1) (28 + 16 * base.val) (16 * k.val) =
        BSlhDsa128.slice (workBuf work) (28 + 16 * base.val) (16 * k.val) := by
      rw [BSlhDsa128.Loop.slice_eq, BSlhDsa128.Loop.slice_eq, ← h16, hbuf_pre]
    rw [show 16 * (k.val + 1) = 16 * k.val + 16 by omega, BSlhDsa128.slice, List.take_add,
      ← BSlhDsa128.slice, List.drop_drop, ← BSlhDsa128.slice, hkeep, hacc,
      show 28 + 16 * base.val + 16 * k.val = 28 + 16 * idx.val by omega, hbuf_sl,
      List.range_succ, List.map_append, List.map_singleton, chainEnds_snoc]
    have hlen : ((List.range k.val).map (nibble w0)).length = k.val := by simp
    have hs_val : s.val = src.val := by rw [hs]; simp
    rw [hlen, hidx, hs_val, hnib 0 (by omega), Nat.add_zero, hpw]

/-- `wots_word16` computes 16 WOTS chains (`w = 16`) for the 16 4-bit nibbles of `w`, writing their
256-byte concatenated ends at `workBuf[28 + 16*START .. +256]` and preserving `workBuf[..28 + 16*START]`
and both halves' WOTS prefixes. -/
theorem wots_word16_spec [HashModel] (p : Params) (hpw : p.w = 16)
    (seed : Bytes) (j g : Nat) (hseed : seed.length = 16)
    (START : Usize) (hstart : START.val + 16 ≤ 128)
    (work : Array U8 2244#usize) (src : Array U8 256#usize) (w : U64)
    (hx : wotsHalfPre (workX work) seed j g) (hy : wotsHalfPre (workY work) seed j g) :
    b_slh_dsa_128.wots_word16 START work src w ⦃ work1 =>
      wotsHalfPre (workX work1) seed j g ∧
      wotsHalfPre (workY work1) seed j g ∧
      (workBuf work1).take (28 + 16 * START.val) = (workBuf work).take (28 + 16 * START.val) ∧
      BSlhDsa128.slice (workBuf work1) (28 + 16 * START.val) 256 =
        (BSlhDsa128.chainEnds p seed j g ((List.range 16).map (nibble w))
          (b_slh_dsa_128.toBytes src.val) START.val).val.flatten ⦄ := by
  unfold b_slh_dsa_128.wots_word16
  set pre := (workBuf work).take (28 + 16 * START.val) with hpre0
  step as ⟨s0, hs0⟩
  apply spec_bind (wots_one_spec seed j g hseed work s0 0#usize START w
    (by simp [hs0]) (by omega) hx hy)
  rintro ⟨w1, work1⟩ ⟨hw1, hx1, hy1, hpre1, hsl1⟩
  have hacc1 : BSlhDsa128.slice (workBuf work1) (28 + 16 * START.val) (16 * 1) =
      (BSlhDsa128.chainEnds p seed j g ((List.range 1).map (nibble w)) (b_slh_dsa_128.toBytes src.val) START.val).val.flatten := by
    have hs0v : s0.val = src.val := by rw [hs0]; simp
    have hr1 : (List.range 1).map (nibble w) = [nibble w 0] := rfl
    rw [hr1, show 16 * 1 = 16 from rfl, hsl1, hs0v]
    simp [BSlhDsa128.chainEnds, Traced.val_bind, Traced.val_pure, BSlhDsa128.slice, hpw]
  have hnib1 : ∀ m < 16 - 1, nibble w1 m = nibble w (1 + m) := by
    intro m hm; rw [nibble_shl4 w w1 hw1 m (by omega), Nat.add_comm]
  clear hs0 hw1 hsl1
  step as ⟨s1, hs1⟩; step as ⟨i1, hi1⟩
  apply spec_bind (wots_one_step p hpw seed j g hseed START hstart work1 src s1 hs1 w w1 1#usize i1 (by decide) hi1 pre hpre1 hacc1 hnib1 hx1 hy1)
  rintro ⟨w2, work2⟩ ⟨hnib2, hx2, hy2, hpre2, hacc2⟩; clear s1 hs1 i1 hi1 hnib1 hx1 hy1 hpre1 hacc1
  step as ⟨s2, hs2⟩; step as ⟨i2, hi2⟩
  apply spec_bind (wots_one_step p hpw seed j g hseed START hstart work2 src s2 hs2 w w2 2#usize i2 (by decide) hi2 pre hpre2 hacc2 hnib2 hx2 hy2)
  rintro ⟨w3, work3⟩ ⟨hnib3, hx3, hy3, hpre3, hacc3⟩; clear s2 hs2 i2 hi2 hnib2 hx2 hy2 hpre2 hacc2
  step as ⟨s3, hs3⟩; step as ⟨i3, hi3⟩
  apply spec_bind (wots_one_step p hpw seed j g hseed START hstart work3 src s3 hs3 w w3 3#usize i3 (by decide) hi3 pre hpre3 hacc3 hnib3 hx3 hy3)
  rintro ⟨w4, work4⟩ ⟨hnib4, hx4, hy4, hpre4, hacc4⟩; clear s3 hs3 i3 hi3 hnib3 hx3 hy3 hpre3 hacc3
  step as ⟨s4, hs4⟩; step as ⟨i4, hi4⟩
  apply spec_bind (wots_one_step p hpw seed j g hseed START hstart work4 src s4 hs4 w w4 4#usize i4 (by decide) hi4 pre hpre4 hacc4 hnib4 hx4 hy4)
  rintro ⟨w5, work5⟩ ⟨hnib5, hx5, hy5, hpre5, hacc5⟩; clear s4 hs4 i4 hi4 hnib4 hx4 hy4 hpre4 hacc4
  step as ⟨s5, hs5⟩; step as ⟨i5, hi5⟩
  apply spec_bind (wots_one_step p hpw seed j g hseed START hstart work5 src s5 hs5 w w5 5#usize i5 (by decide) hi5 pre hpre5 hacc5 hnib5 hx5 hy5)
  rintro ⟨w6, work6⟩ ⟨hnib6, hx6, hy6, hpre6, hacc6⟩; clear s5 hs5 i5 hi5 hnib5 hx5 hy5 hpre5 hacc5
  step as ⟨s6, hs6⟩; step as ⟨i6, hi6⟩
  apply spec_bind (wots_one_step p hpw seed j g hseed START hstart work6 src s6 hs6 w w6 6#usize i6 (by decide) hi6 pre hpre6 hacc6 hnib6 hx6 hy6)
  rintro ⟨w7, work7⟩ ⟨hnib7, hx7, hy7, hpre7, hacc7⟩; clear s6 hs6 i6 hi6 hnib6 hx6 hy6 hpre6 hacc6
  step as ⟨s7, hs7⟩; step as ⟨i7, hi7⟩
  apply spec_bind (wots_one_step p hpw seed j g hseed START hstart work7 src s7 hs7 w w7 7#usize i7 (by decide) hi7 pre hpre7 hacc7 hnib7 hx7 hy7)
  rintro ⟨w8, work8⟩ ⟨hnib8, hx8, hy8, hpre8, hacc8⟩; clear s7 hs7 i7 hi7 hnib7 hx7 hy7 hpre7 hacc7
  step as ⟨s8, hs8⟩; step as ⟨i8, hi8⟩
  apply spec_bind (wots_one_step p hpw seed j g hseed START hstart work8 src s8 hs8 w w8 8#usize i8 (by decide) hi8 pre hpre8 hacc8 hnib8 hx8 hy8)
  rintro ⟨w9, work9⟩ ⟨hnib9, hx9, hy9, hpre9, hacc9⟩; clear s8 hs8 i8 hi8 hnib8 hx8 hy8 hpre8 hacc8
  step as ⟨s9, hs9⟩; step as ⟨i9, hi9⟩
  apply spec_bind (wots_one_step p hpw seed j g hseed START hstart work9 src s9 hs9 w w9 9#usize i9 (by decide) hi9 pre hpre9 hacc9 hnib9 hx9 hy9)
  rintro ⟨w10, work10⟩ ⟨hnib10, hx10, hy10, hpre10, hacc10⟩; clear s9 hs9 i9 hi9 hnib9 hx9 hy9 hpre9 hacc9
  step as ⟨s10, hs10⟩; step as ⟨i10, hi10⟩
  apply spec_bind (wots_one_step p hpw seed j g hseed START hstart work10 src s10 hs10 w w10 10#usize i10 (by decide) hi10 pre hpre10 hacc10 hnib10 hx10 hy10)
  rintro ⟨w11, work11⟩ ⟨hnib11, hx11, hy11, hpre11, hacc11⟩; clear s10 hs10 i10 hi10 hnib10 hx10 hy10 hpre10 hacc10
  step as ⟨s11, hs11⟩; step as ⟨i11, hi11⟩
  apply spec_bind (wots_one_step p hpw seed j g hseed START hstart work11 src s11 hs11 w w11 11#usize i11 (by decide) hi11 pre hpre11 hacc11 hnib11 hx11 hy11)
  rintro ⟨w12, work12⟩ ⟨hnib12, hx12, hy12, hpre12, hacc12⟩; clear s11 hs11 i11 hi11 hnib11 hx11 hy11 hpre11 hacc11
  step as ⟨s12, hs12⟩; step as ⟨i12, hi12⟩
  apply spec_bind (wots_one_step p hpw seed j g hseed START hstart work12 src s12 hs12 w w12 12#usize i12 (by decide) hi12 pre hpre12 hacc12 hnib12 hx12 hy12)
  rintro ⟨w13, work13⟩ ⟨hnib13, hx13, hy13, hpre13, hacc13⟩; clear s12 hs12 i12 hi12 hnib12 hx12 hy12 hpre12 hacc12
  step as ⟨s13, hs13⟩; step as ⟨i13, hi13⟩
  apply spec_bind (wots_one_step p hpw seed j g hseed START hstart work13 src s13 hs13 w w13 13#usize i13 (by decide) hi13 pre hpre13 hacc13 hnib13 hx13 hy13)
  rintro ⟨w14, work14⟩ ⟨hnib14, hx14, hy14, hpre14, hacc14⟩; clear s13 hs13 i13 hi13 hnib13 hx13 hy13 hpre13 hacc13
  step as ⟨s14, hs14⟩; step as ⟨i14, hi14⟩
  apply spec_bind (wots_one_step p hpw seed j g hseed START hstart work14 src s14 hs14 w w14 14#usize i14 (by decide) hi14 pre hpre14 hacc14 hnib14 hx14 hy14)
  rintro ⟨w15, work15⟩ ⟨hnib15, hx15, hy15, hpre15, hacc15⟩; clear s14 hs14 i14 hi14 hnib14 hx14 hy14 hpre14 hacc14
  step as ⟨s15, hs15⟩; step as ⟨i15, hi15⟩
  apply spec_bind (wots_one_step p hpw seed j g hseed START hstart work15 src s15 hs15 w w15 15#usize i15 (by decide) hi15 pre hpre15 hacc15 hnib15 hx15 hy15)
  rintro ⟨_, work16⟩ ⟨_, hx16, hy16, hpre16, hacc16⟩
  change ok work16 ⦃ _ => _ ⦄
  rw [spec_ok]
  exact ⟨hx16, hy16, hpre16, hacc16⟩

/-! ### 5. `wots_layer_loop0`, `wots_layer_loop1`, and `wots_layer` -/

/-- Generic loop spec for `wots_layer_loop0` (and identically `wots_layer_loop1`). -/
theorem wots_layer_loop0_spec [HashModel] (p : Params) (seed : Bytes) (j g : Nat) (hseed : seed.length = 16)
    (sig : Slice U8) (o lgw l : Usize) (cd : Array U8 32#usize) (cw : Array U64 5#usize) (w1 : U64)
    (buf : Slice U8) (xy : Array U8 152#usize) (i : Usize)
    (hlgw_eq : p.lgw = lgw.val) (hlgw1 : 1 ≤ lgw.val) (hlgw8 : lgw.val ≤ 8)
    (hl128 : l.val ≤ 128) (hllgw : l.val * lgw.val ≤ 256)
    (hw1 : w1.val = 2 ^ lgw.val - 1)
    (hcw : ∀ k < 5, (cw.val[k]!).val = bitsAt (digest40 cd) (64 * k) 64)
    (hsig : o.val + 4 + 16 * l.val ≤ sig.length)
    (hbuf_len : buf.length = 2092)
    (hi_le : i.val ≤ l.val)
    (hx : wotsHalfPre (halfX xy) seed j g) (hy : wotsHalfPre (halfY xy) seed j g)
    (hacc : BSlhDsa128.slice (b_slh_dsa_128.toBytes buf.val) 28 (16 * i.val) =
      (BSlhDsa128.chainEnds p seed j g
        ((List.range i.val).map fun m => bitsAt (b_slh_dsa_128.toBytes cd.val) (m * lgw.val) lgw.val)
        (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o.val + 4) (16 * l.val)) 0).val.flatten) :
    b_slh_dsa_128.wots_layer_loop0 sig o lgw l cw w1 buf xy i ⦃ (buf1, xy1) =>
      buf1.length = 2092 ∧
      wotsHalfPre (halfX xy1) seed j g ∧
      wotsHalfPre (halfY xy1) seed j g ∧
      (b_slh_dsa_128.toBytes buf1.val).take 28 = (b_slh_dsa_128.toBytes buf.val).take 28 ∧
      BSlhDsa128.slice (b_slh_dsa_128.toBytes buf1.val) 28 (16 * l.val) =
        (BSlhDsa128.chainEnds p seed j g
          ((List.range l.val).map fun m => bitsAt (b_slh_dsa_128.toBytes cd.val) (m * lgw.val) lgw.val)
          (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o.val + 4) (16 * l.val)) 0).val.flatten ⦄ := by
  have hmaxs : sig.length ≤ Usize.max := sig.property
  have hpw : p.w = 2 ^ lgw.val := by rw [Params.w, hlgw_eq]
  have hw1_pos : 1 ≤ w1.val := by
    have : 2 ≤ 2 ^ lgw.val := Nat.le_self_pow (by omega) 2
    omega
  have hw1_lt : w1.val < 256 := by
    have : 2 ^ lgw.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hlgw8
    omega
  have hw1_odd : w1.val % 2 = 1 := by
    have : 2 ∣ 2 ^ lgw.val := dvd_pow_self 2 (by omega)
    omega
  set pre := (b_slh_dsa_128.toBytes buf.val).take 28 with hpre0
  unfold b_slh_dsa_128.wots_layer_loop0
  apply loop.spec_decr_nat
    (measure := fun (_, _, i1) => l.val - i1.val)
    (inv := fun (buf1, xy1, i1) =>
      i1.val ≤ l.val ∧ buf1.length = 2092 ∧
      wotsHalfPre (halfX xy1) seed j g ∧ wotsHalfPre (halfY xy1) seed j g ∧
      (b_slh_dsa_128.toBytes buf1.val).take 28 = pre ∧
      BSlhDsa128.slice (b_slh_dsa_128.toBytes buf1.val) 28 (16 * i1.val) =
        (BSlhDsa128.chainEnds p seed j g
          ((List.range i1.val).map fun m => bitsAt (b_slh_dsa_128.toBytes cd.val) (m * lgw.val) lgw.val)
          (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o.val + 4) (16 * l.val)) 0).val.flatten)
  · rintro ⟨buf1, xy1, i1⟩ ⟨hi1, hbl1, hx1, hy1, hpre1, hacc1⟩
    dsimp only
    unfold b_slh_dsa_128.wots_layer_loop0.body
    rw [hN_eq]
    split
    · rename_i hlt
      have hi1_lt : i1.val < l.val := by scalar_tac
      have hi1_mul : i1.val * lgw.val + lgw.val ≤ 256 := by
        have : (i1.val + 1) * lgw.val ≤ l.val * lgw.val := Nat.mul_le_mul_right _ hi1_lt
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      step as ⟨i1', hi1'⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      apply spec_bind (bits_digest_spec cd cw hcw i4 lgw hlgw1 (by omega) (by rw [hi4]; omega))
      intro i5 hi5
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      have hi5_le : i5.val ≤ w1.val := by
        have := bitsAt_lt (b_slh_dsa_128.toBytes cd.val) i4.val lgw.val
        omega
      apply spec_bind (chain_into_spec seed j g hseed xy1 sig i3 i1 i5 w1 buf1 i7
        (by omega) (by omega) (by omega) hi5_le hw1_pos hw1_lt hw1_odd hx1 hy1)
      rintro ⟨xy2, buf2⟩ ⟨hx2, hy2, hbl2, hbuf2_pre, hbuf2_sl⟩
      step as ⟨i8, hi8⟩
      refine ⟨by omega, by omega, hx2, hy2, ?_, ?_, by omega⟩
      · have := congrArg (List.take 28) hbuf2_pre
        rw [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at this
        rw [this, hpre1]
      · have hkeep : BSlhDsa128.slice (b_slh_dsa_128.toBytes buf2.val) 28 (16 * i1.val) =
            BSlhDsa128.slice (b_slh_dsa_128.toBytes buf1.val) 28 (16 * i1.val) := by
          rw [BSlhDsa128.Loop.slice_eq, BSlhDsa128.Loop.slice_eq, show 28 + 16 * i1.val = i7.val by omega, hbuf2_pre]
        have hslice_sig : BSlhDsa128.slice (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o.val + 4) (16 * l.val)) (16 * i1.val) 16 =
            BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) i3.val 16 := by
          rw [BSlhDsa128.slice, BSlhDsa128.slice, BSlhDsa128.slice, List.drop_take, List.take_take, List.drop_drop,
            Nat.min_eq_left (by omega), show o.val + 4 + 16 * i1.val = i3.val by omega]
        rw [hi8, show 16 * (i1.val + 1) = 16 * i1.val + 16 by omega, BSlhDsa128.slice, List.take_add,
          ← BSlhDsa128.slice, List.drop_drop, ← BSlhDsa128.slice, hkeep, hacc1,
          show 28 + 16 * i1.val = i7.val by omega, hbuf2_sl,
          List.range_succ, List.map_append, List.map_singleton, chainEnds_snoc]
        have hlen : ((List.range i1.val).map fun m =>
            bitsAt (b_slh_dsa_128.toBytes cd.val) (m * lgw.val) lgw.val).length = i1.val := by simp
        rw [hlen, Nat.zero_add, hslice_sig, hi5, hi4, hpw, hw1]
    · rename_i hge
      simp only [spec_ok]
      have hieq : i1.val = l.val := by scalar_tac
      rw [hieq] at hacc1
      exact ⟨hbl1, hx1, hy1, hpre1, hacc1⟩
  · exact ⟨hi_le, hbuf_len, hx, hy, rfl, hacc⟩

/-- `wots_layer_loop1` is definitionally identical to `wots_layer_loop0`. -/
theorem wots_layer_loop1_eq_loop0 [HashModel] :
    @b_slh_dsa_128.wots_layer_loop1 _ = @b_slh_dsa_128.wots_layer_loop0 _ := rfl

theorem wots_layer_loop1_spec [HashModel] (p : Params) (seed : Bytes) (j g : Nat) (hseed : seed.length = 16)
    (sig : Slice U8) (o lgw l : Usize) (cd : Array U8 32#usize) (cw : Array U64 5#usize) (w1 : U64)
    (buf : Slice U8) (xy : Array U8 152#usize) (i : Usize)
    (hlgw_eq : p.lgw = lgw.val) (hlgw1 : 1 ≤ lgw.val) (hlgw8 : lgw.val ≤ 8)
    (hl128 : l.val ≤ 128) (hllgw : l.val * lgw.val ≤ 256)
    (hw1 : w1.val = 2 ^ lgw.val - 1)
    (hcw : ∀ k < 5, (cw.val[k]!).val = bitsAt (digest40 cd) (64 * k) 64)
    (hsig : o.val + 4 + 16 * l.val ≤ sig.length)
    (hbuf_len : buf.length = 2092)
    (hi_le : i.val ≤ l.val)
    (hx : wotsHalfPre (halfX xy) seed j g) (hy : wotsHalfPre (halfY xy) seed j g)
    (hacc : BSlhDsa128.slice (b_slh_dsa_128.toBytes buf.val) 28 (16 * i.val) =
      (BSlhDsa128.chainEnds p seed j g
        ((List.range i.val).map fun m => bitsAt (b_slh_dsa_128.toBytes cd.val) (m * lgw.val) lgw.val)
        (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o.val + 4) (16 * l.val)) 0).val.flatten) :
    b_slh_dsa_128.wots_layer_loop1 sig o lgw l cw w1 buf xy i ⦃ (buf1, xy1) =>
      buf1.length = 2092 ∧
      wotsHalfPre (halfX xy1) seed j g ∧
      wotsHalfPre (halfY xy1) seed j g ∧
      (b_slh_dsa_128.toBytes buf1.val).take 28 = (b_slh_dsa_128.toBytes buf.val).take 28 ∧
      BSlhDsa128.slice (b_slh_dsa_128.toBytes buf1.val) 28 (16 * l.val) =
        (BSlhDsa128.chainEnds p seed j g
          ((List.range l.val).map fun m => bitsAt (b_slh_dsa_128.toBytes cd.val) (m * lgw.val) lgw.val)
          (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o.val + 4) (16 * l.val)) 0).val.flatten ⦄ :=
  wots_layer_loop0_spec p seed j g hseed sig o lgw l cd cw w1 buf xy i hlgw_eq hlgw1 hlgw8 hl128
    hllgw hw1 hcw hsig hbuf_len hi_le hx hy hacc

/-- Helper for the shared generic-loop tail of `wots_layer` (used in both `lgw = 4, l ≠ 32` and `lgw ≠ 4`). -/
private theorem wots_layer_generic_tail [HashModel] (rp : b_slh_dsa_128.Params) (seed : Bytes)
    (hseed : seed.length = 16) (work : Array U8 2244#usize) (sig : Slice U8)
    (o j : Usize) (g : U64) (cd : Array U8 32#usize) (cw : Array U64 5#usize)
    (lgw l : Usize) (hlgw : lgw.val = rp.wots_bits.val) (hl : l.val = rp.wots_chains.val)
    (hlgw1 : 1 ≤ lgw.val) (hlgw8 : lgw.val ≤ 8) (hl128 : l.val ≤ 128) (hllgw : l.val * lgw.val ≤ 256)
    (hcw : ∀ k < 5, (cw.val[k]!).val = bitsAt (digest40 cd) (64 * k) 64)
    (hsig : o.val + 4 + 16 * l.val ≤ sig.length)
    (hx : wotsHalfPre (workX work) seed j.val g.val) (hy : wotsHalfPre (workY work) seed j.val g.val) :
    (do
      let i5 ← 1#u64 <<< lgw
      let w1 ← i5 - 1#u64
      let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut work)
      let i6 ← 2#usize * 76#usize
      let ((xy_s, buf), split_at_mut_back) ← core.slice.Slice.split_at_mut s2 i6
      let (r2, try_from_back1) ← core.array.TryFromMutArraySlice.try_from 152#usize xy_s
      let (xy, unwrap_back1) ← core.result.Result.unwrap.mut core.fmt.DebugTryFromSliceError r2
      let (buf1, xy1) ← b_slh_dsa_128.wots_layer_loop0 sig o lgw l cw w1 buf xy 0#usize
      let r3 := unwrap_back1 xy1
      let xy_s1 := try_from_back1 r3
      let s3 := split_at_mut_back (xy_s1, buf1)
      let work2 := to_slice_mut_back s3
      ok (true, work2)) ⦃ (b, work2) =>
        b = true ∧
        (workX work2).take 16 = seed ∧
        (workY work2).take 16 = seed ∧
        (workBuf work2).take 28 = (workBuf work).take 28 ∧
        BSlhDsa128.slice (workBuf work2) 28 (16 * l.val) =
          (BSlhDsa128.chainEnds (toSpec rp) seed j.val g.val (rawDigits (toSpec rp) (b_slh_dsa_128.toBytes cd.val))
            (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o.val + 4) (16 * l.val)) 0).val.flatten ⦄ := by
  step as ⟨i5, i5_post, _⟩
  have hi5_val : i5.val = 2 ^ lgw.val := by
    have hlt : 2 ^ lgw.val < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [i5_post, Nat.shiftLeft_eq, Nat.one_mul,
      show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.mod_eq_of_lt hlt]
  have hi5_ge1 : 1 ≤ i5.val := by rw [hi5_val]; exact Nat.one_le_two_pow
  step as ⟨w1, w1_post⟩
  step as ⟨s2, to_slice_mut_back, s2_post, to_slice_mut_back_post⟩
  step as ⟨i6, i6_post⟩
  step as ⟨xy_s, buf, split_at_mut_back, hlen_xys, hlen_buf, hsplit1, hsplit2, hsplit3⟩
  step as ⟨r2, try_from_back1, r2_post, try_from_back1_post⟩
  step as ⟨xy, unwrap_back1, xy_post, unwrap_back1_post⟩
  have hw1_val : w1.val = 2 ^ lgw.val - 1 := by rw [w1_post, hi5_val]
  have hxy_val : xy.val = xy_s.val := by rw [xy_post]; simp
  have hxy_x : halfX xy = workX work := by
    rw [halfX, workX, hxy_val, hsplit1, s2_post, i6_post,
      toBytes_array_take, toBytes_array_take, List.take_take, Nat.min_eq_left (by omega)]
  have hxy_y : halfY xy = workY work := by
    rw [halfY, workY, hxy_val, hsplit1, s2_post, i6_post,
      toBytes_array_drop, toBytes_array_take, BSlhDsa128.slice, List.drop_take]
  have hbuf_eq : b_slh_dsa_128.toBytes buf.val = workBuf work := by
    rw [workBuf, hsplit2, s2_post, i6_post, toBytes_array_drop]
  have hbuf_len : buf.length = 2092 := by
    change buf.val.length = 2092; rw [hsplit2, s2_post, i6_post]; simp
  apply spec_bind (wots_layer_loop0_spec (toSpec rp) seed j.val g.val hseed sig o lgw l cd cw w1 buf xy 0#usize
    (by simp [toSpec, hlgw]) hlgw1 hlgw8 hl128 hllgw hw1_val hcw hsig hbuf_len (by simp)
    (by rwa [hxy_x]) (by rwa [hxy_y]) (by simp [BSlhDsa128.slice, BSlhDsa128.chainEnds]))
  rintro ⟨buf1, xy1⟩ ⟨hbl1, hx1, hy1, hpre1, hacc1⟩
  change ok (true, to_slice_mut_back (split_at_mut_back (try_from_back1 (unwrap_back1 xy1), buf1))) ⦃ _ => _ ⦄
  rw [spec_ok]
  have hwork2 : b_slh_dsa_128.toBytes (to_slice_mut_back (split_at_mut_back (try_from_back1 (unwrap_back1 xy1), buf1))).val =
      b_slh_dsa_128.toBytes xy1.val ++ b_slh_dsa_128.toBytes buf1.val := by
    have htry_val : (try_from_back1 (unwrap_back1 xy1)).val = xy1.val := by
      rw [unwrap_back1_post, try_from_back1_post]
    have htry_len : (try_from_back1 (unwrap_back1 xy1)).length = i6.val := by
      change (try_from_back1 (unwrap_back1 xy1)).val.length = i6.val; rw [htry_val, i6_post]; simp
    have hs2_len : s2.length = 2244 := by change s2.val.length = 2244; rw [s2_post]; simp
    have hbl1' : buf1.length = s2.length - i6.val := by rw [hbl1, hs2_len, i6_post]
    obtain ⟨hsplit, hlen⟩ := hsplit3 (try_from_back1 (unwrap_back1 xy1)) buf1 htry_len hbl1'
    rw [htry_val] at hsplit
    rw [to_slice_mut_back_post, from_slice_val _ _ (by rw [hlen, hs2_len]; rfl), hsplit, toBytes_append]
  have hxy1l : (b_slh_dsa_128.toBytes xy1.val).length = 152 := by simp
  have hX2 : workX (to_slice_mut_back (split_at_mut_back (try_from_back1 (unwrap_back1 xy1), buf1))) = halfX xy1 := by
    rw [workX, halfX, hwork2, List.take_append_of_le_length (by omega), toBytes_array_take]
  have hY2 : workY (to_slice_mut_back (split_at_mut_back (try_from_back1 (unwrap_back1 xy1), buf1))) = halfY xy1 := by
    rw [workY, halfY, hwork2, BSlhDsa128.slice, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), toBytes_array_drop]
  have hB2 : workBuf (to_slice_mut_back (split_at_mut_back (try_from_back1 (unwrap_back1 xy1), buf1))) =
      b_slh_dsa_128.toBytes buf1.val := by
    rw [workBuf, hwork2, List.drop_left' hxy1l]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · have := congrArg (List.take 16) hx1.1
    rw [List.take_take, Nat.min_eq_left (by omega), List.append_assoc, List.append_assoc,
      List.take_left' hseed] at this
    rw [hX2]; exact this
  · have := congrArg (List.take 16) hy1.1
    rw [List.take_take, Nat.min_eq_left (by omega), List.append_assoc, List.append_assoc,
      List.take_left' hseed] at this
    rw [hY2]; exact this
  · rw [hB2, hpre1, hbuf_eq]
  · rw [hB2, hacc1]; simp [rawDigits, toSpec, hlgw, hl]

/-- `wots_layer` never panics for any valid WOTS parameters (`1 ≤ lgw ≤ 8`, `l ≤ 128`, `l * lgw ≤ 256`),
returns `true` iff `BSlhDsa128.digits (toSpec rp) cd = some cs`, and when it returns `true`, writes
`(BSlhDsa128.chainEnds (toSpec rp) seed j g cs sig[o+4..o+4+16*l] 0).val.flatten` into `workBuf[28..28+16*l]`
while preserving `workBuf[0..28]` and `seed` in both halves of `uv`. -/
theorem wots_layer_spec [HashModel] (rp : b_slh_dsa_128.Params) (seed : Bytes) (hseed : seed.length = 16)
    (work : Array U8 2244#usize) (sig : Slice U8) (o j : Usize) (g : U64) (cd : Array U8 32#usize)
    (hlgw1 : 1 ≤ rp.wots_bits.val) (hlgw8 : rp.wots_bits.val ≤ 8)
    (hl128 : rp.wots_chains.val ≤ 128) (hllgw : rp.wots_chains.val * rp.wots_bits.val ≤ 256)
    (hj : j.val < 256)
    (hsig : o.val + 4 + 16 * rp.wots_chains.val ≤ sig.length)
    (hseedX : (workX work).take 16 = seed) (hseedY : (workY work).take 16 = seed) :
    b_slh_dsa_128.wots_layer rp work sig o j g cd ⦃ (b, work') =>
      match BSlhDsa128.digits (toSpec rp) (b_slh_dsa_128.toBytes cd.val) with
      | none => b = false
      | some cs =>
        b = true ∧
        (workX work').take 16 = seed ∧
        (workY work').take 16 = seed ∧
        (workBuf work').take 28 = (workBuf work).take 28 ∧
        BSlhDsa128.slice (workBuf work') 28 (16 * rp.wots_chains.val) =
          (BSlhDsa128.chainEnds (toSpec rp) seed j.val g.val cs
            (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o.val + 4) (16 * rp.wots_chains.val)) 0).val.flatten ⦄ := by
  unfold b_slh_dsa_128.wots_layer
  have hmaxs : sig.length ≤ Usize.max := sig.property
  have hlgw_cast : (UScalar.cast .Usize rp.wots_bits).val = rp.wots_bits.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
  have hl_cast : (UScalar.cast .Usize rp.wots_chains).val = rp.wots_chains.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
  have hj_cast : (UScalar.cast .U8 j).val = j.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U8_numBits_eq, Nat.mod_eq_of_lt (by omega)]
  have ht_cast : (UScalar.cast .U32 rp.wots_steps).val = rp.wots_steps.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt (by scalar_tac)]
  step as ⟨lgw, hlgw⟩
  step as ⟨l, hl⟩
  have hlgw_v : lgw.val = rp.wots_bits.val := by rw [hlgw, hlgw_cast]
  have hl_v : l.val = rp.wots_chains.val := by rw [hl, hl_cast]
  have hllgw_v : l.val * lgw.val ≤ 256 := by rw [hl_v, hlgw_v]; exact hllgw
  apply spec_bind (words_spec cd)
  intro cw hcw
  apply spec_bind (wots_sum_all_refines cd cw hcw l lgw (by omega) (by omega) hllgw_v)
  intro i hi
  step as ⟨i1, hi1⟩
  have hsteps : i.val = BSlhDsa128.steps (toSpec rp) (rawDigits (toSpec rp) (b_slh_dsa_128.toBytes cd.val)) := by
    rw [steps_rawDigits, toSpec, hi]; simp [hlgw_v, hl_v]
  have hT : i1.val = (toSpec rp).T := by rw [hi1, ht_cast]; rfl
  split
  · rename_i hne
    simp only [spec_ok]
    have hne' : BSlhDsa128.steps (toSpec rp) (rawDigits (toSpec rp) (b_slh_dsa_128.toBytes cd.val)) ≠ (toSpec rp).T := by
      intro heq
      have heq_u : i = i1 := by apply UScalar.eq_of_val_eq; omega
      exact (bne_iff_ne.mp hne) heq_u
    simp [BSlhDsa128.digits, hne']
  · rename_i heq_b
    have heq' : BSlhDsa128.steps (toSpec rp) (rawDigits (toSpec rp) (b_slh_dsa_128.toBytes cd.val)) = (toSpec rp).T := by
      have : i.val = i1.val := by simpa using heq_b
      rw [← hsteps, ← hT, this]
    have hdig : BSlhDsa128.digits (toSpec rp) (b_slh_dsa_128.toBytes cd.val) =
        some (rawDigits (toSpec rp) (b_slh_dsa_128.toBytes cd.val)) := by
      simp [BSlhDsa128.digits, heq']
    rw [hdig]
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨s, index_mut_back, hs_raw, hs_len, hback_w⟩
    step as ⟨r, try_from_back, hr_raw, hback_r⟩
    step as ⟨a, unwrap_back, ha_raw, hback_u⟩
    step as ⟨i4, hi4⟩
    apply spec_bind (set_adrs2_toBytes a b_slh_dsa_128.hash.WOTS_HASH i4 g)
    intro a1 ⟨ha1X, ha1Y⟩
    have hWH : b_slh_dsa_128.hash.WOTS_HASH.val = 0 := by unfold b_slh_dsa_128.hash.WOTS_HASH; rfl
    have ha_val : a.val = s.val := by rw [ha_raw]; simp
    have haX16 : (halfX a).take 16 = seed := by
      rw [halfX, ha_val, hs_raw, list_slice_eq, hi3, hi2, toBytes_array_take,
        toBytes_array_take, List.take_take, Nat.min_eq_left (by omega), List.take_take, Nat.min_eq_left (by omega)]
      simpa [workX, List.take_take] using hseedX
    have haY16 : (halfY a).take 16 = seed := by
      rw [halfY, ha_val, hs_raw, list_slice_eq, hi3, hi2, show 2 * 76 = 152 from rfl,
        List.drop_zero, Nat.sub_zero, toBytes_array_drop, toBytes_array_take]
      have : ((b_slh_dsa_128.toBytes work.val).take 152).drop 76 = workY work := by
        rw [workY, BSlhDsa128.slice, List.drop_take]
      rw [this]; exact hseedY
    have ha1_preX : wotsHalfPre (halfX a1) seed j.val g.val := by
      apply wotsHalfPre_of_adrs hseed
      have := congrArg (List.take 28) ha1X
      have h28 : ((halfX a).take 16 ++ (be b_slh_dsa_128.hash.WOTS_HASH.val 1 ++ be i4.val 1 ++
          be g.val 5 ++ be 0 1 ++ be 0 4)).length = 28 := by
        rw [List.length_append, haX16, hseed]; simp [be_length]
      have hha1X : b_slh_dsa_128.toBytes (a1.val.take 76) = halfX a1 := rfl
      have hhaX16 : b_slh_dsa_128.toBytes (a.val.take 16) = (halfX a).take 16 := by
        rw [halfX, toBytes_array_take, toBytes_array_take, List.take_take, Nat.min_eq_left (by omega)]
      rw [hha1X, hhaX16, List.take_left' h28, haX16, hWH, hi4, hj_cast] at this
      exact this
    have ha1_preY : wotsHalfPre (halfY a1) seed j.val g.val := by
      apply wotsHalfPre_of_adrs hseed
      have := congrArg (List.take 28) ha1Y
      have h28 : ((halfY a).take 16 ++ (be b_slh_dsa_128.hash.WOTS_HASH.val 1 ++ be i4.val 1 ++
          be g.val 5 ++ be 0 1 ++ be 0 4)).length = 28 := by
        rw [List.length_append, haY16, hseed]; simp [be_length]
      have hha1Y : b_slh_dsa_128.toBytes (a1.val.drop 76) = halfY a1 := rfl
      have hhaY16 : b_slh_dsa_128.toBytes ((a.val.drop 76).take 16) = (halfY a).take 16 := by
        rw [halfY, toBytes_array_take]
      rw [hha1Y, hhaY16, List.take_left' h28, haY16, hWH, hi4, hj_cast] at this
      exact this
    set work1 := index_mut_back (try_from_back (unwrap_back a1)) with hwork1_def
    have hwork1_bytes : b_slh_dsa_128.toBytes work1.val =
        b_slh_dsa_128.toBytes a1.val ++ workBuf work := by
      rw [hwork1_def, hback_w, hback_u, hback_r, toBytes_setSlice! _ _ _ (by simp),
        BSlhDsa128.Loop.writeAt, List.take_zero, List.nil_append, workBuf]; simp
    have ha1l : (b_slh_dsa_128.toBytes a1.val).length = 152 := by simp
    have hwork1X : workX work1 = halfX a1 := by
      rw [workX, halfX, hwork1_bytes, List.take_append_of_le_length (by omega), toBytes_array_take]
    have hwork1Y : workY work1 = halfY a1 := by
      rw [workY, halfY, hwork1_bytes, BSlhDsa128.slice, List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), toBytes_array_drop]
    have hwork1B : workBuf work1 = workBuf work := by
      rw [workBuf, hwork1_bytes, List.drop_left' ha1l]
    have hwork1_preX : wotsHalfPre (workX work1) seed j.val g.val := by rwa [hwork1X]
    have hwork1_preY : wotsHalfPre (workY work1) seed j.val g.val := by rwa [hwork1Y]
    -- Split on `(lgw.val, l.val)`
    split
    · rename_i hlgw4
      split
      · rename_i hl32
        have hpw : (toSpec rp).w = 16 := by simp [Params.w, toSpec, ← hlgw_v, hlgw4]
        rw [hN_eq]
        step as ⟨i5, hi5⟩
        step as ⟨i6, hi6⟩
        step as ⟨i7, hi7⟩
        step as ⟨s2, hs2, hs2l⟩
        have hs2_256 : s2.length = 256 := by omega
        step as ⟨r2, hr2⟩
        step as ⟨a2, ha2⟩
        step as ⟨i8, hi8⟩
        apply spec_bind (wots_word16_spec (toSpec rp) hpw seed j.val g.val hseed 0#usize (by decide)
          work1 a2 i8 hwork1_preX hwork1_preY)
        intro work2 ⟨hx2, hy2, hpre2, hsl2⟩
        step as ⟨i9, hi9⟩
        step as ⟨i10, hi10⟩
        step as ⟨i11, hi11⟩
        step as ⟨s3, hs3, hs3l⟩
        have hs3_256 : s3.length = 256 := by omega
        step as ⟨r3, hr3⟩
        step as ⟨a3, ha3⟩
        step as ⟨i12, hi12⟩
        apply spec_bind (wots_word16_spec (toSpec rp) hpw seed j.val g.val hseed 16#usize (by decide)
          work2 a3 i12 hx2 hy2)
        intro work3 ⟨hx3, hy3, hpre3, hsl3⟩
        simp only [spec_ok]
        have hkeep_pre : (workBuf work3).take 28 = (workBuf work).take 28 := by
          have := congrArg (List.take 28) hpre3
          rw [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at this
          rw [show 28 + 16 * (0#usize).val = 28 from rfl] at hpre2
          rw [this, hpre2, hwork1B]
        have hkeep_first : BSlhDsa128.slice (workBuf work3) 28 256 = BSlhDsa128.slice (workBuf work2) 28 256 := by
          rw [BSlhDsa128.Loop.slice_eq, BSlhDsa128.Loop.slice_eq,
            show 28 + 256 = 28 + 16 * (16#usize).val from rfl, hpre3]
        have ha2_val : a2.val = s2.val := by
          have := ha2; rw [hr2] at this; rw [core.result.Result.Ok.inj this.symm]; simp
        have ha3_val : a3.val = s3.val := by
          have := ha3; rw [hr3] at this; rw [core.result.Result.Ok.inj this.symm]; simp
        have ha2_bytes : b_slh_dsa_128.toBytes a2.val =
            BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o.val + 4) 256 := by
          rw [ha2_val, hs2, list_slice_eq, hi7, hi6, hi5, toBytes_slice]; simp [BSlhDsa128.slice]
        have ha3_bytes : b_slh_dsa_128.toBytes a3.val =
            BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o.val + 4 + 256) 256 := by
          rw [ha3_val, hs3, list_slice_eq, hi11, hi10, hi9, hi6, hi5, toBytes_slice]
          simp [BSlhDsa128.slice]
        have hi8_val : i8.val = bitsAt (digest40 cd) (64 * 0) 64 := by
          rw [← hcw 0 (by omega), getElem!_pos cw.val 0 (by simp), hi8]
        have hi12_val : i12.val = bitsAt (digest40 cd) (64 * 1) 64 := by
          rw [← hcw 1 (by omega), getElem!_pos cw.val 1 (by simp), hi12]
        have hraw : rawDigits (toSpec rp) (b_slh_dsa_128.toBytes cd.val) =
            (List.range 16).map (nibble i8) ++ (List.range 16).map (nibble i12) := by
          apply List.ext_getElem
          · simp [rawDigits, toSpec, ← hl_v, hl32]
          · intro idx h1 h2
            simp only [rawDigits, toSpec, ← hl_v, hl32, ← hlgw_v, hlgw4, List.getElem_map,
              List.getElem_range, List.length_map, List.length_range] at h1 ⊢
            by_cases h16 : idx < 16
            · rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range,
                nibble_word cd i8 0 (by omega) hi8_val idx h16]
              simp
            · rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
              rw [nibble_word cd i12 1 (by omega) hi12_val (idx - 16) (by omega),
                show 16 * 1 + (idx - 16) = idx by omega]
        refine ⟨rfl, ?_, ?_, hkeep_pre, ?_⟩
        · have := congrArg (List.take 16) hx3.1
          rw [List.take_take, Nat.min_eq_left (by omega), List.append_assoc, List.append_assoc,
            List.take_left' hseed] at this
          exact this
        · have := congrArg (List.take 16) hy3.1
          rw [List.take_take, Nat.min_eq_left (by omega), List.append_assoc, List.append_assoc,
            List.take_left' hseed] at this
          exact this
        · have h512 : 16 * rp.wots_chains.val = 512 := by omega
          rw [show 28 + 16 * (0#usize).val = 28 from rfl] at hsl2
          rw [h512, show (512 : Nat) = 256 + 256 from rfl, BSlhDsa128.slice, List.take_add,
            ← BSlhDsa128.slice, List.drop_drop, ← BSlhDsa128.slice, hkeep_first]
          rw [hsl2, show 28 + 256 = 28 + 16 * (16#usize).val from rfl, hsl3, hraw, chainEnds_append,
            List.flatten_append]
          have hlen16 : ((List.range 16).map (nibble i8)).length = 16 := by simp
          rw [hlen16, Nat.zero_add, show (16#usize).val = 16 from rfl, show (0#usize).val = 0 from rfl]
          congr 1
          · congr 1
            have hdrop_eq : BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o.val + 4) 256 =
                (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o.val + 4) (256 + 256)).take 256 := by
              rw [BSlhDsa128.slice, BSlhDsa128.slice, List.take_take, Nat.min_eq_left (by omega)]
            rw [ha2_bytes]
            clear hsl2 hsl3 hkeep_first hkeep_pre hpre2 hpre3 hx2 hy2 hx3 hy3
            -- Both `chainEnds` read only the first `16 * 16 = 256` bytes
            suffices ∀ (cs : List Nat) (b1 b2 : Bytes) (st : Nat),
                b1.take (16 * cs.length) = b2.take (16 * cs.length) →
                (BSlhDsa128.chainEnds (toSpec rp) seed j.val g.val cs b1 st).val =
                  (BSlhDsa128.chainEnds (toSpec rp) seed j.val g.val cs b2 st).val by
              exact this _ _ _ _ (by
                rw [hdrop_eq, List.length_map, List.length_range, List.take_take, Nat.min_eq_left (by omega)])
            intro cs
            induction cs with
            | nil => intros; rfl
            | cons c cs ih =>
              intro b1 b2 st hb
              simp only [BSlhDsa128.chainEnds, Traced.val_bind, Traced.val_pure]
              have ht16 : b1.take 16 = b2.take 16 := by
                have := congrArg (List.take 16) hb
                simp only [List.length_cons, List.take_take] at this
                rwa [Nat.min_eq_left (by omega)] at this
              have hd16 : (b1.drop 16).take (16 * cs.length) = (b2.drop 16).take (16 * cs.length) := by
                have := congrArg (List.drop 16) hb
                simp only [List.length_cons, List.drop_take] at this
                rwa [show 16 * (cs.length + 1) - 16 = 16 * cs.length by omega] at this
              rw [ht16, ih _ _ _ hd16]
          · congr 2
            rw [ha3_bytes, BSlhDsa128.slice, BSlhDsa128.slice, List.drop_take, List.drop_drop,
              show 16 * 16 = 256 from rfl, show 256 + 256 - 256 = 256 from rfl]
      · rename_i hnl32
        have hi2_76 : i2 = 76#usize := by apply UScalar.eq_of_val_eq; exact hi2
        rw [hi2_76]
        apply spec_mono (wots_layer_generic_tail rp seed hseed work1 sig o j g cd cw lgw l hlgw_v hl_v
          (by omega) (by omega) (by omega) hllgw_v hcw (by omega) hwork1_preX hwork1_preY)
        rintro ⟨b, work2⟩ ⟨hb, hx2, hy2, hpre2, hacc2⟩
        rw [hwork1B] at hpre2
        rw [hl_v] at hacc2
        exact ⟨hb, hx2, hy2, hpre2, hacc2⟩
    · rename_i hnlgw4
      have hi2_76 : i2 = 76#usize := by apply UScalar.eq_of_val_eq; exact hi2
      rw [hi2_76, wots_layer_loop1_eq_loop0]
      apply spec_mono (wots_layer_generic_tail rp seed hseed work1 sig o j g cd cw lgw l hlgw_v hl_v
        (by omega) (by omega) (by omega) hllgw_v hcw (by omega) hwork1_preX hwork1_preY)
      rintro ⟨b, work2⟩ ⟨hb, hx2, hy2, hpre2, hacc2⟩
      rw [hwork1B] at hpre2
      rw [hl_v] at hacc2
      exact ⟨hb, hx2, hy2, hpre2, hacc2⟩

end BSlhDsa128.Refine
