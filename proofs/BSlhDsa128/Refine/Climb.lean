import BSlhDsa128.Refine.Wots
import BSlhDsa128.Theorems.Shape
import BSlhDsa128.Theorems.Fors

/-! # Refinement: Merkle climb, FORS trees, and hypertree layers

Proves total correctness of `bin_levels_loop`, `bin_levels`, `climb_bin_tail`, `climb_loop`, `climb`,
`fors_tree15`, `fors_tree`, and `layer` of `verify/src/lib.rs` against `BSlhDsa128.climb`, `BSlhDsa128.climbTop`,
`BSlhDsa128.forsTops`, and `BSlhDsa128.layers`, under range and buffer hypotheses that the calls from `verify` meet (the
proof of `BSlhDsa128.Refine.verify_refines` discharges them). -/

open Aeneas Aeneas.Std Result WP

set_option linter.concreteInstances false

namespace BSlhDsa128.Refine

/-! ### Pure Merkle / climb / address helpers -/

/-- Address family `adrs` shares the 23-byte tweaked-hash prefix `pre23` (seed + type + layer + index)
for every level `< 256` and node index `< 2^32`. Holds for both `treeAdrs j tr` and `forsAdrs g0`. -/
def adrsPre (adrs : Nat → Nat → Adrs) (seed pre23 : Bytes) : Prop :=
  ∀ lv m, lv < 256 → m < 2 ^ 32 →
    tweakInput seed (adrs lv m) [] = pre23 ++ be lv 1 ++ be m 4

theorem adrsPre_input {adrs : Nat → Nat → Adrs} {seed pre23 : Bytes} (h : adrsPre adrs seed pre23)
    {lv m : Nat} (hlv : lv < 256) (hm : m < 2 ^ 32) (payload : Bytes) :
    pre23 ++ be lv 1 ++ be m 4 ++ payload = tweakInput seed (adrs lv m) payload := by
  have h0 := h lv m hlv hm
  rw [← h0, tweakInput, tweakInput, List.append_nil]

theorem adrsPre_tree (seed : Bytes) (j tr : Nat) :
    adrsPre (treeAdrs j tr) seed (seed ++ be 2 1 ++ be j 1 ++ be tr 5) := by
  intro lv m _ _
  simp [treeAdrs, tweakInput, Adrs.encode, Adrs.fields, List.append_assoc]

theorem adrsPre_fors (seed : Bytes) (g0 : Nat) :
    adrsPre (forsAdrs g0) seed (seed ++ be 3 1 ++ be 0 1 ++ be g0 5) := by
  intro lv m _ _
  simp [forsAdrs, tweakInput, Adrs.encode, Adrs.fields, List.append_assoc]

theorem climb_append [HashModel] (seed : Bytes) (adrs : Nat → Nat → Adrs) (bs1 bs2 : List Nat) :
    ∀ (t pos : Nat) (node path : Bytes),
      (BSlhDsa128.climb seed adrs (bs1 ++ bs2) t pos node path).val =
        (BSlhDsa128.climb seed adrs bs2 (t + bs1.length) (pos / 2 ^ bs1.sum)
          (BSlhDsa128.climb seed adrs bs1 t pos node path).val (path.drop (pathLen bs1))).val := by
  induction bs1 with
  | nil =>
    intro t pos node path
    simp [BSlhDsa128.climb, pathLen]
  | cons b bs ih =>
    intro t pos node path
    simp only [List.cons_append, BSlhDsa128.climb, Traced.val_bind, List.length_cons, List.sum_cons,
      pathLen, List.map_cons, List.sum_cons]
    rw [ih (t + 1) (pos / 2 ^ b) _ (path.drop (16 * (2 ^ b - 1)))]
    rw [show t + 1 + bs.length = t + (bs.length + 1) by omega,
      Nat.div_div_eq_div_mul, ← Nat.pow_add, List.drop_drop]
    rfl

theorem climb_path_congr [HashModel] (seed : Bytes) (adrs : Nat → Nat → Adrs) :
    ∀ (bs : List Nat) (t pos : Nat) (node p1 p2 : Bytes),
      p1.take (pathLen bs) = p2.take (pathLen bs) →
      (BSlhDsa128.climb seed adrs bs t pos node p1).val = (BSlhDsa128.climb seed adrs bs t pos node p2).val
  | [], _, _, _, _, _, _ => rfl
  | b :: bs, t, pos, node, p1, p2, h => by
    simp only [BSlhDsa128.climb, Traced.val_bind]
    have hlen : pathLen (b :: bs) = 16 * (2 ^ b - 1) + pathLen bs := by
      simp [pathLen]
    rw [hlen] at h
    have htake : p1.take (16 * (2 ^ b - 1)) = p2.take (16 * (2 ^ b - 1)) := by
      have := congrArg (List.take (16 * (2 ^ b - 1))) h
      simp only [List.take_take] at this
      rwa [Nat.min_eq_left (by omega)] at this
    have hdrop : (p1.drop (16 * (2 ^ b - 1))).take (pathLen bs) =
        (p2.drop (16 * (2 ^ b - 1))).take (pathLen bs) := by
      have := congrArg (List.drop (16 * (2 ^ b - 1))) h
      simp only [List.drop_take] at this
      rwa [Nat.add_sub_cancel_left] at this
    rw [htake]
    exact climb_path_congr seed adrs bs (t + 1) (pos / 2 ^ b) _ _ _ hdrop

theorem climb_one_bin [HashModel] (seed : Bytes) (adrs : Nat → Nat → Adrs)
    (t pos : Nat) (node path : Bytes) :
    (BSlhDsa128.climb seed adrs [1] t pos node path).val =
      (BSlhDsa128.th seed (adrs (t + 1) (pos / 2)) (withNode (path.take 16) node (pos % 2))).val := by
  simp [BSlhDsa128.climb, Traced.val_bind, Traced.val_pure]

theorem climb_one_quat [HashModel] (seed : Bytes) (adrs : Nat → Nat → Adrs)
    (t pos : Nat) (node path : Bytes) :
    (BSlhDsa128.climb seed adrs [2] t pos node path).val =
      (BSlhDsa128.th seed (adrs (t + 1) (pos / 4)) (withNode (path.take 48) node (pos % 4))).val := by
  simp [BSlhDsa128.climb, Traced.val_bind, Traced.val_pure]

theorem climb_rep1_succ [HashModel] (seed : Bytes) (adrs : Nat → Nat → Adrs)
    (k t pos : Nat) (node path : Bytes) :
    (BSlhDsa128.climb seed adrs (List.replicate (k + 1) 1) t pos node path).val =
      (BSlhDsa128.th seed (adrs (t + k + 1) (pos / 2 ^ (k + 1)))
        (withNode (BSlhDsa128.slice path (16 * k) 16)
          (BSlhDsa128.climb seed adrs (List.replicate k 1) t pos node path).val
          (pos / 2 ^ k % 2))).val := by
  rw [List.replicate_succ', climb_append, climb_one_bin]
  simp only [List.length_replicate, List.sum_replicate_nat, Nat.mul_one, pathLen_replicate,
    Nat.pow_one, Nat.add_one_sub_one, Nat.mul_one, Nat.mul_comm k 16, Nat.div_div_eq_div_mul,
    ← Nat.pow_succ, BSlhDsa128.slice]

theorem climb_rep2_succ [HashModel] (seed : Bytes) (adrs : Nat → Nat → Adrs)
    (k t pos : Nat) (node path : Bytes) :
    (BSlhDsa128.climb seed adrs (List.replicate (k + 1) 2) t pos node path).val =
      (BSlhDsa128.th seed (adrs (t + k + 1) (pos / 4 ^ (k + 1)))
        (withNode (BSlhDsa128.slice path (48 * k) 48)
          (BSlhDsa128.climb seed adrs (List.replicate k 2) t pos node path).val
          (pos / 4 ^ k % 4))).val := by
  rw [List.replicate_succ', climb_append, climb_one_quat]
  simp only [List.length_replicate, List.sum_replicate_nat, pathLen_replicate]
  have h4k : (2 : Nat) ^ (k * 2) = 4 ^ k := by rw [Nat.mul_comm, Nat.pow_mul]
  have h48 : k * (16 * (2 ^ 2 - 1)) = 48 * k := by omega
  rw [h4k, h48, Nat.div_div_eq_div_mul, ← Nat.pow_succ, BSlhDsa128.slice]

private theorem withNode_two_zero' (sib node : Bytes) : withNode sib node 0 = node ++ sib := by
  simp [withNode]

private theorem withNode_two_one' (sib node : Bytes) (hs : sib.length = 16) :
    withNode sib node 1 = sib ++ node := by
  unfold withNode
  rw [show 16 * 1 = 16 from rfl, List.take_of_length_le hs.le, List.drop_eq_nil_of_le hs.le, List.append_nil]

private theorem write_node_then_sib_top (buf w sib : Bytes) (bo top : Nat)
    (htop : top = 0 ∨ top = 1) (hbo : bo + 48 ≤ buf.length)
    (hw16 : 16 ≤ w.length) (hw32 : w.length ≤ 32) (hsib : sib.length = 16) :
    let out1 := BSlhDsa128.Loop.writeAt buf (bo + 16 * top) w
    let out2 := BSlhDsa128.Loop.writeAt out1 (bo + 16 * (1 - top)) sib
    out2.take bo = buf.take bo ∧
    BSlhDsa128.slice out2 bo 32 = withNode sib (w.take 16) top := by
  have h1l : (BSlhDsa128.Loop.writeAt buf (bo + 16 * top) w).length = buf.length :=
    BSlhDsa128.Loop.writeAt_length _ _ _ (by omega)
  constructor
  · rw [BSlhDsa128.Loop.take_writeAt _ _ _ _ (by omega) (by omega),
      BSlhDsa128.Loop.take_writeAt _ _ _ _ (by omega) (by omega)]
  · rw [show (32 : Nat) = 16 + 16 from rfl, BSlhDsa128.slice, List.take_add, ← BSlhDsa128.slice, List.drop_drop, ← BSlhDsa128.slice]
    rcases htop with rfl | rfl
    · simp only [Nat.mul_zero, Nat.add_zero] at h1l
      simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero, Nat.mul_one, withNode_two_zero']
      have hL : BSlhDsa128.slice (BSlhDsa128.Loop.writeAt (BSlhDsa128.Loop.writeAt buf bo w) (bo + 16) sib) bo 16 = w.take 16 := by
        rw [BSlhDsa128.Loop.slice_writeAt_before _ _ _ _ _ (by omega) (by omega),
          BSlhDsa128.Loop.slice_writeAt _ _ _ _ hw16 (by omega)]
      have hR : BSlhDsa128.slice (BSlhDsa128.Loop.writeAt (BSlhDsa128.Loop.writeAt buf bo w) (bo + 16) sib) (bo + 16) 16 = sib := by
        rw [BSlhDsa128.Loop.slice_writeAt _ _ _ _ (by omega) (by omega), List.take_of_length_le hsib.le]
      rw [hL, hR]
    · simp only [Nat.mul_one] at h1l
      simp only [Nat.mul_one, Nat.sub_self, Nat.mul_zero, Nat.add_zero, withNode_two_one' _ _ hsib]
      have hL : BSlhDsa128.slice (BSlhDsa128.Loop.writeAt (BSlhDsa128.Loop.writeAt buf (bo + 16) w) bo sib) bo 16 = sib := by
        rw [BSlhDsa128.Loop.slice_writeAt _ _ _ _ (by omega) (by omega), List.take_of_length_le hsib.le]
      have hR : BSlhDsa128.slice (BSlhDsa128.Loop.writeAt (BSlhDsa128.Loop.writeAt buf (bo + 16) w) bo sib) (bo + 16) 16 = w.take 16 := by
        rw [BSlhDsa128.Loop.slice_writeAt_after _ _ _ _ _ (by omega) (by omega),
          BSlhDsa128.Loop.slice_writeAt _ _ _ _ hw16 (by omega)]
      rw [hL, hR]

/-! ### 1. `bin_levels_loop` and `bin_levels` -/

/-- `bin_levels_loop` climbs in pairs (`k → k + 2`) while `k + 2 ≤ count`, maintaining the alternating
buffer invariant against `BSlhDsa128.climb` on `List.replicate k 1`. -/
theorem bin_levels_loop_spec [HashModel] (seed pre23 : Bytes) (adrs : Nat → Nat → Adrs)
    (hadrs : adrsPre adrs seed pre23) (curSib curNode : Bytes)
    (hcs : curSib.length = 16)
    (xy : Array U8 152#usize) (sibs : Slice U8) (node : U64) (t count k : Usize)
    (ht1 : 1 ≤ t.val) (htc : t.val + count.val < 256) (hnode : node.val < 2 ^ 32)
    (hsibs : 16 * count.val ≤ sibs.length) (hk : k.val ≤ count.val)
    (hx : (halfX xy).take 23 = pre23) (hy : (halfY xy).take 23 = pre23)
    (hhold :
      let allSibs := curSib ++ BSlhDsa128.slice (b_slh_dsa_128.toBytes sibs.val) 0 (16 * count.val)
      BSlhDsa128.slice (BSlhDsa128.Loop.hold (t.val + k.val) (halfX xy) (halfY xy)) 28 32 =
        withNode (BSlhDsa128.slice allSibs (16 * k.val) 16)
          (BSlhDsa128.climb seed adrs (List.replicate k.val 1) (t.val - 1) node.val curNode allSibs).val
          (node.val / 2 ^ k.val % 2))
    (node_cur : U64) (hnc : node_cur.val = node.val / 2 ^ k.val) :
    b_slh_dsa_128.bin_levels_loop xy sibs node_cur t count k ⦃ (xy1, node1, k1) =>
      let allSibs := curSib ++ BSlhDsa128.slice (b_slh_dsa_128.toBytes sibs.val) 0 (16 * count.val)
      k1.val ≤ count.val ∧ count.val < k1.val + 2 ∧
      node1.val = node.val / 2 ^ k1.val ∧
      (halfX xy1).take 23 = pre23 ∧
      (halfY xy1).take 23 = pre23 ∧
      BSlhDsa128.slice (BSlhDsa128.Loop.hold (t.val + k1.val) (halfX xy1) (halfY xy1)) 28 32 =
        withNode (BSlhDsa128.slice allSibs (16 * k1.val) 16)
          (BSlhDsa128.climb seed adrs (List.replicate k1.val 1) (t.val - 1) node.val curNode allSibs).val
          (node.val / 2 ^ k1.val % 2) ⦄ := by
  have hmaxs : sibs.length ≤ Usize.max := sibs.property
  set allSibs := curSib ++ BSlhDsa128.slice (b_slh_dsa_128.toBytes sibs.val) 0 (16 * count.val) with hall_def
  have hslice_all : ∀ j < count.val,
      BSlhDsa128.slice (b_slh_dsa_128.toBytes sibs.val) (16 * j) 16 = BSlhDsa128.slice allSibs (16 * (j + 1)) 16 := by
    intro j hj
    have hd_nil : curSib.drop (16 * (j + 1)) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hall_def, BSlhDsa128.slice, BSlhDsa128.slice, List.drop_append, hcs, hd_nil, List.nil_append,
      show 16 * (j + 1) - 16 = 16 * j by omega, BSlhDsa128.slice, List.drop_zero,
      List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  unfold b_slh_dsa_128.bin_levels_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, k') => count.val - k'.val)
    (inv := fun (xy1, node1, k1) =>
      k1.val ≤ count.val ∧ node1.val = node.val / 2 ^ k1.val ∧
      (halfX xy1).take 23 = pre23 ∧ (halfY xy1).take 23 = pre23 ∧
      BSlhDsa128.slice (BSlhDsa128.Loop.hold (t.val + k1.val) (halfX xy1) (halfY xy1)) 28 32 =
        withNode (BSlhDsa128.slice allSibs (16 * k1.val) 16)
          (BSlhDsa128.climb seed adrs (List.replicate k1.val 1) (t.val - 1) node.val curNode allSibs).val
          (node.val / 2 ^ k1.val % 2))
  · rintro ⟨xy1, node1, k1⟩ ⟨hk1, hnode1, hx1, hy1, hhold1⟩
    dsimp only
    unfold b_slh_dsa_128.bin_levels_loop.body
    rw [hN_eq]
    step as ⟨i, hi⟩
    split
    · rename_i hle
      have hi_le : k1.val + 2 ≤ count.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      apply spec_bind (bin_pair_spec xy1 sibs i1 node1 i2 (by omega) (by scalar_tac))
      rintro ⟨node2, xy2⟩ ⟨hnode2, hx2, hy2, hhold2⟩
      change ok (ControlFlow.cont (xy2, node2, i)) ⦃ _ => _ ⦄
      rw [spec_ok]
      refine ⟨by omega, ?_, by rw [hx2, hx1], by rw [hy2, hy1], ?_, by dsimp only; omega⟩
      · rw [hnode2, hnode1, hi, Nat.div_div_eq_div_mul, Nat.pow_add]
      · have hhold_pre1 : (BSlhDsa128.Loop.hold i2.val (halfX xy1) (halfY xy1)).take 23 = pre23 := by
          unfold BSlhDsa128.Loop.hold; split <;> assumption
        have hhold_pre2 : (BSlhDsa128.Loop.hold (i2.val + 1) (halfX xy1) (halfY xy1)).take 23 = pre23 := by
          unfold BSlhDsa128.Loop.hold; split <;> assumption
        have hn1_2 : node1.val / 2 = node.val / 2 ^ (k1.val + 1) := by
          rw [hnode1, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
        have hn1_4 : node1.val / 4 = node.val / 2 ^ (k1.val + 2) := by
          rw [hnode1, Nat.div_div_eq_div_mul, Nat.pow_add]
        have hn1_2_lt : node.val / 2 ^ (k1.val + 1) < 2 ^ 32 :=
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hnode
        have hn1_4_lt : node.val / 2 ^ (k1.val + 2) < 2 ^ 32 :=
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hnode
        have hh1 : trunc (pre23 ++ be (i2.val % 256) 1 ++ be (node1.val / 2 % 2 ^ 32) 4 ++
            BSlhDsa128.slice (BSlhDsa128.Loop.hold i2.val (halfX xy1) (halfY xy1)) 28 32) =
            (BSlhDsa128.climb seed adrs (List.replicate (k1.val + 1) 1) (t.val - 1) node.val curNode allSibs).val := by
          rw [hi2, hhold1, Nat.mod_eq_of_lt (by omega), hn1_2, Nat.mod_eq_of_lt hn1_2_lt,
            adrsPre_input hadrs (by omega) hn1_2_lt]
          conv_rhs => rw [climb_rep1_succ]
          rw [show t.val - 1 + k1.val + 1 = t.val + k1.val by omega]
          rfl
        have hh2 : trunc (pre23 ++ be ((i2.val + 1) % 256) 1 ++ be (node1.val / 4 % 2 ^ 32) 4 ++
            withNode (BSlhDsa128.slice (b_slh_dsa_128.toBytes sibs.val) i1.val 16)
              (BSlhDsa128.climb seed adrs (List.replicate (k1.val + 1) 1) (t.val - 1) node.val curNode allSibs).val
              (node1.val / 2 % 2)) =
            (BSlhDsa128.climb seed adrs (List.replicate (k1.val + 2) 1) (t.val - 1) node.val curNode allSibs).val := by
          rw [hi1, Nat.mul_comm k1.val 16, hslice_all k1.val (by omega), hi2,
            Nat.mod_eq_of_lt (by omega), hn1_2, hn1_4, Nat.mod_eq_of_lt hn1_4_lt,
            adrsPre_input hadrs (by omega) hn1_4_lt]
          conv_rhs => rw [show k1.val + 2 = (k1.val + 1) + 1 by omega, climb_rep1_succ]
          rw [show t.val - 1 + (k1.val + 1) + 1 = t.val + k1.val + 1 by omega]
          rfl
        rw [hhold_pre1, hhold_pre2] at hhold2
        rw [hh1] at hhold2
        rw [hh2] at hhold2
        rw [hi, show t.val + (k1.val + 2) = i2.val + 2 by omega, hhold2, hi1,
          show k1.val * 16 + 16 = 16 * (k1.val + 1) by omega,
          hslice_all (k1.val + 1) (by omega), hn1_4]
    · rename_i hgt
      simp only [spec_ok]
      exact ⟨hk1, by scalar_tac, hnode1, hx1, hy1, hhold1⟩
  · exact ⟨hk, hnc, hx, hy, hhold⟩

/-- `bin_levels` climbs `count` inner binary levels (`t .. t + count - 1`), loading each next sibling
from `sibs[0 .. 16 * count]`. -/
theorem bin_levels_spec [HashModel] (seed pre23 : Bytes) (adrs : Nat → Nat → Adrs)
    (hadrs : adrsPre adrs seed pre23) (curSib curNode : Bytes)
    (hcs : curSib.length = 16)
    (xy : Array U8 152#usize) (sibs : Slice U8) (node : U64) (t count : Usize)
    (ht1 : 1 ≤ t.val) (htc : t.val + count.val < 256) (hnode : node.val < 2 ^ 32)
    (hsibs : 16 * count.val ≤ sibs.length)
    (hx : (halfX xy).take 23 = pre23) (hy : (halfY xy).take 23 = pre23)
    (hhold : BSlhDsa128.slice (BSlhDsa128.Loop.hold t.val (halfX xy) (halfY xy)) 28 32 =
      withNode curSib curNode (node.val % 2)) :
    b_slh_dsa_128.bin_levels xy sibs node t count ⦃ (node1, xy1) =>
      let allSibs := curSib ++ BSlhDsa128.slice (b_slh_dsa_128.toBytes sibs.val) 0 (16 * count.val)
      node1.val = node.val / 2 ^ count.val ∧
      (halfX xy1).take 23 = pre23 ∧
      (halfY xy1).take 23 = pre23 ∧
      BSlhDsa128.slice (BSlhDsa128.Loop.hold (t.val + count.val) (halfX xy1) (halfY xy1)) 28 32 =
        withNode (BSlhDsa128.slice allSibs (16 * count.val) 16)
          (BSlhDsa128.climb seed adrs (List.replicate count.val 1) (t.val - 1) node.val curNode allSibs).val
          (node.val / 2 ^ count.val % 2) ⦄ := by
  unfold b_slh_dsa_128.bin_levels
  have hmaxs : sibs.length ≤ Usize.max := sibs.property
  set allSibs := curSib ++ BSlhDsa128.slice (b_slh_dsa_128.toBytes sibs.val) 0 (16 * count.val) with hall_def
  have h0_sib : BSlhDsa128.slice allSibs 0 16 = curSib := by
    rw [hall_def, BSlhDsa128.slice, List.drop_zero, List.take_left' hcs]
  apply spec_bind (bin_levels_loop_spec seed pre23 adrs hadrs curSib curNode hcs xy sibs node t count
    0#usize ht1 htc hnode hsibs (by simp) hx hy
    (by
      change BSlhDsa128.slice (BSlhDsa128.Loop.hold (t.val + 0) (halfX xy) (halfY xy)) 28 32 =
        withNode (BSlhDsa128.slice allSibs (16 * 0) 16)
          (BSlhDsa128.climb seed adrs (List.replicate 0 1) (t.val - 1) node.val curNode allSibs).val (node.val / 2 ^ 0 % 2)
      simp only [Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one, List.replicate_zero,
        BSlhDsa128.climb, Traced.val_pure, h0_sib]
      exact hhold)
    node (by simp))
  rintro ⟨xy1, node1, k⟩ ⟨hk_le, hk_hi, hnode1, hx1, hy1, hhold1⟩
  change (if k < count then _ else ok (node1, xy1)) ⦃ _ => _ ⦄
  split
  · rename_i hlt
    have hk_eq : k.val + 1 = count.val := by scalar_tac
    rw [hN_eq]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    apply spec_mono (bin_level_spec xy1 sibs i node1 i1 (by omega))
    rintro ⟨node2, xy2⟩ ⟨hnode2, hx2, hy2, hhold2⟩
    have hhold_pre : (BSlhDsa128.Loop.hold i1.val (halfX xy1) (halfY xy1)).take 23 = pre23 := by
      unfold BSlhDsa128.Loop.hold; split <;> assumption
    have hn2 : node1.val / 2 = node.val / 2 ^ count.val := by
      rw [hnode1, Nat.div_div_eq_div_mul, ← Nat.pow_succ, show k.val.succ = count.val by omega]
    have hn2_lt : node.val / 2 ^ count.val < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hnode
    have hsib_last : BSlhDsa128.slice (b_slh_dsa_128.toBytes sibs.val) i.val 16 = BSlhDsa128.slice allSibs (16 * count.val) 16 := by
      conv_rhs =>
        rw [hall_def, BSlhDsa128.slice, List.drop_append, hcs,
          List.drop_eq_nil_of_le (by omega), List.nil_append,
          show 16 * count.val - 16 = 16 * k.val by omega, BSlhDsa128.slice, List.drop_zero,
          List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      rw [BSlhDsa128.slice, hi, Nat.mul_comm]
    refine ⟨by rw [hnode2, hn2], by rw [hx2, hx1], by rw [hy2, hy1], ?_⟩
    rw [show t.val + count.val = i1.val + 1 by omega, hhold2, hhold_pre, hi1, hhold1,
      Nat.mod_eq_of_lt (by omega), hn2, Nat.mod_eq_of_lt hn2_lt,
      adrsPre_input hadrs (by omega) hn2_lt, hsib_last, ← hall_def]
    conv_rhs => rw [← hk_eq, climb_rep1_succ]
    rw [show t.val - 1 + k.val + 1 = t.val + k.val by omega, hk_eq]
    rfl
  · rename_i hge
    simp only [spec_ok]
    have hk_eq : k.val = count.val := by scalar_tac
    rw [hk_eq] at hnode1 hhold1
    exact ⟨hnode1, hx1, hy1, hhold1⟩

/-! ### 2. `climb_bin_tail` -/

/-- `climb_bin_tail` runs `bin_levels` for `n - t` inner binary levels and `bin_top` for level `n`,
writing the 32-byte top digest at `out[o..o+32]` whose first 16 bytes are `BSlhDsa128.climb` over
`n - t + 1` binary levels. -/
theorem climb_bin_tail_spec [HashModel] (seed pre23 : Bytes) (adrs : Nat → Nat → Adrs)
    (hadrs : adrsPre adrs seed pre23) (curNode : Bytes) (_hcn : curNode.length = 16)
    (xy : Array U8 152#usize) (sig : Slice U8) (s : Usize) (node : U64) (t n : Usize)
    (out : Slice U8) (o : Usize)
    (ht1 : 1 ≤ t.val) (htn : t.val ≤ n.val) (hn256 : n.val < 256) (hnode : node.val < 2 ^ 32)
    (hsig : s.val + 16 * (n.val - t.val + 1) ≤ sig.length) (ho : o.val + 32 ≤ out.length)
    (hx : (halfX xy).take 23 = pre23) (hy : (halfY xy).take 23 = pre23)
    (hhold : BSlhDsa128.slice (BSlhDsa128.Loop.hold t.val (halfX xy) (halfY xy)) 28 32 =
      withNode (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) s.val 16) curNode (node.val % 2)) :
    b_slh_dsa_128.climb_bin_tail xy sig s node t n out o ⦃ (xy2, out1) =>
      (halfX xy2).take 23 = pre23 ∧
      (halfY xy2).take 23 = pre23 ∧
      out1.length = out.length ∧
      ∃ dg : Bytes, dg.length = 32 ∧
        dg.take 16 = (BSlhDsa128.climb seed adrs (List.replicate (n.val - t.val + 1) 1) (t.val - 1) node.val
          curNode (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) s.val (16 * (n.val - t.val + 1)))).val ∧
        b_slh_dsa_128.toBytes out1.val = BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes out.val) o.val dg ⦄ := by
  unfold b_slh_dsa_128.climb_bin_tail
  have hmaxs : sig.length ≤ Usize.max := sig.property
  rw [hN_eq]
  step as ⟨i, hi⟩
  step as ⟨s1, hs1, hs1l⟩
  step as ⟨i1, hi1⟩
  have hcurSib_len : (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) s.val 16).length = 16 :=
    slice_toBytes_len sig s.val 16 (by omega)
  have hall_eq : BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) s.val 16 ++
      BSlhDsa128.slice (b_slh_dsa_128.toBytes s1.val) 0 (16 * i1.val) =
      BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) s.val (16 * (n.val - t.val + 1)) := by
    rw [hs1, toBytes_array_drop, hi, BSlhDsa128.slice, BSlhDsa128.slice, BSlhDsa128.slice, List.drop_zero,
      show 16 * (n.val - t.val + 1) = 16 + 16 * i1.val by omega, List.take_add, List.drop_drop]
  apply spec_bind (bin_levels_spec seed pre23 adrs hadrs
    (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) s.val 16) curNode hcurSib_len xy s1 node t i1
    ht1 (by omega) hnode (by omega) hx hy hhold)
  rintro ⟨node1, xy1⟩ ⟨hnode1, hx1, hy1, hhold1⟩
  rw [hall_eq] at hhold1
  apply spec_bind (halves_spec xy1)
  rintro ⟨⟨x, y⟩, halves_back⟩ ⟨hx_raw, hy_raw, hback⟩
  step as ⟨i2, hi2⟩
  have hpar_lt : node.val / 2 ^ (n.val - t.val + 1) < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hnode
  have hpar_eq : node1.val / 2 = node.val / 2 ^ (n.val - t.val + 1) := by
    rw [hnode1, hi1, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  split
  · rename_i hodd
    have hn_odd : n.val % 2 = 1 := by scalar_tac
    apply spec_bind (bin_top_spec x n node1 out o ho)
    rintro ⟨x1, out1⟩ ⟨hx1_23, hout1, hout1_len⟩
    change ok (halves_back (x1, y), out1) ⦃ _ => _ ⦄
    rw [spec_ok]
    have hx1l : x1.val.length = 76 := by simp
    have hX : halfX (halves_back (x1, y)) = b_slh_dsa_128.toBytes x1.val := by
      simp only [halfX, hback, List.take_left' hx1l]
    have hY : halfY (halves_back (x1, y)) = b_slh_dsa_128.toBytes y.val := by
      simp only [halfY, hback, List.drop_left' hx1l]
    have hx_eq : b_slh_dsa_128.toBytes x.val = halfX xy1 := by rw [hx_raw]; rfl
    have hy_eq : b_slh_dsa_128.toBytes y.val = halfY xy1 := by rw [hy_raw]; rfl
    refine ⟨by rw [hX, hx1_23, hx_eq, hx1], by rw [hY, hy_eq, hy1], hout1_len, _, by simp, ?_, hout1⟩
    rw [show t.val + i1.val = n.val by omega, BSlhDsa128.Loop.hold_odd hn_odd] at hhold1
    rw [hx_eq, hx1, hhold1, Nat.mod_eq_of_lt hn256, hpar_eq, Nat.mod_eq_of_lt hpar_lt,
      adrsPre_input hadrs hn256 hpar_lt, hi1, climb_rep1_succ,
      show t.val - 1 + (n.val - t.val) + 1 = n.val by omega]
    rfl
  · rename_i hev
    have hn_ev : ¬ n.val % 2 = 1 := by scalar_tac
    apply spec_bind (bin_top_spec y n node1 out o ho)
    rintro ⟨y1, out1⟩ ⟨hy1_23, hout1, hout1_len⟩
    change ok (halves_back (x, y1), out1) ⦃ _ => _ ⦄
    rw [spec_ok]
    have hxl : x.val.length = 76 := by simp
    have hX : halfX (halves_back (x, y1)) = b_slh_dsa_128.toBytes x.val := by
      simp only [halfX, hback, List.take_left' hxl]
    have hY : halfY (halves_back (x, y1)) = b_slh_dsa_128.toBytes y1.val := by
      simp only [halfY, hback, List.drop_left' hxl]
    have hx_eq : b_slh_dsa_128.toBytes x.val = halfX xy1 := by rw [hx_raw]; rfl
    have hy_eq : b_slh_dsa_128.toBytes y.val = halfY xy1 := by rw [hy_raw]; rfl
    refine ⟨by rw [hX, hx_eq, hx1], by rw [hY, hy1_23, hy_eq, hy1], hout1_len, _, by simp, ?_, hout1⟩
    rw [show t.val + i1.val = n.val by omega, BSlhDsa128.Loop.hold_even hn_ev] at hhold1
    rw [hy_eq, hy1, hhold1, Nat.mod_eq_of_lt hn256, hpar_eq, Nat.mod_eq_of_lt hpar_lt,
      adrsPre_input hadrs hn256 hpar_lt, hi1, climb_rep1_succ,
      show t.val - 1 + (n.val - t.val) + 1 = n.val by omega]
    rfl

/-! ### 3. `climb_loop` and `climb` -/

/-- `climb_loop` climbs quaternary levels `1 .. q - 1` into offset 28 of the alternating buffer. -/
theorem climb_loop_spec [HashModel] (seed pre23 : Bytes) (adrs : Nat → Nat → Adrs)
    (hadrs : adrsPre adrs seed pre23) (leaf : Bytes)
    (xy : Array U8 152#usize) (sig : Slice U8) (so : Usize) (pos : U64) (q : Usize)
    (hq1 : 1 ≤ q.val) (hq256 : q.val < 256) (hpos : pos.val < 2 ^ 32)
    (hsig : so.val + 48 * (q.val - 1) ≤ sig.length)
    (hx : (halfX xy).take 23 = pre23) (hy : (halfY xy).take 23 = pre23)
    (hstart : BSlhDsa128.slice (halfX xy) 28 16 = leaf) :
    b_slh_dsa_128.climb_loop xy sig q pos so 1#usize ⦃ (xy1, node1, s1, t1) =>
      t1.val = q.val ∧
      s1.val = so.val + 48 * (q.val - 1) ∧
      node1.val = pos.val / 4 ^ (q.val - 1) ∧
      (halfX xy1).take 23 = pre23 ∧
      (halfY xy1).take 23 = pre23 ∧
      BSlhDsa128.slice (BSlhDsa128.Loop.hold q.val (halfX xy1) (halfY xy1)) 28 16 =
        (BSlhDsa128.climb seed adrs (List.replicate (q.val - 1) 2) 0 pos.val leaf
          (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) so.val (48 * (q.val - 1)))).val ⦄ := by
  have hmaxs : sig.length ≤ Usize.max := sig.property
  set path := BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) so.val (48 * (q.val - 1)) with hpath_def
  unfold b_slh_dsa_128.climb_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, _, t) => q.val - t.val)
    (inv := fun (xy1, node1, s1, t1) =>
      1 ≤ t1.val ∧ t1.val ≤ q.val ∧
      s1.val = so.val + 48 * (t1.val - 1) ∧
      node1.val = pos.val / 4 ^ (t1.val - 1) ∧
      (halfX xy1).take 23 = pre23 ∧ (halfY xy1).take 23 = pre23 ∧
      BSlhDsa128.slice (BSlhDsa128.Loop.hold t1.val (halfX xy1) (halfY xy1)) 28 16 =
        (BSlhDsa128.climb seed adrs (List.replicate (t1.val - 1) 2) 0 pos.val leaf path).val)
  · rintro ⟨xy1, node1, s1, t1⟩ ⟨ht1_lo, ht1_hi, hs1, hnode1, hx1, hy1, hhold1⟩
    dsimp only
    unfold b_slh_dsa_128.climb_loop.body
    rw [hN_eq]
    split
    · rename_i hlt
      have ht1_lt : t1.val < q.val := by scalar_tac
      step as ⟨i, hi⟩
      apply spec_bind (quat_level_spec xy1 sig s1 node1 t1 i (by omega) (by omega) (by omega))
      rintro ⟨node2, xy2⟩ ⟨hnode2, hx2, hy2, hhold2⟩
      step as ⟨i1, hi1⟩
      step as ⟨s2, hs2⟩
      step as ⟨t2, ht2⟩
      have hhold_pre : (BSlhDsa128.Loop.hold t1.val (halfX xy1) (halfY xy1)).take 23 = pre23 := by
        unfold BSlhDsa128.Loop.hold; split <;> assumption
      have hn2 : node1.val / 4 = pos.val / 4 ^ t1.val := by
        rw [hnode1, Nat.div_div_eq_div_mul, ← Nat.pow_succ, show (t1.val - 1).succ = t1.val by omega]
      have hn2_lt : pos.val / 4 ^ t1.val < 2 ^ 32 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hpos
      have hsib_eq : BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) s1.val 48 =
          BSlhDsa128.slice path (48 * (t1.val - 1)) 48 := by
        rw [hpath_def, BSlhDsa128.slice, BSlhDsa128.slice, BSlhDsa128.slice, List.drop_take, List.take_take, List.drop_drop,
          Nat.min_eq_left (by omega), hs1]
      refine ⟨by omega, by omega, by omega, by rw [hnode2, ht2, Nat.add_sub_cancel, hn2],
        by rw [hx2, hx1], by rw [hy2, hy1], ?_, by omega⟩
      rw [ht2, Nat.add_sub_cancel, ← hi, hhold2, hhold_pre, hhold1, Nat.mod_eq_of_lt (by omega),
        hn2, Nat.mod_eq_of_lt hn2_lt, adrsPre_input hadrs (by omega) hn2_lt, hsib_eq, hnode1,
        show t1.val = (t1.val - 1) + 1 by omega, climb_rep2_succ]
      simp [show t1.val - 1 + 1 = t1.val by omega]
    · rename_i hge
      simp only [spec_ok]
      have hteq : t1.val = q.val := by scalar_tac
      rw [hteq] at hs1 hnode1 hhold1
      exact ⟨hteq, hs1, hnode1, hx1, hy1, hhold1⟩
  · refine ⟨by decide, hq1, by simp, by simp, hx, hy, ?_⟩
    rw [BSlhDsa128.Loop.hold_odd (by decide), show (1#usize).val - 1 = 0 from rfl, hstart]
    rfl

/-- `climb` never panics for any valid schedule (`q ≤ n < 256`, `pos < 2^32`, `so + 16*(n + 2*q) ≤ sig.length`,
`o + 32 ≤ out.length`), preserves bytes `0..23` of both halves of `xy`, and writes a block of 16 to 32 bytes
at `out[o..]` whose first 16 bytes equal `BSlhDsa128.climb` over `BSlhDsa128.sched (n + q) q`; its other bytes are not
specified. -/
theorem climb_spec [HashModel] (seed pre23 : Bytes) (adrs : Nat → Nat → Adrs)
    (hadrs : adrsPre adrs seed pre23) (leaf : Bytes) (hleaf : leaf.length = 16)
    (xy : Array U8 152#usize) (sig : Slice U8) (so : Usize) (pos : U64) (q n : Usize)
    (out : Slice U8) (o : Usize)
    (hqn : q.val ≤ n.val) (hn256 : n.val < 256) (hpos : pos.val < 2 ^ 32)
    (hsig : so.val + 16 * (n.val + 2 * q.val) ≤ sig.length) (ho : o.val + 32 ≤ out.length)
    (hx : (halfX xy).take 23 = pre23) (hy : (halfY xy).take 23 = pre23)
    (hleaf_in : BSlhDsa128.slice (halfX xy) (if q.val = 0 ∧ 0 < n.val then 28 + 16 * (pos.val % 2) else 28) 16 = leaf) :
    b_slh_dsa_128.climb xy sig so pos q n out o ⦃ (xy', out') =>
      (halfX xy').take 23 = pre23 ∧
      (halfY xy').take 23 = pre23 ∧
      out'.length = out.length ∧
      ∃ w : Bytes, 16 ≤ w.length ∧ w.length ≤ 32 ∧
        w.take 16 = (BSlhDsa128.climb seed adrs (BSlhDsa128.sched (n.val + q.val) q.val) 0 pos.val leaf
          (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) so.val (16 * (n.val + 2 * q.val)))).val ∧
        b_slh_dsa_128.toBytes out'.val = BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes out.val) o.val w ⦄ := by
  unfold b_slh_dsa_128.climb
  have hmaxs : sig.length ≤ Usize.max := sig.property
  have hsched_eq : BSlhDsa128.sched (n.val + q.val) q.val =
      List.replicate q.val 2 ++ List.replicate (n.val - q.val) 1 := by
    simp only [BSlhDsa128.sched, show n.val + q.val - 2 * q.val = n.val - q.val by omega]
  rw [hsched_eq]
  split
  · rename_i hn0
    have hn_z : n.val = 0 := by rw [hn0]; rfl
    have hq_z : q.val = 0 := by omega
    simp only [hn_z, hq_z, Nat.lt_irrefl, and_false, ↓reduceIte] at hleaf_in
    step as ⟨s, hs⟩
    step as ⟨i, hi⟩
    apply spec_bind (put_toBytes out o s i (by omega) (by change i.val + 16 ≤ s.val.length; rw [hs, hi]; simp))
    intro out1 ⟨hout1, hout1_len⟩
    simp only [spec_ok]
    have hput : BSlhDsa128.slice (b_slh_dsa_128.toBytes s.val) i.val 16 = leaf := by
      have hsv : s.val = xy.val := by rw [hs]; simp
      rw [hsv, hi, ← hleaf_in, halfX, BSlhDsa128.slice, BSlhDsa128.slice,
        toBytes_array_take, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    refine ⟨hx, hy, hout1_len, leaf, by omega, by omega, ?_, ?_⟩
    · simp [hn_z, hq_z, BSlhDsa128.climb, List.take_of_length_le hleaf.le]
    · rw [hout1, BSlhDsa128.Loop.put, hput]
  · rename_i hnn0
    have hn_pos : 0 < n.val := by scalar_tac
    by_cases hq0 : q.val = 0
    · -- Pure binary (`q = 0, n > 0`)
      have hloop0 : b_slh_dsa_128.climb_loop xy sig q pos so 1#usize ⦃ r => r = (xy, pos, so, 1#usize) ⦄ := by
        unfold b_slh_dsa_128.climb_loop
        apply loop.spec_decr_nat (measure := fun _ => 0) (inv := fun st => st = (xy, pos, so, 1#usize))
        · rintro ⟨xy1, node1, s1, t1⟩ hst
          dsimp only
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hst
          unfold b_slh_dsa_128.climb_loop.body
          have hlt_f : ¬ (1#usize < q) := by scalar_tac
          rw [ite_eq_right_of_eq_false _ _ (eq_false hlt_f), spec_ok]
        · rfl
      apply spec_bind hloop0
      rintro ⟨xy1, node1, s1, t1⟩ hst
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hst
      change (if n = q then _ else _) ⦃ _ => _ ⦄
      have hne_nq : ¬ (n = q) := by intro h; have : n.val = q.val := congrArg UScalar.val h; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne_nq)]
      have hgt_f : ¬ (q > 0#usize) := by scalar_tac
      refine spec_bind (Pₘ := fun st => st = (xy, pos, so, 1#usize)) ?_ ?_
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hgt_f), spec_ok]
      · rintro ⟨xy2, node2, s2, t2⟩ hst2
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hst2
        apply spec_bind (halves_spec xy)
        rintro ⟨⟨x, y⟩, halves_back⟩ ⟨hx_raw, hy_raw, hback⟩
        step as ⟨i, hi⟩
        have hi1 : i = 1#usize := by apply UScalar.eq_of_val_eq; rw [hi]; decide
        refine spec_bind (Pₘ := fun (x1, y1) =>
          (b_slh_dsa_128.toBytes x1.val).take 23 = pre23 ∧
          (b_slh_dsa_128.toBytes y1.val).take 23 = pre23 ∧
          BSlhDsa128.slice (b_slh_dsa_128.toBytes x1.val) 28 32 =
            withNode (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) so.val 16) leaf (pos.val % 2)) ?_ ?_
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hi1)]
          apply spec_bind (load_sibling_spec x sig so pos (by omega))
          rintro x2 ⟨hx2_23, hx2_32⟩
          simp only [spec_ok]
          have hx_eq : b_slh_dsa_128.toBytes x.val = halfX xy := by rw [hx_raw]; rfl
          have hy_eq : b_slh_dsa_128.toBytes y.val = halfY xy := by rw [hy_raw]; rfl
          have hx_leaf : BSlhDsa128.slice (b_slh_dsa_128.toBytes x.val) (28 + 16 * (pos.val % 2)) 16 = leaf := by
            rw [hx_eq]; simpa [hq0, hn_pos] using hleaf_in
          exact ⟨by rw [hx2_23, hx_eq, hx], by rw [hy_eq, hy], by rw [hx2_32, hx_leaf]⟩
        · rintro ⟨x1, y1⟩ ⟨hx1_23, hy1_23, hx1_32⟩
          have hx1l : x1.val.length = 76 := by simp
          have hX : halfX (halves_back (x1, y1)) = b_slh_dsa_128.toBytes x1.val := by
            simp only [halfX, hback, List.take_left' hx1l]
          have hY : halfY (halves_back (x1, y1)) = b_slh_dsa_128.toBytes y1.val := by
            simp only [halfY, hback, List.drop_left' hx1l]
          apply spec_mono (climb_bin_tail_spec seed pre23 adrs hadrs leaf hleaf (halves_back (x1, y1))
            sig so pos 1#usize n out o (by decide) (by scalar_tac) hn256 hpos
            (by rw [hq0] at hsig; simp only [show (1#usize).val = 1 from rfl]; omega) ho
            (by rw [hX]; exact hx1_23) (by rw [hY]; exact hy1_23)
            (by rw [BSlhDsa128.Loop.hold_odd (by decide), hX]; exact hx1_32))
          rintro ⟨xy', out'⟩ ⟨hx', hy', hlen', dg, hdg_len, hdg_16, hout'⟩
          refine ⟨hx', hy', hlen', dg, by omega, by omega, ?_, hout'⟩
          rw [hdg_16, hq0]
          simp only [List.replicate_zero, List.nil_append, show (1#usize).val = 1 from rfl,
            Nat.sub_zero, Nat.sub_self, show n.val - 1 + 1 = n.val by omega, Nat.mul_zero, Nat.add_zero]
    · -- Has quaternary levels (`1 ≤ q ≤ n`)
      have hq1 : 1 ≤ q.val := by omega
      have hleaf28 : BSlhDsa128.slice (halfX xy) 28 16 = leaf := by simpa [hq0] using hleaf_in
      apply spec_bind (climb_loop_spec seed pre23 adrs hadrs leaf xy sig so pos q hq1
        (by omega) hpos (by omega) hx hy hleaf28)
      rintro ⟨xy1, node, s, t⟩ ⟨ht_eq, hs_eq, hnode_eq, hx1, hy1, hhold1⟩
      split
      · rename_i hnq
        have hnq' : n.val = q.val := by rw [hnq]
        apply spec_bind (halves_spec xy1)
        rintro ⟨⟨x, y⟩, halves_back⟩ ⟨hx_raw, hy_raw, hback⟩
        step as ⟨i, hi⟩
        have hn_cast : (UScalar.cast .U8 n).val = n.val := by
          rw [UScalar.cast_val_eq, UScalarTy.U8_numBits_eq, Nat.mod_eq_of_lt (by omega)]
        have hpar_eq : node.val / 4 = pos.val / 4 ^ q.val := by
          rw [hnode_eq, Nat.div_div_eq_div_mul, ← Nat.pow_succ, show (q.val - 1).succ = q.val by omega]
        have hpar_lt : pos.val / 4 ^ q.val < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hpos
        have hpath_eq : BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) so.val (48 * (q.val - 1)) =
            (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) so.val (16 * (n.val + 2 * q.val))).take (pathLen (List.replicate (q.val - 1) 2)) := by
          rw [pathLen_replicate, show (2 : Nat) ^ 2 - 1 = 3 from rfl,
            show (q.val - 1) * (16 * 3) = 48 * (q.val - 1) by omega,
            BSlhDsa128.slice, BSlhDsa128.slice, List.take_take, Nat.min_eq_left (by omega)]
        have hcc_q : (BSlhDsa128.climb seed adrs (List.replicate (q.val - 1) 2) 0 pos.val leaf
              (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) so.val (48 * (q.val - 1)))).val =
            (BSlhDsa128.climb seed adrs (List.replicate (q.val - 1) 2) 0 pos.val leaf
              (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) so.val (16 * (n.val + 2 * q.val)))).val :=
          climb_path_congr seed adrs (List.replicate (q.val - 1) 2) 0 pos.val leaf _ _
            (by rw [hpath_eq, List.take_take, Nat.min_eq_left (Nat.le_refl _)])
        have hsib_q : BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) s.val 48 =
            BSlhDsa128.slice (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) so.val (16 * (n.val + 2 * q.val))) (48 * (q.val - 1)) 48 := by
          rw [BSlhDsa128.slice, BSlhDsa128.slice, BSlhDsa128.slice, List.drop_take, List.take_take, List.drop_drop,
            Nat.min_eq_left (by omega), hs_eq]
        split
        · rename_i hodd
          have hq_odd : q.val % 2 = 1 := by scalar_tac
          step as ⟨i1, hi1⟩
          apply spec_bind (quat_step_spec x out sig s node i1 o (by omega) ho)
          rintro ⟨_, x1, out1⟩ ⟨_, hx1_23, hout1, hout1_len⟩
          change ok (halves_back (x1, y), out1) ⦃ _ => _ ⦄
          rw [spec_ok]
          have hx1l : x1.val.length = 76 := by simp
          have hX : halfX (halves_back (x1, y)) = b_slh_dsa_128.toBytes x1.val := by
            simp only [halfX, hback, List.take_left' hx1l]
          have hY : halfY (halves_back (x1, y)) = b_slh_dsa_128.toBytes y.val := by
            simp only [halfY, hback, List.drop_left' hx1l]
          have hx_eq : b_slh_dsa_128.toBytes x.val = halfX xy1 := by rw [hx_raw]; rfl
          have hy_eq : b_slh_dsa_128.toBytes y.val = halfY xy1 := by rw [hy_raw]; rfl
          refine ⟨by rw [hX, hx1_23, hx_eq, hx1], by rw [hY, hy_eq, hy1], hout1_len, _, by simp, by simp, ?_, hout1⟩
          rw [BSlhDsa128.Loop.hold_odd hq_odd] at hhold1
          rw [hx_eq, hx1, hhold1, hi1, hn_cast, hpar_eq, Nat.mod_eq_of_lt hpar_lt,
            adrsPre_input hadrs hn256 hpar_lt, hsib_q, hnode_eq, hcc_q,
            show n.val - q.val = 0 by omega, List.replicate_zero, List.append_nil]
          conv_rhs => rw [show q.val = (q.val - 1) + 1 by omega, climb_rep2_succ]
          rw [Nat.zero_add, Nat.sub_add_cancel hq1, hnq']
          rfl
        · rename_i hev
          have hq_ev : ¬ q.val % 2 = 1 := by scalar_tac
          step as ⟨i1, hi1⟩
          apply spec_bind (quat_step_spec y out sig s node i1 o (by omega) ho)
          rintro ⟨_, y1, out1⟩ ⟨_, hy1_23, hout1, hout1_len⟩
          change ok (halves_back (x, y1), out1) ⦃ _ => _ ⦄
          rw [spec_ok]
          have hxl : x.val.length = 76 := by simp
          have hX : halfX (halves_back (x, y1)) = b_slh_dsa_128.toBytes x.val := by
            simp only [halfX, hback, List.take_left' hxl]
          have hY : halfY (halves_back (x, y1)) = b_slh_dsa_128.toBytes y1.val := by
            simp only [halfY, hback, List.drop_left' hxl]
          have hx_eq : b_slh_dsa_128.toBytes x.val = halfX xy1 := by rw [hx_raw]; rfl
          have hy_eq : b_slh_dsa_128.toBytes y.val = halfY xy1 := by rw [hy_raw]; rfl
          refine ⟨by rw [hX, hx_eq, hx1], by rw [hY, hy1_23, hy_eq, hy1], hout1_len, _, by simp, by simp, ?_, hout1⟩
          rw [BSlhDsa128.Loop.hold_even hq_ev] at hhold1
          rw [hy_eq, hy1, hhold1, hi1, hn_cast, hpar_eq, Nat.mod_eq_of_lt hpar_lt,
            adrsPre_input hadrs hn256 hpar_lt, hsib_q, hnode_eq, hcc_q,
            show n.val - q.val = 0 by omega, List.replicate_zero, List.append_nil]
          conv_rhs => rw [show q.val = (q.val - 1) + 1 by omega, climb_rep2_succ]
          rw [Nat.zero_add, Nat.sub_add_cancel hq1, hnq']
          rfl
      · rename_i hnq
        have hq_lt_n : q.val < n.val := by scalar_tac
        have hq_gt0 : q > 0#usize := by scalar_tac
        set fullPath := BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) so.val (16 * (n.val + 2 * q.val)) with hfp_def
        set qNode := (BSlhDsa128.climb seed adrs (List.replicate q.val 2) 0 pos.val leaf fullPath).val with hqn_def
        have hqNode_len : qNode.length = 16 := by
          rw [hqn_def, show q.val = (q.val - 1) + 1 by omega, climb_rep2_succ]; exact th_length ..
        refine spec_bind (Pₘ := fun (xy2, node1, s1, t1) =>
          t1.val = q.val + 1 ∧ s1.val = so.val + 48 * q.val ∧
          node1.val = pos.val / 4 ^ q.val ∧
          (halfX xy2).take 23 = pre23 ∧ (halfY xy2).take 23 = pre23 ∧
          BSlhDsa128.slice (BSlhDsa128.Loop.hold (q.val + 1) (halfX xy2) (halfY xy2)) (28 + 16 * (node1.val % 2)) 16 = qNode) ?_ ?_
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hq_gt0), hN_eq]
          step as ⟨i, hi, _⟩
          step as ⟨i1, hi1, _⟩
          step as ⟨i2, hi2⟩
          have hi_val : i.val = node.val / 4 := by rw [hi, Nat.shiftRight_eq_div_pow]
          have hi1_val : i1.val = node.val / 4 % 2 := by
            rw [hi1, UScalar.val_and, hi_val]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
          have hi2_val : i2.val = node.val / 4 % 2 := by
            rw [hi2, UScalar.cast_val_eq, hi1_val]
            exact Nat.mod_eq_of_lt (by have := Nat.mod_lt (node.val / 4) (by decide : 0 < 2); scalar_tac)
          step as ⟨i3, hi3⟩
          step as ⟨i4, hi4⟩
          step as ⟨i5, hi5⟩
          have hi5_val : i5.val = 28 + 16 * (node.val / 4 % 2) := by rw [hi5, hi4, hi3, hi2_val]
          have hmod2 : node.val / 4 % 2 < 2 := Nat.mod_lt _ (by decide)
          apply spec_bind (quat_level_spec xy1 sig s node q i5 (by omega) (by omega) (by omega))
          rintro ⟨node2, xy3⟩ ⟨hnode2, hx2, hy2, hhold2⟩
          step as ⟨i6, hi6⟩
          step as ⟨s2, hs2⟩
          step as ⟨t2, ht2⟩
          have hhold_pre : (BSlhDsa128.Loop.hold q.val (halfX xy1) (halfY xy1)).take 23 = pre23 := by
            unfold BSlhDsa128.Loop.hold; split <;> assumption
          have hpar_eq : node.val / 4 = pos.val / 4 ^ q.val := by
            rw [hnode_eq, Nat.div_div_eq_div_mul, ← Nat.pow_succ, show (q.val - 1).succ = q.val by omega]
          have hpar_lt : pos.val / 4 ^ q.val < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hpos
          have hpath_eq : BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) so.val (48 * (q.val - 1)) =
              fullPath.take (pathLen (List.replicate (q.val - 1) 2)) := by
            rw [hfp_def, pathLen_replicate, show (2 : Nat) ^ 2 - 1 = 3 from rfl,
              show (q.val - 1) * (16 * 3) = 48 * (q.val - 1) by omega,
              BSlhDsa128.slice, BSlhDsa128.slice, List.take_take, Nat.min_eq_left (by omega)]
          have hcc_q : (BSlhDsa128.climb seed adrs (List.replicate (q.val - 1) 2) 0 pos.val leaf
                (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) so.val (48 * (q.val - 1)))).val =
              (BSlhDsa128.climb seed adrs (List.replicate (q.val - 1) 2) 0 pos.val leaf fullPath).val :=
            climb_path_congr seed adrs (List.replicate (q.val - 1) 2) 0 pos.val leaf _ _
              (by rw [hpath_eq, List.take_take, Nat.min_eq_left (Nat.le_refl _)])
          have hsib_q : BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) s.val 48 =
              BSlhDsa128.slice fullPath (48 * (q.val - 1)) 48 := by
            rw [hfp_def, BSlhDsa128.slice, BSlhDsa128.slice, BSlhDsa128.slice, List.drop_take, List.take_take, List.drop_drop,
              Nat.min_eq_left (by omega), hs_eq]
          refine ⟨by omega, by omega, by rw [hnode2, hpar_eq], by rw [hx2, hx1], by rw [hy2, hy1], ?_⟩
          rw [hnode2, ← hi5_val, hhold2, hhold_pre, hhold1, Nat.mod_eq_of_lt (by omega),
            hpar_eq, Nat.mod_eq_of_lt hpar_lt, adrsPre_input hadrs (by omega) hpar_lt, hsib_q, hnode_eq,
            hcc_q, hqn_def]
          conv_rhs => rw [show q.val = (q.val - 1) + 1 by omega, climb_rep2_succ]
          rw [Nat.zero_add, Nat.sub_add_cancel hq1]
          rfl
        · rintro ⟨xy2, node1, s1, t1⟩ ⟨ht1_eq, hs1_eq, hnode1_eq, hx2, hy2, hhold2⟩
          apply spec_bind (halves_spec xy2)
          rintro ⟨⟨x, y⟩, halves_back⟩ ⟨hx_raw, hy_raw, hback⟩
          step as ⟨i, hi⟩
          have hx_eq : b_slh_dsa_128.toBytes x.val = halfX xy2 := by rw [hx_raw]; rfl
          have hy_eq : b_slh_dsa_128.toBytes y.val = halfY xy2 := by rw [hy_raw]; rfl
          have hload_ok : ∀ (z : Array U8 76#usize),
              (b_slh_dsa_128.toBytes z.val).take 23 = pre23 →
              BSlhDsa128.slice (b_slh_dsa_128.toBytes z.val) (28 + 16 * (node1.val % 2)) 16 = qNode →
              b_slh_dsa_128.load_sibling z sig s1 node1 ⦃ z2 =>
                (b_slh_dsa_128.toBytes z2.val).take 23 = pre23 ∧
                BSlhDsa128.slice (b_slh_dsa_128.toBytes z2.val) 28 32 =
                  withNode (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) s1.val 16) qNode (node1.val % 2) ⦄ := by
            intro z hz23 hz_node
            apply spec_mono (load_sibling_spec z sig s1 node1 (by omega))
            rintro z2 ⟨hz2_23, hz2_32⟩
            exact ⟨by rw [hz2_23, hz23], by rw [hz2_32, hz_node]⟩
          refine spec_bind (Pₘ := fun (x1, y1) =>
            (b_slh_dsa_128.toBytes x1.val).take 23 = pre23 ∧
            (b_slh_dsa_128.toBytes y1.val).take 23 = pre23 ∧
            BSlhDsa128.slice (BSlhDsa128.Loop.hold t1.val (b_slh_dsa_128.toBytes x1.val) (b_slh_dsa_128.toBytes y1.val)) 28 32 =
              withNode (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) s1.val 16) qNode (node1.val % 2)) ?_ ?_
          · split
            · rename_i hodd
              have ht1_odd : t1.val % 2 = 1 := by scalar_tac
              rw [← ht1_eq, BSlhDsa128.Loop.hold_odd ht1_odd, ← hx_eq] at hhold2
              apply spec_bind (hload_ok x (by rw [hx_eq, hx2]) hhold2)
              intro x2 ⟨hx2_23, hx2_32⟩
              simp only [spec_ok]
              rw [BSlhDsa128.Loop.hold_odd ht1_odd]
              exact ⟨hx2_23, by rw [hy_eq, hy2], hx2_32⟩
            · rename_i hev
              have ht1_ev : ¬ t1.val % 2 = 1 := by scalar_tac
              rw [← ht1_eq, BSlhDsa128.Loop.hold_even ht1_ev, ← hy_eq] at hhold2
              apply spec_bind (hload_ok y (by rw [hy_eq, hy2]) hhold2)
              intro y2 ⟨hy2_23, hy2_32⟩
              simp only [spec_ok]
              rw [BSlhDsa128.Loop.hold_even ht1_ev]
              exact ⟨by rw [hx_eq, hx2], hy2_23, hy2_32⟩
          · rintro ⟨x1, y1⟩ ⟨hx1_23, hy1_23, hhold3⟩
            have hx1l : x1.val.length = 76 := by simp
            have hX : halfX (halves_back (x1, y1)) = b_slh_dsa_128.toBytes x1.val := by
              simp only [halfX, hback, List.take_left' hx1l]
            have hY : halfY (halves_back (x1, y1)) = b_slh_dsa_128.toBytes y1.val := by
              simp only [halfY, hback, List.drop_left' hx1l]
            have hn1_lt : node1.val < 2 ^ 32 := by rw [hnode1_eq]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hpos
            apply spec_mono (climb_bin_tail_spec seed pre23 adrs hadrs qNode hqNode_len
              (halves_back (x1, y1)) sig s1 node1 t1 n out o (by omega) (by omega) hn256 hn1_lt
              (by omega) ho (by rw [hX]; exact hx1_23) (by rw [hY]; exact hy1_23)
              (by rw [hX, hY]; exact hhold3))
            rintro ⟨xy', out'⟩ ⟨hx', hy', hlen', dg, hdg_len, hdg_16, hout'⟩
            refine ⟨hx', hy', hlen', dg, by omega, by omega, ?_, hout'⟩
            rw [hdg_16, climb_append]
            have hpl : pathLen (List.replicate q.val 2) = 48 * q.val := by
              rw [pathLen_replicate, show (2 : Nat) ^ 2 - 1 = 3 from rfl]; omega
            have hpow : 2 ^ (List.replicate q.val 2).sum = 4 ^ q.val := by
              rw [List.sum_replicate_nat, Nat.mul_comm, Nat.pow_mul]
            have hdrop_eq : fullPath.drop (pathLen (List.replicate q.val 2)) =
                BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) s1.val (16 * (n.val - t1.val + 1)) := by
              rw [hfp_def, hpl, BSlhDsa128.slice, BSlhDsa128.slice, List.drop_take, List.drop_drop, hs1_eq]
              congr 1; omega
            rw [List.length_replicate, hpow, Nat.zero_add, ← hqn_def, ← hnode1_eq, hdrop_eq,
              show t1.val - 1 = q.val by omega, show n.val - t1.val + 1 = n.val - q.val by omega]

/-! ### 4. `fors_tree15` and `fors_tree` -/

/-- One `bin_pair` accumulator step inside `fors_tree15`. -/
private theorem fors15_pair_step [HashModel] (seed pre23 : Bytes) (g0 : Nat)
    (hadrs : adrsPre (forsAdrs g0) seed pre23) (leaf : Bytes) (pos : U64) (hpos : pos.val < 2 ^ 32)
    (tree_sig : Array U8 256#usize) (s : Slice U8) (hs : s = tree_sig.to_slice)
    (xy : Array U8 152#usize) (node : U64) (off t : Usize) (k : Nat)
    (hk : k + 2 ≤ 13) (ht : t.val = k + 1) (hoff : off.val = 16 * (k + 2))
    (hnode : node.val = pos.val / 2 ^ k)
    (hx : (halfX xy).take 23 = pre23) (hy : (halfY xy).take 23 = pre23)
    (hhold : BSlhDsa128.slice (BSlhDsa128.Loop.hold t.val (halfX xy) (halfY xy)) 28 32 =
      withNode (BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) (16 * (k + 1)) 16)
        (BSlhDsa128.climb seed (forsAdrs g0) (List.replicate k 1) 0 pos.val leaf
          (BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) 16 240)).val
        (pos.val / 2 ^ k % 2)) :
    b_slh_dsa_128.bin_pair xy s off node t ⦃ (node1, xy1) =>
      node1.val = pos.val / 2 ^ (k + 2) ∧
      (halfX xy1).take 23 = pre23 ∧
      (halfY xy1).take 23 = pre23 ∧
      BSlhDsa128.slice (BSlhDsa128.Loop.hold (k + 3) (halfX xy1) (halfY xy1)) 28 32 =
        withNode (BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) (16 * (k + 3)) 16)
          (BSlhDsa128.climb seed (forsAdrs g0) (List.replicate (k + 2) 1) 0 pos.val leaf
            (BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) 16 240)).val
          (pos.val / 2 ^ (k + 2) % 2) ⦄ := by
  have hslen : s.length = 256 := by change s.val.length = 256; rw [hs]; simp
  apply spec_mono (bin_pair_spec xy s off node t (by omega) (by scalar_tac))
  rintro ⟨node1, xy1⟩ ⟨hnode1, hx1, hy1, hhold1⟩
  have hpre1 : (BSlhDsa128.Loop.hold t.val (halfX xy) (halfY xy)).take 23 = pre23 := by
    unfold BSlhDsa128.Loop.hold; split <;> assumption
  have hpre2 : (BSlhDsa128.Loop.hold (t.val + 1) (halfX xy) (halfY xy)).take 23 = pre23 := by
    unfold BSlhDsa128.Loop.hold; split <;> assumption
  have hn1 : node.val / 2 = pos.val / 2 ^ (k + 1) := by rw [hnode, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  have hn2 : node.val / 4 = pos.val / 2 ^ (k + 2) := by
    rw [hnode, Nat.div_div_eq_div_mul, Nat.pow_add]
  have hn1_lt : pos.val / 2 ^ (k + 1) < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hpos
  have hn2_lt : pos.val / 2 ^ (k + 2) < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hpos
  have hs_val : s.val = tree_sig.val := by rw [hs]; simp
  have hps : ∀ m < 15, BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) (16 * (m + 1)) 16 =
      BSlhDsa128.slice (BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) 16 240) (16 * m) 16 := by
    intro m hm
    rw [BSlhDsa128.slice, BSlhDsa128.slice, BSlhDsa128.slice, List.drop_take, List.take_take, List.drop_drop,
      Nat.min_eq_left (by omega), show 16 + 16 * m = 16 * (m + 1) by omega]
  have hh1 : trunc (pre23 ++ be (t.val % 256) 1 ++ be (node.val / 2 % 2 ^ 32) 4 ++
      BSlhDsa128.slice (BSlhDsa128.Loop.hold t.val (halfX xy) (halfY xy)) 28 32) =
      (BSlhDsa128.climb seed (forsAdrs g0) (List.replicate (k + 1) 1) 0 pos.val leaf
        (BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) 16 240)).val := by
    rw [hhold, ht, Nat.mod_eq_of_lt (by omega), hn1, Nat.mod_eq_of_lt hn1_lt,
      adrsPre_input hadrs (by omega) hn1_lt, hps k (by omega)]
    conv_rhs => rw [climb_rep1_succ]
    rw [Nat.zero_add]; rfl
  have hh2 : trunc (pre23 ++ be ((t.val + 1) % 256) 1 ++ be (node.val / 4 % 2 ^ 32) 4 ++
      withNode (BSlhDsa128.slice (b_slh_dsa_128.toBytes s.val) off.val 16)
        (BSlhDsa128.climb seed (forsAdrs g0) (List.replicate (k + 1) 1) 0 pos.val leaf
          (BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) 16 240)).val
        (node.val / 2 % 2)) =
      (BSlhDsa128.climb seed (forsAdrs g0) (List.replicate (k + 2) 1) 0 pos.val leaf
        (BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) 16 240)).val := by
    rw [hs_val, hoff, hps (k + 1) (by omega), ht, Nat.mod_eq_of_lt (by omega), hn1, hn2,
      Nat.mod_eq_of_lt hn2_lt, adrsPre_input hadrs (by omega) hn2_lt]
    conv_rhs => rw [show k + 2 = (k + 1) + 1 by omega, climb_rep1_succ]
    rw [Nat.zero_add]; rfl
  rw [hpre1, hpre2] at hhold1
  rw [hh1] at hhold1
  rw [hh2] at hhold1
  refine ⟨by rw [hnode1, hn2], by rw [hx1, hx], by rw [hy1, hy], ?_⟩
  conv_lhs => rw [show k + 3 = t.val + 2 by omega]
  rw [hhold1, hs_val, show off.val + 16 = 16 * (k + 3) by omega, hn2]

private theorem slice_32_eq (xs : Bytes) (o : Nat) :
    BSlhDsa128.slice xs o 32 = BSlhDsa128.slice xs o 16 ++ BSlhDsa128.slice xs (o + 16) 16 := by
  rw [show (32 : Nat) = 16 + 16 from rfl, BSlhDsa128.slice, List.take_add, ← BSlhDsa128.slice, List.drop_drop, ← BSlhDsa128.slice]

/-- `fors_tree15` computes a 15-level pure-binary FORS tree (`fq = 0, a = 15`), writing the 32-byte
folded top pair `(BSlhDsa128.climbTop …).val` into `out_pair[0..32]` and preserving bytes `0..23` of `xy`. -/
theorem fors_tree15_spec [HashModel] (seed pre23 : Bytes) (g0 : Nat)
    (hadrs : adrsPre (forsAdrs g0) seed pre23)
    (xy : Array U8 152#usize) (tree_sig : Array U8 256#usize) (pos : U64) (out_pair : Array U8 48#usize)
    (hpos : pos.val < 2 ^ 32) (hx : (halfX xy).take 23 = pre23) (hy : (halfY xy).take 23 = pre23) :
    b_slh_dsa_128.fors_tree15 xy tree_sig pos out_pair ⦃ (xy', out_pair') =>
      (halfX xy').take 23 = pre23 ∧
      (halfY xy').take 23 = pre23 ∧
      (b_slh_dsa_128.toBytes out_pair'.val).take 32 =
        (BSlhDsa128.climbTop seed (forsAdrs g0) (BSlhDsa128.sched 14 0) pos.val
          (BSlhDsa128.th seed (forsAdrs g0 0 pos.val) ((b_slh_dsa_128.toBytes tree_sig.val).take 16)).val
          (BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) 16 240)).val ⦄ := by
  unfold b_slh_dsa_128.fors_tree15
  rw [hN_eq]
  set leaf := (BSlhDsa128.th seed (forsAdrs g0 0 pos.val) ((b_slh_dsa_128.toBytes tree_sig.val).take 16)).val with hleaf_def
  -- Leaf setup on Y half (`xy[76..152]`)
  step as ⟨i, hi⟩
  step as ⟨s, index_mut_back, hs_raw, hs_len, hback1⟩
  apply spec_bind (set_b7_toBytes s 0#u8 (by omega))
  intro s1 ⟨hs1, hs1l⟩
  step as ⟨s2, index_mut_back1, hs2_raw, hs2_len, hback2⟩
  step as ⟨i1, hi1⟩
  apply spec_bind (set_b8_toBytes s2 i1 (by omega))
  intro s3 ⟨hs3, hs3l⟩
  step as ⟨s4, to_slice_mut_back, hs4_raw, hback3⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨s5, hs5⟩
  have hs4l : s4.length = 152 := by change s4.val.length = 152; rw [hs4_raw]; simp
  have hs5l : s5.length = 256 := by change s5.val.length = 256; rw [hs5]; simp
  apply spec_bind (put_toBytes s4 i3 s5 0#usize (by rw [hi3, hi, hi2, hs4l]; decide) (by rw [hs5l]; decide))
  intro s6 ⟨hs6, hs6l⟩
  -- Compute exact bytes of `xy3 = to_slice_mut_back s6`
  have hyl_xy : (halfY xy).length = 76 := by simp [halfY]
  have hxy1_bytes : b_slh_dsa_128.toBytes (index_mut_back s1).val =
      halfX xy ++ BSlhDsa128.Loop.setB7 (halfY xy) 0 := by
    have h1 : b_slh_dsa_128.toBytes s1.val = BSlhDsa128.Loop.setB7 (halfY xy) 0 := by
      rw [hs1, hs_raw, hi, halfY, toBytes_array_drop]; rfl
    have hsb7_len : (BSlhDsa128.Loop.setB7 (halfY xy) 0).length = 76 := by
      unfold BSlhDsa128.Loop.setB7; exact (BSlhDsa128.Loop.writeAt_length _ _ _ (by rw [be_length, hyl_xy]; decide)).trans hyl_xy
    rw [hback1, toBytes_setSlice! _ _ _ (by change i.val + s1.length ≤ xy.val.length; rw [hs1l, hs_len, hi]; simp), h1,
      BSlhDsa128.Loop.writeAt, hi, hsb7_len,
      List.drop_eq_nil_of_le (by simp), List.append_nil, halfX, toBytes_array_take]
  have hi1_val : i1.val = pos.val := by
    rw [hi1, UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt hpos]
  have hxy2_bytes : b_slh_dsa_128.toBytes (index_mut_back1 s3).val =
      halfX xy ++ BSlhDsa128.Loop.setB8 (BSlhDsa128.Loop.setB7 (halfY xy) 0) pos.val := by
    have hs2_bytes : b_slh_dsa_128.toBytes s2.val = BSlhDsa128.Loop.setB7 (halfY xy) 0 := by
      rw [hs2_raw, toBytes_array_drop, hxy1_bytes, hi, List.drop_left' (by simp [halfX])]
    have h3 : b_slh_dsa_128.toBytes s3.val = BSlhDsa128.Loop.setB8 (BSlhDsa128.Loop.setB7 (halfY xy) 0) pos.val := by
      rw [hs3, hs2_bytes, hi1_val]
    have hsb78_len : (BSlhDsa128.Loop.setB8 (BSlhDsa128.Loop.setB7 (halfY xy) 0) pos.val).length = 76 :=
      (BSlhDsa128.Loop.setB78 (halfY xy) 0 pos.val (by omega)).1.trans hyl_xy
    have hsb7_len : (BSlhDsa128.Loop.setB7 (halfY xy) 0).length = 76 := by
      unfold BSlhDsa128.Loop.setB7; exact (BSlhDsa128.Loop.writeAt_length _ _ _ (by rw [be_length, hyl_xy]; decide)).trans hyl_xy
    rw [hback2, toBytes_setSlice! _ _ _ (by change i.val + s3.length ≤ (index_mut_back s1).val.length; rw [hs3l, hs2_len, hi]; simp), h3,
      BSlhDsa128.Loop.writeAt, hi, hxy1_bytes, List.take_left' (by simp [halfX]), hsb78_len,
      List.drop_eq_nil_of_le (by rw [List.length_append, show (halfX xy).length = 76 by simp [halfX], hsb7_len]),
      List.append_nil]
  have hxy3_bytes : b_slh_dsa_128.toBytes (to_slice_mut_back s6).val =
      halfX xy ++ BSlhDsa128.Loop.put (BSlhDsa128.Loop.setB8 (BSlhDsa128.Loop.setB7 (halfY xy) 0) pos.val) 28
        (b_slh_dsa_128.toBytes tree_sig.val) 0 := by
    rw [hback3, from_slice_val _ _ (by rw [hs6l, hs4l]; rfl), hs6, hs4_raw, hxy2_bytes,
      hi3, hi, hi2, hs5, show tree_sig.to_slice.val = tree_sig.val by simp,
      show (0#usize).val = 0 from rfl, BSlhDsa128.Loop.put, BSlhDsa128.Loop.put, BSlhDsa128.Loop.writeAt, BSlhDsa128.Loop.writeAt]
    have hxl : (halfX xy).length = 76 := by simp [halfX]
    rw [List.take_append, hxl, List.take_of_length_le (by omega), show 76 + 28 - 76 = 28 by omega,
      List.drop_append, hxl, List.drop_eq_nil_of_le (by omega), List.nil_append,
      show 76 + 28 + (BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) 0 16).length - 76 =
        28 + (BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) 0 16).length by omega]
    simp only [List.append_assoc]
  -- Halves of `xy3` and leaf hash + sibling 0 load into `x1`
  apply spec_bind (halves_spec (to_slice_mut_back s6))
  rintro ⟨⟨x, y⟩, halves_back⟩ ⟨hx_raw, hy_raw, hback4⟩
  have hx_eq : b_slh_dsa_128.toBytes x.val = halfX xy := by
    rw [hx_raw, toBytes_array_take, hxy3_bytes, List.take_left' (by simp [halfX])]
  have hy_eq : b_slh_dsa_128.toBytes y.val =
      BSlhDsa128.Loop.put (BSlhDsa128.Loop.setB8 (BSlhDsa128.Loop.setB7 (halfY xy) 0) pos.val) 28 (b_slh_dsa_128.toBytes tree_sig.val) 0 := by
    rw [hy_raw, toBytes_array_drop, hxy3_bytes, List.drop_left' (by simp [halfX])]
  have hy_23 : (b_slh_dsa_128.toBytes y.val).take 23 = pre23 := by
    obtain ⟨hbl, _, hb23, _⟩ := BSlhDsa128.Loop.setB78 (halfY xy) 0 pos.val (by omega)
    rw [hy_eq, BSlhDsa128.Loop.put, BSlhDsa128.Loop.take_writeAt _ _ _ _ (by omega) (by omega), hb23, hy]
  have hy_44 : (b_slh_dsa_128.toBytes y.val).take 44 =
      tweakInput seed (forsAdrs g0 0 pos.val) ((b_slh_dsa_128.toBytes tree_sig.val).take 16) := by
    obtain ⟨hbl, hb28, _, _⟩ := BSlhDsa128.Loop.setB78 (halfY xy) 0 pos.val (by omega)
    have hsk16 : (BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) 0 16).length = 16 := by simp [BSlhDsa128.slice]
    have htake := BSlhDsa128.Loop.take_writeAt_end (BSlhDsa128.Loop.setB8 (BSlhDsa128.Loop.setB7 (halfY xy) 0) pos.val)
      (BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) 0 16) 28 (by omega)
    rw [hsk16] at htake
    rw [hy_eq, BSlhDsa128.Loop.put, htake, hb28, hy, BSlhDsa128.slice, List.drop_zero,
      adrsPre_input hadrs (by omega) hpos]
  step as ⟨i4, hi4, _⟩
  have hi4_val : i4.val = pos.val % 2 := by
    rw [hi4, UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
  have hsib0_len : (BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) 16 16).length = 16 := by simp [BSlhDsa128.slice]
  refine spec_bind (Pₘ := fun x1 =>
    (b_slh_dsa_128.toBytes x1.val).take 23 = pre23 ∧
    BSlhDsa128.slice (b_slh_dsa_128.toBytes x1.val) 28 32 =
      withNode (BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) 16 16) leaf (pos.val % 2)) ?_ ?_
  · split
    · rename_i hev
      have hp0 : pos.val % 2 = 0 := by have : i4.val = 0 := congrArg UScalar.val hev; omega
      step as ⟨i5, hi5⟩
      step as ⟨s7, hs7, _⟩
      step as ⟨s8, hs8⟩
      step as ⟨s9, back1, hs9, hback_x1⟩
      have hs9l : s9.length = 76 := by change s9.val.length = 76; rw [hs9]; simp
      apply spec_bind (sha256_to_toBytes s8 s9 i2 (by rw [hi2, hs9l]; decide))
      intro s10 ⟨hs10, hs10l⟩
      step as ⟨s11, back2, hs11, hback_x2⟩
      step as ⟨i6, hi6⟩
      step as ⟨s12, hs12⟩
      have hs11l : s11.length = 76 := by change s11.val.length = 76; rw [hs11]; simp
      have hs12l : s12.length = 256 := by change s12.val.length = 256; rw [hs12]; simp
      apply spec_bind (put_2x8_le_toBytes s11 i6 s12 16#usize (by rw [hi6, hi2, hs11l]; decide) (by rw [hs12l]; decide))
      intro s13 ⟨hs13, hs13l⟩
      rw [spec_ok]
      have hs8_flat : b_slh_dsa_128.toBytes (s8.val.flatMap Slice.val) = (b_slh_dsa_128.toBytes y.val).take 44 := by
        rw [hs8]
        have hmk : (Array.make 1#usize [s7]).to_slice.val = [s7] := by simp
        have hs7' : b_slh_dsa_128.toBytes s7.val = (b_slh_dsa_128.toBytes y.val).take 44 := by
          rw [hs7, list_slice_eq, hi5, hi2, toBytes_slice]; simp [BSlhDsa128.slice]
        rw [hmk, flatMap_slice1, hs7']
      have hx2_bytes : b_slh_dsa_128.toBytes (back1 s10).val =
          BSlhDsa128.Loop.writeAt (halfX xy) 28
            (HashModel.sha256 (tweakInput seed (forsAdrs g0 0 pos.val) ((b_slh_dsa_128.toBytes tree_sig.val).take 16))).toList := by
        rw [hback_x1, from_slice_val _ _ (by rw [hs10l, hs9l]; rfl), hs10, hs9, hx_eq, hi2, hs8_flat, hy_44]
      have hx1_bytes : b_slh_dsa_128.toBytes (back2 s13).val =
          BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes (back1 s10).val) (28 + 16)
            (BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) 16 16) := by
        rw [hback_x2, from_slice_val _ _ (by rw [hs13l, hs11l]; rfl), hs13, hs11, hi6, hi2, hs12,
          show tree_sig.to_slice.val = tree_sig.val by simp, show (16#usize).val = 16 from rfl, BSlhDsa128.Loop.put]
      have hdg32 : (HashModel.sha256 (tweakInput seed (forsAdrs g0 0 pos.val)
          ((b_slh_dsa_128.toBytes tree_sig.val).take 16))).toList.length = 32 := by simp
      have h1l : (BSlhDsa128.Loop.writeAt (halfX xy) 28 (HashModel.sha256 (tweakInput seed (forsAdrs g0 0 pos.val)
          ((b_slh_dsa_128.toBytes tree_sig.val).take 16))).toList).length = 76 :=
        (BSlhDsa128.Loop.writeAt_length (halfX xy) _ 28 (by rw [hdg32]; simp [halfX])).trans (by simp [halfX])
      refine ⟨?_, ?_⟩
      · rw [hx1_bytes, hx2_bytes, BSlhDsa128.Loop.take_writeAt _ _ _ _ (by omega) (by omega),
          BSlhDsa128.Loop.take_writeAt _ _ _ _ (by omega) (by simp [halfX]), hx]
      · rw [hx1_bytes, hx2_bytes, hp0, withNode_two_zero', hleaf_def, slice_32_eq,
          BSlhDsa128.Loop.slice_writeAt_before _ _ _ _ _ (by omega) (by omega),
          BSlhDsa128.Loop.slice_writeAt _ _ _ _ (by omega) (by simp [halfX]),
          BSlhDsa128.Loop.slice_writeAt _ _ _ _ (by omega) (by omega),
          List.take_of_length_le hsib0_len.le]
        rfl
    · rename_i hodd
      have hp1 : pos.val % 2 = 1 := by have : i4.val ≠ 0 := fun h => hodd (UScalar.eq_of_val_eq h); omega
      step as ⟨i5, hi5⟩
      step as ⟨s7, hs7, _⟩
      step as ⟨s8, hs8⟩
      step as ⟨s9, back1, hs9, hback_x1⟩
      step as ⟨i6, hi6⟩
      have hs9l : s9.length = 76 := by change s9.val.length = 76; rw [hs9]; simp
      apply spec_bind (sha256_to_toBytes s8 s9 i6 (by omega))
      intro s10 ⟨hs10, hs10l⟩
      step as ⟨s11, back2, hs11, hback_x2⟩
      step as ⟨s12, hs12⟩
      have hs11l : s11.length = 76 := by change s11.val.length = 76; rw [hs11]; simp
      have hs12l : s12.length = 256 := by change s12.val.length = 256; rw [hs12]; simp
      apply spec_bind (put_2x8_toBytes s11 i2 s12 16#usize (by rw [hi2, hs11l]; decide) (by rw [hs12l]; decide))
      intro s13 ⟨hs13, hs13l⟩
      rw [spec_ok]
      have hs8_flat : b_slh_dsa_128.toBytes (s8.val.flatMap Slice.val) = (b_slh_dsa_128.toBytes y.val).take 44 := by
        rw [hs8]
        have hmk : (Array.make 1#usize [s7]).to_slice.val = [s7] := by simp
        have hs7' : b_slh_dsa_128.toBytes s7.val = (b_slh_dsa_128.toBytes y.val).take 44 := by
          rw [hs7, list_slice_eq, hi5, hi2, toBytes_slice]; simp [BSlhDsa128.slice]
        rw [hmk, flatMap_slice1, hs7']
      have hx2_bytes : b_slh_dsa_128.toBytes (back1 s10).val =
          BSlhDsa128.Loop.writeAt (halfX xy) (28 + 16)
            (HashModel.sha256 (tweakInput seed (forsAdrs g0 0 pos.val) ((b_slh_dsa_128.toBytes tree_sig.val).take 16))).toList := by
        rw [hback_x1, from_slice_val _ _ (by rw [hs10l, hs9l]; rfl), hs10, hs9, hx_eq, hi6, hi2, hs8_flat, hy_44]
      have hx1_bytes : b_slh_dsa_128.toBytes (back2 s13).val =
          BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes (back1 s10).val) 28
            (BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) 16 16) := by
        rw [hback_x2, from_slice_val _ _ (by rw [hs13l, hs11l]; rfl), hs13, hs11, hi2, hs12,
          show tree_sig.to_slice.val = tree_sig.val by simp, show (16#usize).val = 16 from rfl, BSlhDsa128.Loop.put]
      have hdg32 : (HashModel.sha256 (tweakInput seed (forsAdrs g0 0 pos.val)
          ((b_slh_dsa_128.toBytes tree_sig.val).take 16))).toList.length = 32 := by simp
      have h1l : (BSlhDsa128.Loop.writeAt (halfX xy) (28 + 16) (HashModel.sha256 (tweakInput seed (forsAdrs g0 0 pos.val)
          ((b_slh_dsa_128.toBytes tree_sig.val).take 16))).toList).length = 76 :=
        (BSlhDsa128.Loop.writeAt_length (halfX xy) _ (28 + 16) (by rw [hdg32]; simp [halfX])).trans (by simp [halfX])
      refine ⟨?_, ?_⟩
      · rw [hx1_bytes, hx2_bytes, BSlhDsa128.Loop.take_writeAt _ _ _ _ (by omega) (by omega),
          BSlhDsa128.Loop.take_writeAt _ _ _ _ (by omega) (by simp [halfX]), hx]
      · rw [hx1_bytes, hx2_bytes, hp1, withNode_two_one' _ _ hsib0_len, hleaf_def, slice_32_eq,
          BSlhDsa128.Loop.slice_writeAt _ _ _ _ (by omega) (by omega),
          List.take_of_length_le hsib0_len.le,
          BSlhDsa128.Loop.slice_writeAt_after _ _ _ _ _ (by omega) (by omega),
          BSlhDsa128.Loop.slice_writeAt _ _ _ _ (by omega) (by simp [halfX])]
        rfl
  · rintro x1 ⟨hx1_23, hx1_32⟩
    -- Now climb 6 `bin_pair`s (`t = 1, 3, 5, 7, 9, 11`), 1 `bin_level` (`t = 13`), and `bin_top_pair` (`n = 14`)
    set xy4 := halves_back (x1, y)
    have hx1l : x1.val.length = 76 := by simp
    have hx4_23 : (halfX xy4).take 23 = pre23 := by simp only [xy4, halfX, hback4, List.take_left' hx1l]; exact hx1_23
    have hy4_23 : (halfY xy4).take 23 = pre23 := by simp only [xy4, halfY, hback4, List.drop_left' hx1l]; exact hy_23
    have hhold4 : BSlhDsa128.slice (BSlhDsa128.Loop.hold 1 (halfX xy4) (halfY xy4)) 28 32 =
        withNode (BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) (16 * 1) 16)
          (BSlhDsa128.climb seed (forsAdrs g0) (List.replicate 0 1) 0 pos.val leaf
            (BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) 16 240)).val (pos.val / 2 ^ 0 % 2) := by
      rw [BSlhDsa128.Loop.hold_odd (t := 1) (by decide)]
      simp only [xy4, halfX, hback4, List.take_left' hx1l,
        List.replicate_zero, BSlhDsa128.climb, Traced.val_pure, Nat.pow_zero, Nat.div_one, Nat.mul_one]
      exact hx1_32
    clear hx_raw hy_raw hback4 hx_eq hy_eq hy_23 hy_44 hx1_23 hx1_32 hx1l hxy1_bytes hxy2_bytes hxy3_bytes
      hs_raw hs_len hback1 hs1 hs1l hs2_raw hs2_len hback2 hs3 hs3l hs4_raw hback3 hs5 hs6 hs6l hs4l hs5l
      hi1 hi1_val hi2 hi3 hi4 hi4_val hi
    step as ⟨s7, hs7⟩; step as ⟨i5, hi5⟩
    apply spec_bind (fors15_pair_step seed pre23 g0 hadrs leaf pos hpos tree_sig s7 hs7 xy4 pos i5 1#usize 0 (by decide) rfl (by rw [hi5]) (by simp) hx4_23 hy4_23 hhold4)
    rintro ⟨node, xy5⟩ ⟨hnode, hx5, hy5, hhold5⟩; clear s7 hs7 i5 hi5 hx4_23 hy4_23 hhold4
    step as ⟨s8, hs8⟩; step as ⟨i6, hi6⟩
    apply spec_bind (fors15_pair_step seed pre23 g0 hadrs leaf pos hpos tree_sig s8 hs8 xy5 node i6 3#usize 2 (by decide) rfl (by rw [hi6]) hnode hx5 hy5 hhold5)
    rintro ⟨node1, xy6⟩ ⟨hnode1, hx6, hy6, hhold6⟩; clear s8 hs8 i6 hi6 hnode hx5 hy5 hhold5
    step as ⟨s9, hs9⟩; step as ⟨i7, hi7⟩
    apply spec_bind (fors15_pair_step seed pre23 g0 hadrs leaf pos hpos tree_sig s9 hs9 xy6 node1 i7 5#usize 4 (by decide) rfl (by rw [hi7]) hnode1 hx6 hy6 hhold6)
    rintro ⟨node2, xy7⟩ ⟨hnode2, hx7, hy7, hhold7⟩; clear s9 hs9 i7 hi7 hnode1 hx6 hy6 hhold6
    step as ⟨s10, hs10⟩; step as ⟨i8, hi8⟩
    apply spec_bind (fors15_pair_step seed pre23 g0 hadrs leaf pos hpos tree_sig s10 hs10 xy7 node2 i8 7#usize 6 (by decide) rfl (by rw [hi8]) hnode2 hx7 hy7 hhold7)
    rintro ⟨node3, xy8⟩ ⟨hnode3, hx8, hy8, hhold8⟩; clear s10 hs10 i8 hi8 hnode2 hx7 hy7 hhold7
    step as ⟨s11, hs11⟩; step as ⟨i9, hi9⟩
    apply spec_bind (fors15_pair_step seed pre23 g0 hadrs leaf pos hpos tree_sig s11 hs11 xy8 node3 i9 9#usize 8 (by decide) rfl (by rw [hi9]) hnode3 hx8 hy8 hhold8)
    rintro ⟨node4, xy9⟩ ⟨hnode4, hx9, hy9, hhold9⟩; clear s11 hs11 i9 hi9 hnode3 hx8 hy8 hhold8
    step as ⟨s12, hs12⟩; step as ⟨i10, hi10⟩
    apply spec_bind (fors15_pair_step seed pre23 g0 hadrs leaf pos hpos tree_sig s12 hs12 xy9 node4 i10 11#usize 10 (by decide) rfl (by rw [hi10]) hnode4 hx9 hy9 hhold9)
    rintro ⟨node5, xy10⟩ ⟨hnode5, hx10, hy10, hhold10⟩; clear s12 hs12 i10 hi10 hnode4 hx9 hy9 hhold9
    -- Level 13: `bin_level`
    rw [show 10 + 2 = 12 from rfl] at hnode5 hhold10
    rw [show 10 + 3 = 13 from rfl] at hhold10
    step as ⟨s13, hs13⟩; step as ⟨i11, hi11⟩
    have hs13l : s13.length = 256 := by change s13.val.length = 256; rw [hs13]; simp
    apply spec_bind (bin_level_spec xy10 s13 i11 node5 13#usize (by omega))
    rintro ⟨node6, xy11⟩ ⟨hnode6, hx11, hy11, hhold11⟩
    have hpre13 : (BSlhDsa128.Loop.hold 13 (halfX xy10) (halfY xy10)).take 23 = pre23 := by
      rw [BSlhDsa128.Loop.hold_odd (by decide)]; exact hx10
    have hn6 : node6.val = pos.val / 2 ^ 13 := by rw [hnode6, hnode5, Nat.div_div_eq_div_mul]; rfl
    have hn6_lt : pos.val / 2 ^ 13 < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hpos
    have hps12 : BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) (16 * 13) 16 =
        BSlhDsa128.slice (BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) 16 240) (16 * 12) 16 := by
      rw [BSlhDsa128.slice, BSlhDsa128.slice, BSlhDsa128.slice, List.drop_take, List.take_take, List.drop_drop,
        Nat.min_eq_left (by omega)]
    have hhold11' : BSlhDsa128.slice (halfY xy11) 28 32 =
        withNode (BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) (16 * 14) 16)
          (BSlhDsa128.climb seed (forsAdrs g0) (List.replicate 13 1) 0 pos.val leaf
            (BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) 16 240)).val (pos.val / 2 ^ 13 % 2) := by
      rw [show (13#usize).val = 13 from rfl, BSlhDsa128.Loop.hold_even (by decide)] at hhold11
      rw [hhold11, hpre13, hhold10, show node5.val / 2 = pos.val / 2 ^ 13 by omega,
        Nat.mod_eq_of_lt hn6_lt, show 13 % 256 = 13 from rfl,
        adrsPre_input hadrs (by decide) hn6_lt, hps12,
        hs13, show tree_sig.to_slice.val = tree_sig.val by simp, hi11, show 14 * 16 = 16 * 14 from rfl]
      conv_rhs => rw [show (13 : Nat) = 12 + 1 from rfl, climb_rep1_succ, Nat.zero_add]
      rfl
    -- Level 14: `bin_top_pair` on `y1 = halfY xy11`
    apply spec_bind (halves_spec xy11)
    rintro ⟨⟨a, y1⟩, halves_back1⟩ ⟨ha_raw, hy1_raw, hback5⟩
    step as ⟨s14, hs14⟩; step as ⟨i12, hi12⟩
    have hs14l : s14.length = 256 := by change s14.val.length = 256; rw [hs14]; simp
    apply spec_bind (bin_top_pair_spec y1 14#usize node6 s14 i12 out_pair (by omega))
    rintro ⟨y2, out_pair1⟩ ⟨hy2_23, hout_pair1⟩
    change ok (halves_back1 (a, y2), out_pair1) ⦃ _ => _ ⦄
    rw [spec_ok]
    have hal : a.val.length = 76 := by simp
    have hX : halfX (halves_back1 (a, y2)) = b_slh_dsa_128.toBytes a.val := by
      simp only [halfX, hback5, List.take_left' hal]
    have hY : halfY (halves_back1 (a, y2)) = b_slh_dsa_128.toBytes y2.val := by
      simp only [halfY, hback5, List.drop_left' hal]
    have ha_eq : b_slh_dsa_128.toBytes a.val = halfX xy11 := by rw [ha_raw]; rfl
    have hy1_eq : b_slh_dsa_128.toBytes y1.val = halfY xy11 := by rw [hy1_raw]; rfl
    refine ⟨by rw [hX, ha_eq, hx11, hx10], by rw [hY, hy2_23, hy1_eq, hy11, hy10], ?_⟩
    have hn14 : node6.val / 2 = pos.val / 2 ^ 14 := by rw [hn6, Nat.div_div_eq_div_mul]; rfl
    have hn14_lt : pos.val / 2 ^ 14 < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hpos
    have hps13 : BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) (16 * 14) 16 =
        BSlhDsa128.slice (BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) 16 240) (16 * 13) 16 := by
      rw [BSlhDsa128.slice, BSlhDsa128.slice, BSlhDsa128.slice, List.drop_take, List.take_take, List.drop_drop,
        Nat.min_eq_left (by omega)]
    have hps14 : BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) (16 * 15) 16 =
        BSlhDsa128.slice (BSlhDsa128.slice (b_slh_dsa_128.toBytes tree_sig.val) 16 240) (pathLen (BSlhDsa128.sched 14 0)) 16 := by
      rw [pathLen_sched 14 0 (by decide), BSlhDsa128.slice, BSlhDsa128.slice, BSlhDsa128.slice, List.drop_take, List.take_take,
        List.drop_drop, Nat.min_eq_left (by omega)]
    rw [hout_pair1, hy1_eq, hy11, hy10, hhold11', show (14#usize).val = 14 from rfl, hn14,
      Nat.mod_eq_of_lt hn14_lt, show 14 % 256 = 14 from rfl,
      adrsPre_input hadrs (by decide) hn14_lt, hps13,
      hs14, show tree_sig.to_slice.val = tree_sig.val by simp, hi12,
      show 15 * 16 = 16 * 15 from rfl, hps14]
    conv_rhs =>
      simp only [BSlhDsa128.climbTop, Traced.val_bind, Traced.val_pure, sched_sum 14 0 (by decide)]
      rw [show BSlhDsa128.sched 14 0 = List.replicate 14 1 from rfl, show (14 : Nat) = 13 + 1 from rfl,
        climb_rep1_succ, Nat.zero_add]
    rfl

/-- Shared generic arm of `fors_tree` (handles every valid `(a, fq)` with `1 ≤ a ≤ 32`, `2 * fq + 1 ≤ a`). -/
private theorem fors_tree_generic_spec [HashModel] (seed pre23 : Bytes) (g0 : Nat)
    (hadrs : adrsPre (forsAdrs g0) seed pre23)
    (xy : Array U8 152#usize) (sig : Slice U8) (o : Usize) (pos : U64) (a fq : Usize)
    (buf : Slice U8) (bo : Usize)
    (ha1 : 1 ≤ a.val) (ha32 : a.val ≤ 32) (hfq : 2 * fq.val + 1 ≤ a.val) (hpos : pos.val < 2 ^ 32)
    (hsig : o.val + 16 * (1 + a.val + fq.val) ≤ sig.length) (hbo : bo.val + 48 ≤ buf.length)
    (hx : (halfX xy).take 23 = pre23) (hy : (halfY xy).take 23 = pre23) :
    (do
      let i ← a - fq
      let fn_levels ← i - 1#usize
      let i1 ← b_slh_dsa_128.NB
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) xy { start := i1 }
      let s1 ← b_slh_dsa_128.hash.set_b7 s 0#u8
      let xy1 := index_mut_back s1
      let (s2, index_mut_back1) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) xy1 { start := i1 }
      let i2 ← lift (UScalar.cast .U32 pos)
      let s3 ← b_slh_dsa_128.hash.set_b8 s2 i2
      let xy2 := index_mut_back1 s3
      let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut xy2)
      let i3 ← b_slh_dsa_128.hash.PREFIX
      let i4 ← i1 + i3
      let s5 ← b_slh_dsa_128.put s4 i4 sig o
      let (xy3, leaf_off) ←
        if (fq = 0#usize) && (fn_levels > 0#usize) then do
          let i5 ← lift (pos &&& 1#u64)
          let i6 ← lift (UScalar.cast .Usize i5)
          let i7 ← b_slh_dsa_128.hash.N * i6
          let leaf_off1 ← i3 + i7
          let xy4 := to_slice_mut_back s5
          ok (xy4, leaf_off1)
        else
          let xy4 := to_slice_mut_back s5
          ok (xy4, i3)
      let ((x, y), halves_back) ← b_slh_dsa_128.halves xy3
      let i5 ← i3 + b_slh_dsa_128.hash.N
      let s6 ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) y { «end» := i5 }
      let s7 ← lift (Array.to_slice (Array.make 1#usize [s6]))
      let (s8, to_slice_mut_back1) ← lift (Array.to_slice_mut x)
      let s9 ← b_slh_dsa_128.hash.sha256_to s7 s8 leaf_off
      let i6 ← a - 1#usize
      let i7 ← pos >>> i6
      let i8 ← i7 % 2#u64
      let top ← lift (UScalar.cast .Usize i8)
      let x1 := to_slice_mut_back1 s9
      let xy4 := halves_back (x1, y)
      let i9 ← o + b_slh_dsa_128.hash.N
      let i10 ← b_slh_dsa_128.hash.N * top
      let i11 ← bo + i10
      let (xy5, buf1) ← b_slh_dsa_128.climb xy4 sig i9 pos fq fn_levels buf i11
      let i12 ← 1#usize - top
      let i13 ← b_slh_dsa_128.hash.N * i12
      let i14 ← bo + i13
      let i15 ← a + fq
      let i16 ← b_slh_dsa_128.hash.N * i15
      let i17 ← o + i16
      let buf2 ← b_slh_dsa_128.put buf1 i14 sig i17
      ok (xy5, buf2)) ⦃ (xy', buf') =>
        (halfX xy').take 23 = pre23 ∧
        (halfY xy').take 23 = pre23 ∧
        buf'.length = buf.length ∧
        (b_slh_dsa_128.toBytes buf'.val).take bo.val = (b_slh_dsa_128.toBytes buf.val).take bo.val ∧
        BSlhDsa128.slice (b_slh_dsa_128.toBytes buf'.val) bo.val 32 =
          (BSlhDsa128.climbTop seed (forsAdrs g0) (BSlhDsa128.sched (a.val - 1) fq.val) pos.val
            (BSlhDsa128.th seed (forsAdrs g0 0 pos.val) (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) o.val 16)).val
            (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o.val + 16) (16 * (a.val + fq.val)))).val ⦄ := by
  have hmaxs : sig.length ≤ Usize.max := sig.property
  have hmaxb : buf.length ≤ Usize.max := buf.property
  rw [hN_eq]
  set sk := BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) o.val 16 with hsk_def
  set leaf := (BSlhDsa128.th seed (forsAdrs g0 0 pos.val) sk).val with hleaf_def
  have hsk16 : sk.length = 16 := slice_toBytes_len sig o.val 16 (by omega)
  have hleaf16 : leaf.length = 16 := th_length ..
  step as ⟨i, hi⟩
  step as ⟨fn_levels, hfn⟩
  step as ⟨i1, hi1⟩
  step as ⟨s, index_mut_back, hs_raw, hs_len, hback1⟩
  apply spec_bind (set_b7_toBytes s 0#u8 (by omega))
  intro s1 ⟨hs1, hs1l⟩
  step as ⟨s2, index_mut_back1, hs2_raw, hs2_len, hback2⟩
  step as ⟨i2, hi2⟩
  apply spec_bind (set_b8_toBytes s2 i2 (by omega))
  intro s3 ⟨hs3, hs3l⟩
  step as ⟨s4, to_slice_mut_back, hs4_raw, hback3⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  have hs4l : s4.length = 152 := by change s4.val.length = 152; rw [hs4_raw]; simp
  apply spec_bind (put_toBytes s4 i4 sig o (by rw [hi4, hi1, hi3, hs4l]; decide) (by omega))
  intro s5 ⟨hs5, hs5l⟩
  -- Bytes of `xy3 = to_slice_mut_back s5`
  have hyl_xy : (halfY xy).length = 76 := by simp [halfY]
  have hxy1_bytes : b_slh_dsa_128.toBytes (index_mut_back s1).val =
      halfX xy ++ BSlhDsa128.Loop.setB7 (halfY xy) 0 := by
    have h1 : b_slh_dsa_128.toBytes s1.val = BSlhDsa128.Loop.setB7 (halfY xy) 0 := by
      rw [hs1, hs_raw, hi1, halfY, toBytes_array_drop]; rfl
    have hsb7_len : (BSlhDsa128.Loop.setB7 (halfY xy) 0).length = 76 := by
      unfold BSlhDsa128.Loop.setB7; exact (BSlhDsa128.Loop.writeAt_length _ _ _ (by rw [be_length, hyl_xy]; decide)).trans hyl_xy
    rw [hback1, toBytes_setSlice! _ _ _ (by change i1.val + s1.length ≤ xy.val.length; rw [hs1l, hs_len, hi1]; simp), h1,
      BSlhDsa128.Loop.writeAt, hi1, hsb7_len,
      List.drop_eq_nil_of_le (by simp), List.append_nil, halfX, toBytes_array_take]
  have hi2_val : i2.val = pos.val := by
    rw [hi2, UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt hpos]
  have hxy2_bytes : b_slh_dsa_128.toBytes (index_mut_back1 s3).val =
      halfX xy ++ BSlhDsa128.Loop.setB8 (BSlhDsa128.Loop.setB7 (halfY xy) 0) pos.val := by
    have hs2_bytes : b_slh_dsa_128.toBytes s2.val = BSlhDsa128.Loop.setB7 (halfY xy) 0 := by
      rw [hs2_raw, toBytes_array_drop, hxy1_bytes, hi1, List.drop_left' (by simp [halfX])]
    have h3 : b_slh_dsa_128.toBytes s3.val = BSlhDsa128.Loop.setB8 (BSlhDsa128.Loop.setB7 (halfY xy) 0) pos.val := by
      rw [hs3, hs2_bytes, hi2_val]
    have hsb78_len : (BSlhDsa128.Loop.setB8 (BSlhDsa128.Loop.setB7 (halfY xy) 0) pos.val).length = 76 :=
      (BSlhDsa128.Loop.setB78 (halfY xy) 0 pos.val (by omega)).1.trans hyl_xy
    have hsb7_len : (BSlhDsa128.Loop.setB7 (halfY xy) 0).length = 76 := by
      unfold BSlhDsa128.Loop.setB7; exact (BSlhDsa128.Loop.writeAt_length _ _ _ (by rw [be_length, hyl_xy]; decide)).trans hyl_xy
    rw [hback2, toBytes_setSlice! _ _ _ (by change i1.val + s3.length ≤ (index_mut_back s1).val.length; rw [hs3l, hs2_len, hi1]; simp), h3,
      BSlhDsa128.Loop.writeAt, hi1, hxy1_bytes, List.take_left' (by simp [halfX]), hsb78_len,
      List.drop_eq_nil_of_le (by rw [List.length_append, show (halfX xy).length = 76 by simp [halfX], hsb7_len]),
      List.append_nil]
  have hxy3_bytes : b_slh_dsa_128.toBytes (to_slice_mut_back s5).val =
      halfX xy ++ BSlhDsa128.Loop.put (BSlhDsa128.Loop.setB8 (BSlhDsa128.Loop.setB7 (halfY xy) 0) pos.val) 28
        (b_slh_dsa_128.toBytes sig.val) o.val := by
    rw [hback3, from_slice_val _ _ (by rw [hs5l, hs4l]; rfl), hs5, hs4_raw, hxy2_bytes,
      hi4, hi1, hi3, BSlhDsa128.Loop.put, BSlhDsa128.Loop.put, BSlhDsa128.Loop.writeAt, BSlhDsa128.Loop.writeAt]
    have hxl : (halfX xy).length = 76 := by simp [halfX]
    rw [List.take_append, hxl, List.take_of_length_le (by omega), show 76 + 28 - 76 = 28 by omega,
      List.drop_append, hxl, List.drop_eq_nil_of_le (by omega), List.nil_append,
      show 76 + 28 + (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) o.val 16).length - 76 =
        28 + (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) o.val 16).length by omega]
    simp only [List.append_assoc]
  -- `leaf_off` branch
  refine spec_bind (Pₘ := fun (xy3, leaf_off) =>
    xy3 = to_slice_mut_back s5 ∧
    leaf_off.val = if fq.val = 0 ∧ 0 < fn_levels.val then 28 + 16 * (pos.val % 2) else 28) ?_ ?_
  · split
    · rename_i hcond
      have hc' : fq.val = 0 ∧ 0 < fn_levels.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact ⟨by rw [hcond.1]; rfl, by scalar_tac⟩
      step as ⟨i5, hi5, _⟩
      step as ⟨i6, hi6⟩
      have hi5_v : i5.val = pos.val % 2 := by rw [hi5, UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
      have hi6_v : i6.val = pos.val % 2 := by
        rw [hi6, UScalar.cast_val_eq, hi5_v]
        exact Nat.mod_eq_of_lt (by have := Nat.mod_lt pos.val (by decide : 0 < 2); scalar_tac)
      step as ⟨i7, hi7⟩
      apply spec_bind (Usize.add_spec (x := i3) (y := i7) (by have := Nat.mod_lt pos.val (by decide : 0 < 2); scalar_tac))
      intro leaf_off1 hlo1
      change ok (to_slice_mut_back s5, leaf_off1) ⦃ _ => _ ⦄
      rw [spec_ok]
      exact ⟨rfl, by simp only [hc', and_self, ↓reduceIte]; rw [hlo1, hi3, hi7, hi6_v]⟩
    · rename_i hcond
      have hc' : ¬ (fq.val = 0 ∧ 0 < fn_levels.val) := by
        intro ⟨h1, h2⟩; apply hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨UScalar.eq_of_val_eq h1, by scalar_tac⟩
      change ok (to_slice_mut_back s5, i3) ⦃ _ => _ ⦄
      rw [spec_ok]
      exact ⟨rfl, by simp only [hc', ↓reduceIte]; exact hi3⟩
  · rintro ⟨xy3, leaf_off⟩ ⟨rfl, hlo_val⟩
    have hlo_ge28 : 28 ≤ leaf_off.val := by rw [hlo_val]; split <;> omega
    have hlo_le44 : leaf_off.val + 32 ≤ 76 := by
      have := Nat.mod_lt pos.val (by decide : 0 < 2)
      rw [hlo_val]; split <;> omega
    apply spec_bind (halves_spec (to_slice_mut_back s5))
    rintro ⟨⟨x, y⟩, halves_back⟩ ⟨hx_raw, hy_raw, hback4⟩
    have hx_eq : b_slh_dsa_128.toBytes x.val = halfX xy := by
      rw [hx_raw, toBytes_array_take, hxy3_bytes, List.take_left' (by simp [halfX])]
    have hy_eq : b_slh_dsa_128.toBytes y.val =
        BSlhDsa128.Loop.put (BSlhDsa128.Loop.setB8 (BSlhDsa128.Loop.setB7 (halfY xy) 0) pos.val) 28 (b_slh_dsa_128.toBytes sig.val) o.val := by
      rw [hy_raw, toBytes_array_drop, hxy3_bytes, List.drop_left' (by simp [halfX])]
    have hy_23 : (b_slh_dsa_128.toBytes y.val).take 23 = pre23 := by
      obtain ⟨hbl, _, hb23, _⟩ := BSlhDsa128.Loop.setB78 (halfY xy) 0 pos.val (by omega)
      rw [hy_eq, BSlhDsa128.Loop.put, BSlhDsa128.Loop.take_writeAt _ _ _ _ (by omega) (by omega), hb23, hy]
    have hy_44 : (b_slh_dsa_128.toBytes y.val).take 44 = tweakInput seed (forsAdrs g0 0 pos.val) sk := by
      obtain ⟨hbl, hb28, _, _⟩ := BSlhDsa128.Loop.setB78 (halfY xy) 0 pos.val (by omega)
      have htake := BSlhDsa128.Loop.take_writeAt_end (BSlhDsa128.Loop.setB8 (BSlhDsa128.Loop.setB7 (halfY xy) 0) pos.val) sk 28 (by omega)
      rw [hsk16] at htake
      rw [hy_eq, BSlhDsa128.Loop.put, ← hsk_def, htake, hb28, hy, adrsPre_input hadrs (by omega) hpos]
    step as ⟨i5, hi5⟩
    step as ⟨s6, hs6, _⟩
    step as ⟨s7, hs7⟩
    step as ⟨s8, to_slice_mut_back1, hs8, hback_x1⟩
    have hs8l : s8.length = 76 := by change s8.val.length = 76; rw [hs8]; simp
    apply spec_bind (sha256_to_toBytes s7 s8 leaf_off (by omega))
    intro s9 ⟨hs9, hs9l⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7, _⟩
    step as ⟨i8, hi8⟩
    step as ⟨top, htop⟩
    have htop_val : top.val = pos.val / 2 ^ (a.val - 1) % 2 := by
      have hi7_v : i7.val = pos.val / 2 ^ (a.val - 1) := by rw [hi7, hi6, Nat.shiftRight_eq_div_pow]
      have hi8_v : i8.val = pos.val / 2 ^ (a.val - 1) % 2 := by rw [hi8, hi7_v]
      rw [htop, UScalar.cast_val_eq, hi8_v]
      exact Nat.mod_eq_of_lt (by have := Nat.mod_lt (pos.val / 2 ^ (a.val - 1)) (by decide : 0 < 2); scalar_tac)
    have htop_cases : top.val = 0 ∨ top.val = 1 := by omega
    step as ⟨i9, hi9⟩
    step as ⟨i10, hi10⟩
    step as ⟨i11, hi11⟩
    set xy4 := halves_back (to_slice_mut_back1 s9, y)
    have hs7_flat : b_slh_dsa_128.toBytes (s7.val.flatMap Slice.val) = (b_slh_dsa_128.toBytes y.val).take 44 := by
      rw [hs7]
      have hmk : (Array.make 1#usize [s6]).to_slice.val = [s6] := by simp
      have hs6' : b_slh_dsa_128.toBytes s6.val = (b_slh_dsa_128.toBytes y.val).take 44 := by
        rw [hs6, list_slice_eq, hi5, hi3, toBytes_slice]; simp [BSlhDsa128.slice]
      rw [hmk, flatMap_slice1, hs6']
    have hx1_bytes : b_slh_dsa_128.toBytes (to_slice_mut_back1 s9).val =
        BSlhDsa128.Loop.writeAt (halfX xy) leaf_off.val
          (HashModel.sha256 (tweakInput seed (forsAdrs g0 0 pos.val) sk)).toList := by
      rw [hback_x1, from_slice_val _ _ (by rw [hs9l, hs8l]; rfl), hs9, hs8, hx_eq, hs7_flat, hy_44]
    have hx1l : (to_slice_mut_back1 s9).val.length = 76 := by simp
    have hX4 : halfX xy4 = b_slh_dsa_128.toBytes (to_slice_mut_back1 s9).val := by
      simp only [xy4, halfX, hback4, List.take_left' hx1l]
    have hY4 : halfY xy4 = b_slh_dsa_128.toBytes y.val := by
      simp only [xy4, halfY, hback4, List.drop_left' hx1l]
    have hX4_23 : (halfX xy4).take 23 = pre23 := by
      rw [hX4, hx1_bytes, BSlhDsa128.Loop.take_writeAt _ _ _ _ (by omega) (by simp [halfX]; omega), hx]
    have hX4_leaf : BSlhDsa128.slice (halfX xy4) (if fq.val = 0 ∧ 0 < fn_levels.val then 28 + 16 * (pos.val % 2) else 28) 16 = leaf := by
      rw [hX4, hx1_bytes, ← hlo_val, BSlhDsa128.Loop.slice_writeAt _ _ _ _ (by simp) (by rw [show (halfX xy).length = 76 by simp [halfX]]; omega), hleaf_def]
      rfl
    apply spec_bind (climb_spec seed pre23 (forsAdrs g0) hadrs leaf hleaf16 xy4 sig i9 pos fq fn_levels buf i11
      (by omega) (by omega) hpos (by omega) (by omega) hX4_23 (by rw [hY4]; exact hy_23) hX4_leaf)
    rintro ⟨xy5, buf1⟩ ⟨hx5, hy5, hbl1, w, hw16, hw32, hw_climb, hbuf1⟩
    step as ⟨i12, hi12⟩
    step as ⟨i13, hi13⟩
    step as ⟨i14, hi14⟩
    step as ⟨i15, hi15⟩
    step as ⟨i16, hi16⟩
    step as ⟨i17, hi17⟩
    apply spec_bind (put_toBytes buf1 i14 sig i17 (by omega) (by omega))
    intro buf2 ⟨hbuf2, hbl2⟩
    simp only [spec_ok]
    have htopSib_len : (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) i17.val 16).length = 16 :=
      slice_toBytes_len sig i17.val 16 (by omega)
    have hcombine := write_node_then_sib_top (b_slh_dsa_128.toBytes buf.val) w
      (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) i17.val 16) bo.val top.val htop_cases
      (by rw [b_slh_dsa_128.toBytes_length]; exact hbo) hw16 hw32 htopSib_len
    dsimp only at hcombine
    have hbuf2_eq : b_slh_dsa_128.toBytes buf2.val =
        BSlhDsa128.Loop.writeAt (BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes buf.val) (bo.val + 16 * top.val) w)
          (bo.val + 16 * (1 - top.val)) (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) i17.val 16) := by
      rw [hbuf2, BSlhDsa128.Loop.put, hbuf1, hi11, hi10, hi14, hi13, hi12]
    refine ⟨hx5, hy5, by rw [hbl2, hbl1], by rw [hbuf2_eq]; exact hcombine.1, ?_⟩
    rw [hbuf2_eq, hcombine.2, hw_climb]
    have hfn_add : fn_levels.val + fq.val = a.val - 1 := by omega
    have hpl : pathLen (BSlhDsa128.sched (a.val - 1) fq.val) = 16 * (fn_levels.val + 2 * fq.val) := by
      rw [pathLen_sched _ _ (by omega)]; omega
    have hpath_take : BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) i9.val (16 * (fn_levels.val + 2 * fq.val)) =
        (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o.val + 16) (16 * (a.val + fq.val))).take
          (pathLen (BSlhDsa128.sched (a.val - 1) fq.val)) := by
      rw [hpl, hi9, BSlhDsa128.slice, BSlhDsa128.slice, List.take_take, Nat.min_eq_left (by omega)]
    have htopSib_eq : BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) i17.val 16 =
        BSlhDsa128.slice (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o.val + 16) (16 * (a.val + fq.val)))
          (pathLen (BSlhDsa128.sched (a.val - 1) fq.val)) 16 := by
      rw [hpl, BSlhDsa128.slice, BSlhDsa128.slice, BSlhDsa128.slice, List.drop_take, List.take_take, List.drop_drop,
        Nat.min_eq_left (by omega), hi17, hi16, hi15]
      congr 2; omega
    have hclimb_congr := climb_path_congr seed (forsAdrs g0) (BSlhDsa128.sched (a.val - 1) fq.val) 0 pos.val leaf
      (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) i9.val (16 * (fn_levels.val + 2 * fq.val)))
      (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o.val + 16) (16 * (a.val + fq.val)))
      (by rw [hpath_take, List.take_take, Nat.min_eq_left (Nat.le_refl _)])
    rw [hfn_add, hclimb_congr, htopSib_eq, htop_val]
    simp only [BSlhDsa128.climbTop, Traced.val_bind, Traced.val_pure, sched_sum (a.val - 1) fq.val (by omega)]

/-- `fors_tree` never panics for any valid FORS parameters (`1 ≤ a ≤ 32`, `2 * fq + 1 ≤ a`), preserves
bytes `0..23` of `xy` and `buf[0..bo]`, and writes one FORS tree's 32-byte folded top
`(BSlhDsa128.climbTop …).val` at `buf[bo..bo+32]`. -/
theorem fors_tree_spec [HashModel] (seed pre23 : Bytes) (g0 : Nat)
    (hadrs : adrsPre (forsAdrs g0) seed pre23)
    (xy : Array U8 152#usize) (sig : Slice U8) (o : Usize) (pos : U64) (a fq : Usize)
    (buf : Slice U8) (bo : Usize)
    (ha1 : 1 ≤ a.val) (ha32 : a.val ≤ 32) (hfq : 2 * fq.val + 1 ≤ a.val) (hpos : pos.val < 2 ^ 32)
    (hsig : o.val + 16 * (1 + a.val + fq.val) ≤ sig.length) (hbo : bo.val + 48 ≤ buf.length)
    (hx : (halfX xy).take 23 = pre23) (hy : (halfY xy).take 23 = pre23) :
    b_slh_dsa_128.fors_tree xy sig o pos a fq buf bo ⦃ (xy', buf') =>
      (halfX xy').take 23 = pre23 ∧
      (halfY xy').take 23 = pre23 ∧
      buf'.length = buf.length ∧
      (b_slh_dsa_128.toBytes buf'.val).take bo.val = (b_slh_dsa_128.toBytes buf.val).take bo.val ∧
      BSlhDsa128.slice (b_slh_dsa_128.toBytes buf'.val) bo.val 32 =
        (BSlhDsa128.climbTop seed (forsAdrs g0) (BSlhDsa128.sched (a.val - 1) fq.val) pos.val
          (BSlhDsa128.th seed (forsAdrs g0 0 pos.val) (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) o.val 16)).val
          (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o.val + 16) (16 * (a.val + fq.val)))).val ⦄ := by
  unfold b_slh_dsa_128.fors_tree
  have hmaxs : sig.length ≤ Usize.max := sig.property
  have hmaxb : buf.length ≤ Usize.max := buf.property
  split
  · rename_i hfq0
    split
    · rename_i ha15
      rw [hN_eq]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨s, hs, hsl⟩
      have hs256 : s.length = 256 := by omega
      step as ⟨r, hr⟩
      step as ⟨a1, ha1_post⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨s1, index_mut_back, hs1, hs1l, hback_b⟩
      have hs1_48 : s1.length = 48 := by omega
      step as ⟨r1, try_from_back, hr1, hback_r⟩
      step as ⟨a2, unwrap_back, ha2_post, hback_u⟩
      apply spec_bind (fors_tree15_spec seed pre23 g0 hadrs xy a1 pos a2 hpos hx hy)
      rintro ⟨xy1, a3⟩ ⟨hx1, hy1, ha3⟩
      change ok (xy1, index_mut_back (try_from_back (unwrap_back a3))) ⦃ _ => _ ⦄
      rw [spec_ok]
      have ha1_val : a1.val = s.val := by
        have := ha1_post; rw [hr] at this; rw [core.result.Result.Ok.inj this.symm]; simp
      have ha1_bytes : b_slh_dsa_128.toBytes a1.val = BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) o.val 256 := by
        rw [ha1_val, hs, list_slice_eq, hi1, hi, toBytes_slice]; simp [BSlhDsa128.slice]
      have hbuf1_bytes : b_slh_dsa_128.toBytes (index_mut_back (try_from_back (unwrap_back a3))).val =
          BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes buf.val) bo.val (b_slh_dsa_128.toBytes a3.val) := by
        rw [hback_b, hback_u, hback_r, Slice.setSlice!_val,
          toBytes_setSlice! _ _ _ (by change bo.val + a3.val.length ≤ buf.length; simp; omega)]
      have hbuf1_len : (index_mut_back (try_from_back (unwrap_back a3))).length = buf.length := by
        change (index_mut_back (try_from_back (unwrap_back a3))).val.length = buf.length
        rw [hback_b, hback_u, hback_r, Slice.setSlice!_val, List.length_setSlice!]
      have hsk_eq : (b_slh_dsa_128.toBytes a1.val).take 16 = BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) o.val 16 := by
        rw [ha1_bytes, BSlhDsa128.slice, BSlhDsa128.slice, List.take_take, Nat.min_eq_left (by omega)]
      have hpath_eq : BSlhDsa128.slice (b_slh_dsa_128.toBytes a1.val) 16 240 =
          BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o.val + 16) 240 := by
        rw [ha1_bytes, BSlhDsa128.slice, BSlhDsa128.slice, BSlhDsa128.slice, List.drop_take, List.take_take, List.drop_drop,
          Nat.min_eq_left (by omega)]
      refine ⟨hx1, hy1, hbuf1_len, ?_, ?_⟩
      · rw [hbuf1_bytes, BSlhDsa128.Loop.take_writeAt _ _ _ _ (Nat.le_refl _) (by rw [b_slh_dsa_128.toBytes_length]; change bo.val ≤ buf.length; omega)]
      · rw [hbuf1_bytes, BSlhDsa128.Loop.slice_writeAt _ _ _ _ (by simp) (by rw [b_slh_dsa_128.toBytes_length]; change bo.val ≤ buf.length; omega),
          ha3, hsk_eq, hpath_eq, hfq0, ha15]
    · exact fors_tree_generic_spec seed pre23 g0 hadrs xy sig o pos a fq buf bo ha1 ha32 hfq hpos hsig hbo hx hy
  · exact fors_tree_generic_spec seed pre23 g0 hadrs xy sig o pos a fq buf bo ha1 ha32 hfq hpos hsig hbo hx hy

/-! ### 5. `layer` -/

set_option maxHeartbeats 1000000 in
/-- `layer` never panics for any valid layer `j < d` of a valid parameter set, verifies the WOTS+C
signature on `P = workBuf[28..28+plen]` (rejecting iff `wotsPkFromSig = none`), and when accepted:
- below the top layer (`j + 1 < d`), preserves `seed` in `workX[0..16]`, `workY[0..16]`, `workBuf[0..16]`
  and writes the 32-byte folded top `(BSlhDsa128.climbTop …).val` at `workBuf[28..60]`;
- at the top layer (`j + 1 = d`), writes the 16-byte root `(BSlhDsa128.climb …).val` at `workBuf[0..16]`. -/
theorem layer_spec [HashModel] (rp : b_slh_dsa_128.Params) (seed : Bytes) (hseed : seed.length = 16)
    (work : Array U8 2244#usize) (sig : Slice U8) (o j : Usize) (g : U64) (plen : Usize)
    (hj_lt : j.val < rp.layers.val) (hd : rp.layers.val = 1 ∨ rp.layers.val = 2)
    (hh_lo : 1 ≤ (rp.tree_heights.val[j.val]!).val) (hh_hi : (rp.tree_heights.val[j.val]!).val ≤ 32)
    (hq_ok : if j.val + 1 < rp.layers.val then 2 * (rp.tree_quat.val[j.val]!).val + 1 ≤ (rp.tree_heights.val[j.val]!).val
             else 2 * (rp.tree_quat.val[j.val]!).val ≤ (rp.tree_heights.val[j.val]!).val)
    (hlgw1 : 1 ≤ rp.wots_bits.val) (hlgw8 : rp.wots_bits.val ≤ 8)
    (hl128 : rp.wots_chains.val ≤ 128) (hllgw : rp.wots_chains.val * rp.wots_bits.val ≤ 256)
    (hplen : plen.val ≤ 512)
    (hsig : o.val + 4 + 16 * rp.wots_chains.val +
      16 * ((rp.tree_heights.val[j.val]!).val + (rp.tree_quat.val[j.val]!).val) ≤ sig.length)
    (hseedX : (workX work).take 16 = seed) (hseedY : (workY work).take 16 = seed)
    (hseedB : (workBuf work).take 16 = seed) :
    b_slh_dsa_128.layer rp work sig o j g plen ⦃ (b, work') =>
      let hj := (rp.tree_heights.val[j.val]!).val
      let qj := (rp.tree_quat.val[j.val]!).val
      let P := BSlhDsa128.slice (workBuf work) 28 plen.val
      let ctr := BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) o.val 4
      let chains := BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o.val + 4) (16 * rp.wots_chains.val)
      let path := BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o.val + 4 + 16 * rp.wots_chains.val) (16 * (hj + qj))
      match (BSlhDsa128.wotsPkFromSig (toSpec rp) seed j.val g.val P ctr chains).val with
      | none => b = false
      | some pk =>
        b = true ∧
        if j.val + 1 < rp.layers.val then
          (workX work').take 16 = seed ∧
          (workY work').take 16 = seed ∧
          (workBuf work').take 16 = seed ∧
          BSlhDsa128.slice (workBuf work') 28 32 =
            (BSlhDsa128.climbTop seed (treeAdrs j.val (g.val / 2 ^ hj)) (BSlhDsa128.sched (hj - 1) qj)
              (g.val % 2 ^ hj) pk path).val
        else
          (workBuf work').take 16 =
            (BSlhDsa128.climb seed (treeAdrs j.val (g.val / 2 ^ hj)) (BSlhDsa128.sched hj qj) 0
              (g.val % 2 ^ hj) pk path).val ⦄ := by
  unfold b_slh_dsa_128.layer
  have hmaxs : sig.length ≤ Usize.max := sig.property
  have hj2 : j.val < 2 := by omega
  set hj := (rp.tree_heights.val[j.val]!).val with hhj_def
  set qj := (rp.tree_quat.val[j.val]!).val with hqj_def
  set P := BSlhDsa128.slice (workBuf work) 28 plen.val with hP_def
  set ctr := BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) o.val 4 with hctr_def
  set chains := BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o.val + 4) (16 * rp.wots_chains.val) with hch_def
  set path := BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o.val + 4 + 16 * rp.wots_chains.val) (16 * (hj + qj)) with hpath_def
  have hP_len : P.length = plen.val := by rw [hP_def, BSlhDsa128.slice]; simp [workBuf_length]; omega
  have hctr_len : ctr.length = 4 := slice_toBytes_len sig o.val 4 (by omega)
  step as ⟨l, hl⟩
  step as ⟨i, hi⟩
  step as ⟨h, hh⟩
  step as ⟨i1, hi1⟩
  step as ⟨q, hq⟩
  have hl_v : l.val = rp.wots_chains.val := by
    rw [hl, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
  have hh_v : h.val = hj := by
    rw [hh, UScalar.cast_val_eq, hi, ← getElem!_pos rp.tree_heights.val j.val (by simp; omega),
      Nat.mod_eq_of_lt (by scalar_tac)]
  have hq_v : q.val = qj := by
    rw [hq, UScalar.cast_val_eq, hi1, ← getElem!_pos rp.tree_quat.val j.val (by simp; omega),
      Nat.mod_eq_of_lt (by scalar_tac)]
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨buf, index_mut_back, hbuf_raw, hbuf_len, hback_w⟩
  step as ⟨i4, hi4⟩
  have hj_cast : i4.val = j.val := by
    rw [hi4, UScalar.cast_val_eq, UScalarTy.U8_numBits_eq, Nat.mod_eq_of_lt (by omega)]
  apply spec_bind (set_adrs_toBytes buf b_slh_dsa_128.hash.WOTS_DIGEST i4 g (by omega))
  intro buf1 ⟨hbuf1, hbuf1_len⟩
  have hbuf1_2092 : buf1.length = 2092 := by omega
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  step as ⟨s, index_mut_back1, hs_raw, hs_len, hback_b1⟩
  step as ⟨i9, hi9⟩
  step as ⟨s1, hs1_raw, hs1_len⟩
  step as ⟨s2, hs2_raw⟩
  have hbuf2_len : (index_mut_back1 s2).length = 2092 := by
    change (index_mut_back1 s2).val.length = 2092
    rw [hback_b1, Slice.setSlice!_val, List.length_setSlice!]
    exact hbuf1_2092
  step as ⟨i10, hi10⟩
  step as ⟨i11, hi11⟩
  step as ⟨s3, hs3_raw, hs3_len⟩
  step as ⟨s4, hs4_raw⟩
  -- Compute exact bytes of `buf1`, `buf2 = index_mut_back1 s2`, and `s4`
  have hbuf_eq : b_slh_dsa_128.toBytes buf.val = workBuf work := by
    rw [hbuf_raw, hi3, hi2, toBytes_array_drop, workBuf]
  have hWD : b_slh_dsa_128.hash.WOTS_DIGEST.val = 5 := by unfold b_slh_dsa_128.hash.WOTS_DIGEST; rfl
  have hWD_adrs : be b_slh_dsa_128.hash.WOTS_DIGEST.val 1 ++ be i4.val 1 ++ be g.val 5 ++ be 0 1 ++ be 0 4 =
      (Adrs.wotsDigest j.val g.val).encode := by
    rw [hWD, hj_cast]; simp [Adrs.encode, Adrs.fields]
  have hbuf1_eq : b_slh_dsa_128.toBytes buf1.val =
      seed ++ (Adrs.wotsDigest j.val g.val).encode ++ (workBuf work).drop 28 := by
    rw [hbuf1, hbuf_eq, hseedB, hWD_adrs]
  have h28_wd : (seed ++ (Adrs.wotsDigest j.val g.val).encode).length = 28 := by
    simp [hseed, Adrs.encode, Adrs.fields, be_length]
  have hbuf2_bytes : b_slh_dsa_128.toBytes (index_mut_back1 s2).val =
      BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes buf1.val) (28 + plen.val) ctr := by
    have hs2_bytes : b_slh_dsa_128.toBytes s2.val = ctr := by
      rw [hs2_raw, hs1_raw, list_slice_eq, hi9, toBytes_slice, hctr_def]; simp [BSlhDsa128.slice]
    rw [hback_b1, Slice.setSlice!_val,
      toBytes_setSlice! _ _ _ (by change i6.val + s2.length ≤ buf1.length; rw [hs2_raw, hs1_len, hi9, hi6, hi5, hbuf1_2092]; omega),
      hs2_bytes, hi6, hi5]
  have hbuf2_take : (b_slh_dsa_128.toBytes (index_mut_back1 s2).val).take (28 + plen.val + 4) =
      wotsDigestInput seed j.val g.val P ctr := by
    rw [hbuf2_bytes, show 28 + plen.val + 4 = 28 + plen.val + ctr.length by omega,
      BSlhDsa128.Loop.take_writeAt_end _ _ (28 + plen.val) (by rw [b_slh_dsa_128.toBytes_length]; change 28 + plen.val ≤ buf1.length; omega),
      hbuf1_eq, List.take_append, h28_wd, List.take_of_length_le (by omega),
      show 28 + plen.val - 28 = plen.val by omega]
    simp [wotsDigestInput, tweakInput, hP_def, BSlhDsa128.slice, List.append_assoc]
  have hbuf2_take28 : (b_slh_dsa_128.toBytes (index_mut_back1 s2).val).take 28 =
      seed ++ (Adrs.wotsDigest j.val g.val).encode := by
    rw [hbuf2_bytes, BSlhDsa128.Loop.take_writeAt _ _ _ _ (by omega) (by rw [b_slh_dsa_128.toBytes_length]; change 28 + plen.val ≤ buf1.length; omega),
      hbuf1_eq, List.take_left' h28_wd]
  -- Hash `cd`
  apply spec_bind (b_slh_dsa_128.hash.sha256_spec s4)
  intro cd hcd
  have hcd_eq : b_slh_dsa_128.toBytes cd.val = (BSlhDsa128.hash (wotsDigestInput seed j.val g.val P ctr)).val := by
    have hs4_flat : b_slh_dsa_128.toBytes (s4.val.flatMap Slice.val) = wotsDigestInput seed j.val g.val P ctr := by
      rw [hs4_raw]
      have hmk : (Array.make 1#usize [s3]).to_slice.val = [s3] := by simp
      have hs3' : b_slh_dsa_128.toBytes s3.val = (b_slh_dsa_128.toBytes (index_mut_back1 s2).val).take (28 + plen.val + 4) := by
        rw [hs3_raw, list_slice_eq, hi11, hi10, hi5, toBytes_slice]; simp [BSlhDsa128.slice]
      rw [hmk, flatMap_slice1, hs3', hbuf2_take]
    rw [hcd, hs4_flat]; rfl
  -- Prepare `work1 = index_mut_back (index_mut_back1 s2)` for `wots_layer`
  set work1 := index_mut_back (index_mut_back1 s2) with hwork1_def
  have hwork1_bytes : b_slh_dsa_128.toBytes work1.val =
      (b_slh_dsa_128.toBytes work.val).take 152 ++ b_slh_dsa_128.toBytes (index_mut_back1 s2).val := by
    rw [hwork1_def, hback_w, hi3, hi2,
      toBytes_setSlice! _ _ _ (by change 152 + (index_mut_back1 s2).length ≤ work.val.length; rw [hbuf2_len]; simp),
      BSlhDsa128.Loop.writeAt, b_slh_dsa_128.toBytes_length, show (index_mut_back1 s2).val.length = 2092 from hbuf2_len,
      List.drop_eq_nil_of_le (by simp), List.append_nil]
  have hwork1X : (workX work1).take 16 = seed := by
    rw [workX, hwork1_bytes, List.take_append_of_le_length (by simp), List.take_take, Nat.min_eq_left (by omega)]
    simpa [workX, List.take_take] using hseedX
  have hwork1Y : (workY work1).take 16 = seed := by
    have hYeq : workY work1 = workY work := by
      rw [workY, workY, hwork1_bytes, BSlhDsa128.slice, BSlhDsa128.slice, List.drop_append_of_le_length (by simp),
        List.take_append_of_le_length (by simp), List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rw [hYeq]; exact hseedY
  have hwork1B : workBuf work1 = b_slh_dsa_128.toBytes (index_mut_back1 s2).val := by
    rw [workBuf, hwork1_bytes, List.drop_left' (by simp)]
  -- Call `wots_layer`
  apply spec_bind (wots_layer_spec rp seed hseed work1 sig o j g cd hlgw1 hlgw8 hl128 hllgw
    (by omega) (by omega) hwork1X hwork1Y)
  rintro ⟨b, work2⟩ hwots
  change (if b = true then _ else ok (false, work2)) ⦃ _ => _ ⦄
  simp only [BSlhDsa128.wotsPkFromSig, Traced.val_bind]
  rw [← hcd_eq]
  cases hdig : BSlhDsa128.digits (toSpec rp) (b_slh_dsa_128.toBytes cd.val) with
  | none =>
    rw [hdig] at hwots
    subst hwots
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, Traced.val_pure]
    rfl
  | some cs =>
    rw [hdig] at hwots
    obtain ⟨rfl, hX2, hY2, hB2_28, hB2_ends⟩ := hwots
    simp only [↓reduceIte, Traced.val_bind, Traced.val_pure]
    -- Now in the `if b` true branch: compute WOTS PK leaf hash and climb
    step as ⟨s5, to_slice_mut_back, hs5, hback_w2⟩
    have hs5l : s5.length = 2244 := by change s5.val.length = 2244; rw [hs5]; simp
    step as ⟨i12, hi12⟩
    step as ⟨xy_s, buf3, split_at_mut_back, hlen_xys, hlen_buf3, hsplit1, hsplit2, hsplit3⟩
    have hxy_s_152 : xy_s.length = 152 := by omega
    step as ⟨r, try_from_back, hr_raw, hback_r⟩
    step as ⟨xy, unwrap_back, hxy_raw, hback_u⟩
    step as ⟨i13, hi13, _⟩
    have hi13_val : i13.val = 2 ^ hj := by
      have hlt : 2 ^ hj < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [hi13, Nat.shiftLeft_eq, Nat.one_mul, hh_v,
        show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.mod_eq_of_lt hlt]
    have hi13_pos : 0 < i13.val := by rw [hi13_val]; exact Nat.two_pow_pos _
    step as ⟨leaf, hleaf⟩
    step as ⟨i14, hi14⟩
    step as ⟨i15, hi15, _⟩
    have hleaf_val : leaf.val = g.val % 2 ^ hj := by rw [hleaf, hi13_val]
    have hleaf_lt : leaf.val < 2 ^ 32 := by
      have h1 : g.val % 2 ^ hj < 2 ^ hj := Nat.mod_lt _ (Nat.two_pow_pos _)
      have h2 : 2 ^ hj ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hh_hi
      omega
    have hi15_val : i15.val = g.val / 2 ^ hj := by rw [hi15, hh_v, Nat.shiftRight_eq_div_pow]
    have hi14_val : i14.val = j.val := by
      rw [hi14, UScalar.cast_val_eq, UScalarTy.U8_numBits_eq, Nat.mod_eq_of_lt (by omega)]
    apply spec_bind (set_adrs2_toBytes xy b_slh_dsa_128.hash.TREE i14 i15)
    intro xy1 ⟨hxy1X, hxy1Y⟩
    rw [hN_eq]
    have hbuf3_len : buf3.length = 2092 := by
      change buf3.val.length = 2092; rw [hsplit2, hs5, hi12, hi2]; simp
    step as ⟨buf4, hbuf4⟩
    step as ⟨i16, hi16⟩
    step as ⟨i17, hi17⟩
    have hi17_val : i17.val = rp.layers.val := by
      rw [hi17, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
    -- Compute `n`
    refine spec_bind (Pₘ := fun n =>
      n.val = if j.val + 1 < rp.layers.val then hj - qj - 1 else hj - qj) ?_ ?_
    · split
      · rename_i hlt_d
        have hlt_d' : j.val + 1 < rp.layers.val := by scalar_tac
        have hhq : 2 * qj + 1 ≤ hj := by simpa [hlt_d'] using hq_ok
        step as ⟨i18, hi18⟩
        step as ⟨n', hn'⟩
        simp only [hlt_d', ↓reduceIte]
        rw [hn', hi18, hh_v, hq_v]
      · rename_i hge_d
        have hge_d' : ¬ j.val + 1 < rp.layers.val := by scalar_tac
        have hhq : 2 * qj ≤ hj := by simpa [hge_d'] using hq_ok
        step as ⟨n', hn'⟩
        simp only [hge_d', ↓reduceIte]
        rw [hn', hh_v, hq_v]
    · intro n hn_val
      have hqn : q.val ≤ n.val := by
        rw [hq_v, hn_val]
        by_cases hlt : j.val + 1 < rp.layers.val
        · simp only [hlt, ↓reduceIte] at hq_ok ⊢; omega
        · simp only [hlt, ↓reduceIte] at hq_ok ⊢; omega
      step as ⟨i18, hi18⟩
      step as ⟨so, hso⟩
      -- Compute `leaf_off`
      refine spec_bind (Pₘ := fun leaf_off =>
        leaf_off.val = if q.val = 0 ∧ 0 < n.val then 28 + 16 * (leaf.val % 2) else 28) ?_ ?_
      · split
        · rename_i hcond
          have hc' : q.val = 0 ∧ 0 < n.val := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            exact ⟨by rw [hcond.1]; rfl, by scalar_tac⟩
          step as ⟨i19, hi19, _⟩
          step as ⟨i20, hi20⟩
          have hi19_v : i19.val = leaf.val % 2 := by rw [hi19, UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
          have hi20_v : i20.val = leaf.val % 2 := by
            rw [hi20, UScalar.cast_val_eq, hi19_v]
            exact Nat.mod_eq_of_lt (by have := Nat.mod_lt leaf.val (by decide : 0 < 2); scalar_tac)
          step as ⟨i21, hi21⟩
          step as ⟨lo', hlo'⟩
          simp only [hc', and_self, ↓reduceIte]
          rw [hlo', hi5, hi21, hi20_v]
        · rename_i hcond
          have hc' : ¬ (q.val = 0 ∧ 0 < n.val) := by
            intro ⟨h1, h2⟩; apply hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨UScalar.eq_of_val_eq h1, by scalar_tac⟩
          rw [spec_ok]
          simp only [hc', ↓reduceIte]; exact hi5
      · intro leaf_off hlo_val
        have hlo_ge28 : 28 ≤ leaf_off.val := by rw [hlo_val]; split <;> omega
        have hlo_le44 : leaf_off.val + 32 ≤ 76 := by
          have := Nat.mod_lt leaf.val (by decide : 0 < 2)
          rw [hlo_val]; split <;> omega
        have hbuf4_len : buf4.length = 2092 := by
          change buf4.val.length = 2092; rw [hbuf4, Slice.set_val_eq, List.length_set]; exact hbuf3_len
        step as ⟨i19, hi19⟩
        step as ⟨s6, hs6, _⟩
        step as ⟨s7, hs7⟩
        step as ⟨s8, to_slice_mut_back1, hs8, hback_xy1⟩
        have hs8l : s8.length = 152 := by change s8.val.length = 152; rw [hs8]; simp
        apply spec_bind (sha256_to_toBytes s7 s8 leaf_off (by omega))
        intro s9 ⟨hs9, hs9l⟩
        -- Prove `s7` = `tweakInput seed (.wotsPk j g) ends.flatten`
        have hbuf3_eq : b_slh_dsa_128.toBytes buf3.val = workBuf work2 := by
          rw [workBuf, hsplit2, hs5, hi12, hi2, toBytes_array_drop]
        have hbuf4_bytes : b_slh_dsa_128.toBytes buf4.val =
            (workBuf work2).set 16 (UInt8.ofBitVec b_slh_dsa_128.hash.WOTS_PK.bv) := by
          rw [hbuf4, Slice.set_val_eq, ← hbuf3_eq]; simp [b_slh_dsa_128.toBytes, List.map_set]
        have hWP : UInt8.ofBitVec b_slh_dsa_128.hash.WOTS_PK.bv = 1 := by
          unfold b_slh_dsa_128.hash.WOTS_PK; decide
        have hbuf4_take28 : (b_slh_dsa_128.toBytes buf4.val).take 28 =
            seed ++ (Adrs.wotsPk j.val g.val).encode := by
          rw [hbuf4_bytes, List.take_set, hB2_28, hwork1B, hbuf2_take28, hWP,
            List.set_append_right _ _ (by omega), hseed, Nat.sub_self]
          simp [Adrs.encode, Adrs.fields, be]
        have hbuf4_take16 : (b_slh_dsa_128.toBytes buf4.val).take 16 = seed := by
          have := congrArg (List.take 16) hbuf4_take28
          rw [List.take_take, Nat.min_eq_left (by omega), List.take_left' hseed] at this
          exact this
        have hbuf4_ends : BSlhDsa128.slice (b_slh_dsa_128.toBytes buf4.val) 28 (16 * rp.wots_chains.val) =
            (BSlhDsa128.chainEnds (toSpec rp) seed j.val g.val cs chains 0).val.flatten := by
          rw [hbuf4_bytes, BSlhDsa128.slice, List.drop_set_of_lt (by omega), ← BSlhDsa128.slice, hB2_ends]
        have hs7_flat : b_slh_dsa_128.toBytes (s7.val.flatMap Slice.val) =
            tweakInput seed (.wotsPk j.val g.val) (BSlhDsa128.chainEnds (toSpec rp) seed j.val g.val cs chains 0).val.flatten := by
          rw [hs7]
          have hmk : (Array.make 1#usize [s6]).to_slice.val = [s6] := by simp
          have hs6' : b_slh_dsa_128.toBytes s6.val = (b_slh_dsa_128.toBytes buf4.val).take (28 + 16 * rp.wots_chains.val) := by
            rw [hs6, list_slice_eq, hi19, hi5, hi18, hl_v, toBytes_slice]; simp [BSlhDsa128.slice]
          rw [hmk, flatMap_slice1, hs6', BSlhDsa128.Loop.take_add_slice, hbuf4_take28, hbuf4_ends, tweakInput]
        -- Compute `xy2` bytes and `pre23` for `treeAdrs j (g / 2 ^ hj)`
        set pre23 := seed ++ be 2 1 ++ be j.val 1 ++ be (g.val / 2 ^ hj) 5 with hpre23_def
        have hadrs : adrsPre (treeAdrs j.val (g.val / 2 ^ hj)) seed pre23 := adrsPre_tree seed j.val (g.val / 2 ^ hj)
        have hTR : b_slh_dsa_128.hash.TREE.val = 2 := by unfold b_slh_dsa_128.hash.TREE; rfl
        have hxy_val : xy.val = xy_s.val := by rw [hxy_raw]; simp
        have hxyX16 : (halfX xy).take 16 = seed := by
          rw [halfX, hxy_val, hsplit1, hs5, hi12, hi2, toBytes_array_take, toBytes_array_take,
            List.take_take, Nat.min_eq_left (by omega), List.take_take, Nat.min_eq_left (by omega)]
          simpa [workX, List.take_take] using hX2
        have hxyY16 : (halfY xy).take 16 = seed := by
          rw [halfY, hxy_val, hsplit1, hs5, hi12, hi2, toBytes_array_drop, toBytes_array_take]
          have : ((b_slh_dsa_128.toBytes work2.val).take (2 * 76)).drop 76 = workY work2 := by
            rw [workY, BSlhDsa128.slice, List.drop_take]
          rw [this]; exact hY2
        have hxy1X_23 : (halfX xy1).take 23 = pre23 := by
          have := congrArg (List.take 23) hxy1X
          have hhaX16 : b_slh_dsa_128.toBytes (xy.val.take 16) = (halfX xy).take 16 := by
            rw [halfX, toBytes_array_take, toBytes_array_take, List.take_take, Nat.min_eq_left (by omega)]
          have h23 : pre23.length = 23 := by simp [hpre23_def, hseed, be_length]
          rw [show b_slh_dsa_128.toBytes (xy1.val.take 76) = halfX xy1 from rfl, hhaX16, hxyX16,
            hTR, hi14_val, hi15_val] at this
          rw [this, show seed ++ (be 2 1 ++ be j.val 1 ++ be (g.val / 2 ^ hj) 5 ++ be 0 1 ++ be 0 4) ++
              b_slh_dsa_128.toBytes ((xy.val.take 76).drop 28) =
            pre23 ++ (be 0 1 ++ be 0 4 ++ b_slh_dsa_128.toBytes ((xy.val.take 76).drop 28)) by
              simp [hpre23_def, List.append_assoc], List.take_left' h23]
        have hxy1Y_23 : (halfY xy1).take 23 = pre23 := by
          have := congrArg (List.take 23) hxy1Y
          have hhaY16 : b_slh_dsa_128.toBytes ((xy.val.drop 76).take 16) = (halfY xy).take 16 := by
            rw [halfY, toBytes_array_take]
          have h23 : pre23.length = 23 := by simp [hpre23_def, hseed, be_length]
          rw [show b_slh_dsa_128.toBytes (xy1.val.drop 76) = halfY xy1 from rfl, hhaY16, hxyY16,
            hTR, hi14_val, hi15_val] at this
          rw [this, show seed ++ (be 2 1 ++ be j.val 1 ++ be (g.val / 2 ^ hj) 5 ++ be 0 1 ++ be 0 4) ++
              b_slh_dsa_128.toBytes ((xy.val.drop 76).drop 28) =
            pre23 ++ (be 0 1 ++ be 0 4 ++ b_slh_dsa_128.toBytes ((xy.val.drop 76).drop 28)) by
              simp [hpre23_def, List.append_assoc], List.take_left' h23]
        set pk := (BSlhDsa128.th seed (.wotsPk j.val g.val) (BSlhDsa128.chainEnds (toSpec rp) seed j.val g.val cs chains 0).val.flatten).val with hpk_def
        have hpk16 : pk.length = 16 := th_length ..
        set xy2 := to_slice_mut_back1 s9
        have hxy2_bytes : b_slh_dsa_128.toBytes xy2.val =
            BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes xy1.val) leaf_off.val
              (HashModel.sha256 (tweakInput seed (.wotsPk j.val g.val)
                (BSlhDsa128.chainEnds (toSpec rp) seed j.val g.val cs chains 0).val.flatten)).toList := by
          dsimp only [xy2]
          rw [hback_xy1, from_slice_val _ _ (by rw [hs9l, hs8l]; rfl), hs9, hs8, hs7_flat]
        have hxy2X_23 : (halfX xy2).take 23 = pre23 := by
          rw [halfX, toBytes_array_take, hxy2_bytes, List.take_take, Nat.min_eq_left (by omega),
            BSlhDsa128.Loop.take_writeAt _ _ _ _ (by omega) (by simp; omega)]
          rw [show (23 : Nat) = min 23 76 from rfl, ← List.take_take, ← toBytes_array_take]
          exact hxy1X_23
        have hxy2Y_23 : (halfY xy2).take 23 = pre23 := by
          rw [halfY, toBytes_array_drop, hxy2_bytes,
            BSlhDsa128.Loop.drop_writeAt_after _ _ _ _ (by simp; omega) (by simp; omega),
            ← toBytes_array_drop, ← halfY, hxy1Y_23]
        have hxy2_leaf : BSlhDsa128.slice (halfX xy2) (if q.val = 0 ∧ 0 < n.val then 28 + 16 * (leaf.val % 2) else 28) 16 = pk := by
          rw [halfX, toBytes_array_take, hxy2_bytes, ← hlo_val, BSlhDsa128.slice, List.drop_take,
            List.take_take, Nat.min_eq_left (by omega), ← BSlhDsa128.slice,
            BSlhDsa128.Loop.slice_writeAt _ _ _ _ (by simp) (by simp; omega), hpk_def]
          rfl
        have hso_val : so.val = o.val + 4 + 16 * rp.wots_chains.val := by rw [hso, hi9, hi18, hl_v]
        -- Helper to reconstruct `work3` from `(xy3, buf_final)`
        have hrepack : ∀ (xy3 : Array U8 152#usize) (bf : Slice U8), bf.length = 2092 →
            b_slh_dsa_128.toBytes (to_slice_mut_back (split_at_mut_back (try_from_back (unwrap_back xy3), bf))).val =
              b_slh_dsa_128.toBytes xy3.val ++ b_slh_dsa_128.toBytes bf.val := by
          intro xy3 bf hbf_len
          have htry_val : (try_from_back (unwrap_back xy3)).val = xy3.val := by rw [hback_u, hback_r]
          have htry_len : (try_from_back (unwrap_back xy3)).length = i12.val := by
            change (try_from_back (unwrap_back xy3)).val.length = i12.val; rw [htry_val, hi12, hi2]; simp
          have hs5l : s5.length = 2244 := by change s5.val.length = 2244; rw [hs5]; simp
          have hbf_len' : bf.length = s5.length - i12.val := by rw [hbf_len, hs5l, hi12, hi2]
          obtain ⟨hsp, hlen⟩ := hsplit3 (try_from_back (unwrap_back xy3)) bf htry_len hbf_len'
          rw [htry_val] at hsp
          rw [hback_w2, from_slice_val _ _ (by rw [hlen, hs5l]; rfl), hsp, toBytes_append]
        step as ⟨i20, hi20⟩
        have hi20_val : i20.val = rp.layers.val := by
          rw [hi20, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
        split
        · rename_i hlt_d
          have hlt_d' : j.val + 1 < rp.layers.val := by scalar_tac
          have hn_eq : n.val = hj - qj - 1 := by simpa [hlt_d'] using hn_val
          have hhq : 2 * qj + 1 ≤ hj := by simpa [hlt_d'] using hq_ok
          step as ⟨i21, hi21⟩
          step as ⟨i22, hi22, _⟩
          step as ⟨i23, hi23⟩
          step as ⟨top, htop⟩
          have htop_val : top.val = leaf.val / 2 ^ (hj - 1) % 2 := by
            have hi22_v : i22.val = leaf.val / 2 ^ (hj - 1) := by rw [hi22, hi21, hh_v, Nat.shiftRight_eq_div_pow]
            have hi23_v : i23.val = leaf.val / 2 ^ (hj - 1) % 2 := by rw [hi23, hi22_v]
            rw [htop, UScalar.cast_val_eq, hi23_v]
            exact Nat.mod_eq_of_lt (by have := Nat.mod_lt (leaf.val / 2 ^ (hj - 1)) (by decide : 0 < 2); scalar_tac)
          have htop_cases : top.val = 0 ∨ top.val = 1 := by omega
          step as ⟨i24, hi24⟩
          step as ⟨i25, hi25⟩
          apply spec_bind (climb_spec seed pre23 (treeAdrs j.val (g.val / 2 ^ hj)) hadrs pk hpk16
            xy2 sig so leaf q n buf4 i25 hqn (by omega) hleaf_lt (by omega) (by omega)
            hxy2X_23 hxy2Y_23 hxy2_leaf)
          rintro ⟨xy3, buf5⟩ ⟨hx3, hy3, hbl5, w, hw16, hw32, hw_climb, hbuf5⟩
          step as ⟨i26, hi26⟩
          step as ⟨i27, hi27⟩
          step as ⟨i28, hi28⟩
          step as ⟨i29, hi29⟩
          step as ⟨i30, hi30⟩
          step as ⟨i31, hi31⟩
          step as ⟨i32, hi32⟩
          apply spec_bind (put_toBytes buf5 i28 sig i32 (by omega) (by omega))
          intro buf6 ⟨hbuf6, hbl6⟩
          change ok (true, to_slice_mut_back (split_at_mut_back (try_from_back (unwrap_back xy3), buf6))) ⦃ _ => _ ⦄
          rw [spec_ok]
          have hwork3 := hrepack xy3 buf6 (by rw [hbl6, hbl5, hbuf4_len])
          have hxy3l : (b_slh_dsa_128.toBytes xy3.val).length = 152 := by simp
          have hX3 : workX (to_slice_mut_back (split_at_mut_back (try_from_back (unwrap_back xy3), buf6))) = halfX xy3 := by
            rw [workX, halfX, hwork3, List.take_append_of_le_length (by omega), toBytes_array_take]
          have hY3 : workY (to_slice_mut_back (split_at_mut_back (try_from_back (unwrap_back xy3), buf6))) = halfY xy3 := by
            rw [workY, halfY, hwork3, BSlhDsa128.slice, List.drop_append_of_le_length (by omega),
              List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), toBytes_array_drop]
          have hB3 : workBuf (to_slice_mut_back (split_at_mut_back (try_from_back (unwrap_back xy3), buf6))) =
              b_slh_dsa_128.toBytes buf6.val := by
            rw [workBuf, hwork3, List.drop_left' hxy3l]
          have htopSib_len : (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) i32.val 16).length = 16 :=
            slice_toBytes_len sig i32.val 16 (by omega)
          have hcombine := write_node_then_sib_top (b_slh_dsa_128.toBytes buf4.val) w
            (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) i32.val 16) 28 top.val htop_cases
            (by rw [b_slh_dsa_128.toBytes_length]; change 28 + 48 ≤ buf4.length; omega) hw16 hw32 htopSib_len
          dsimp only at hcombine
          have hbuf6_eq : b_slh_dsa_128.toBytes buf6.val =
              BSlhDsa128.Loop.writeAt (BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes buf4.val) (28 + 16 * top.val) w)
                (28 + 16 * (1 - top.val)) (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) i32.val 16) := by
            rw [hbuf6, BSlhDsa128.Loop.put, hbuf5, hi25, hi24, hi28, hi27, hi26, hi5]
          refine ⟨rfl, ?_⟩
          simp only [hlt_d', ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_⟩
          · have := congrArg (List.take 16) hx3
            rw [List.take_take, Nat.min_eq_left (by omega), hpre23_def, List.append_assoc,
              List.append_assoc, List.take_left' hseed] at this
            rw [hX3]; exact this
          · have := congrArg (List.take 16) hy3
            rw [List.take_take, Nat.min_eq_left (by omega), hpre23_def, List.append_assoc,
              List.append_assoc, List.take_left' hseed] at this
            rw [hY3]; exact this
          · have := congrArg (List.take 16) hcombine.1
            rw [List.take_take, List.take_take, Nat.min_eq_left (by omega), hbuf4_take16] at this
            rw [hB3, hbuf6_eq]; exact this
          · rw [hB3, hbuf6_eq, hcombine.2, hw_climb]
            have hnq_sum : n.val + q.val = hj - 1 := by omega
            have hpl : pathLen (BSlhDsa128.sched (hj - 1) qj) = 16 * (n.val + 2 * q.val) := by
              rw [pathLen_sched _ _ (by omega)]; omega
            have hpath_take : BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) so.val (16 * (n.val + 2 * q.val)) =
                path.take (pathLen (BSlhDsa128.sched (hj - 1) qj)) := by
              rw [hpl, hpath_def, hso_val, BSlhDsa128.slice, BSlhDsa128.slice, List.take_take, Nat.min_eq_left (by omega)]
            have htopSib_eq : BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) i32.val 16 =
                BSlhDsa128.slice path (pathLen (BSlhDsa128.sched (hj - 1) qj)) 16 := by
              rw [hpl, hpath_def, BSlhDsa128.slice, BSlhDsa128.slice, BSlhDsa128.slice, List.drop_take, List.take_take,
                List.drop_drop, Nat.min_eq_left (by omega), hi32, hi31, hi30, hi29, hh_v, hq_v, hso_val]
              congr 2; omega
            rw [hq_v] at hpl hpath_take
            have hcc := climb_path_congr seed (treeAdrs j.val (g.val / 2 ^ hj)) (BSlhDsa128.sched (hj - 1) qj)
              0 leaf.val pk (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) so.val (16 * (n.val + 2 * qj))) path
              (by rw [hpath_take, List.take_take, Nat.min_eq_left (Nat.le_refl _)])
            rw [hnq_sum, hq_v, hcc, htopSib_eq, htop_val, hleaf_val]
            simp only [BSlhDsa128.climbTop, Traced.val_bind, Traced.val_pure, sched_sum (hj - 1) qj (by omega)]
            rfl
        · rename_i hge_d
          have hge_d' : ¬ j.val + 1 < rp.layers.val := by scalar_tac
          have hn_eq : n.val = hj - qj := by simpa [hge_d'] using hn_val
          have hhq : 2 * qj ≤ hj := by simpa [hge_d'] using hq_ok
          apply spec_bind (climb_spec seed pre23 (treeAdrs j.val (g.val / 2 ^ hj)) hadrs pk hpk16
            xy2 sig so leaf q n buf4 0#usize hqn (by omega) hleaf_lt (by omega) (by simp [hbuf4_len])
            hxy2X_23 hxy2Y_23 hxy2_leaf)
          rintro ⟨xy3, buf5⟩ ⟨hx3, hy3, hbl5, w, hw16, hw32, hw_climb, hbuf5⟩
          change ok (true, to_slice_mut_back (split_at_mut_back (try_from_back (unwrap_back xy3), buf5))) ⦃ _ => _ ⦄
          rw [spec_ok]
          have hwork3 := hrepack xy3 buf5 (by rw [hbl5, hbuf4_len])
          have hxy3l : (b_slh_dsa_128.toBytes xy3.val).length = 152 := by simp
          have hB3 : workBuf (to_slice_mut_back (split_at_mut_back (try_from_back (unwrap_back xy3), buf5))) =
              b_slh_dsa_128.toBytes buf5.val := by
            rw [workBuf, hwork3, List.drop_left' hxy3l]
          refine ⟨rfl, ?_⟩
          simp only [hge_d', ↓reduceIte]
          rw [hB3, hbuf5, show (0#usize).val = 0 from rfl, BSlhDsa128.Loop.writeAt, List.take_zero, List.nil_append,
            List.take_append_of_le_length hw16, hw_climb, hso_val, hleaf_val, hq_v,
            show n.val + qj = hj by omega, show n.val + 2 * qj = hj + qj by omega]

end BSlhDsa128.Refine
