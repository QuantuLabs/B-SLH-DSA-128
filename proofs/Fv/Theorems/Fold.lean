import Fv.Theorems.Merkle
import Fv.Theorems.Shape

/-! # Folded tree tops and the node addresses of a climb (theorem groups a, b, d)

The climb through a schedule hashes level `t` at node `pos >> (b_1 + … + b_t)`, which for the schedule of
SPEC "Tree shape" is `pos >> s(t)`. A folded top (`climbTop`) returns the two children of the top node:
completeness (the signer's path gives the signer's children, left then right) and binding (two different
(node, path) pairs that give the same children contain a collision, as for a hashed root). -/

namespace Fv

variable [HashModel]

/-! ## Addresses -/

/-- Step `i` of a climb from level `t0` hashes, at level `t0 + i + 1`, the node `pos >> (b_0 + … + b_i)`. -/
theorem climb_log_getElem? (seed : Bytes) (adrs : Nat → Nat → Adrs) :
    ∀ (bs : List Nat) (t0 pos : Nat) (node path : Bytes) (i : Nat), i < bs.length →
      ∃ payload, (climb seed adrs bs t0 pos node path).log[i]? =
        some (tweakInput seed (adrs (t0 + i + 1) (pos / 2 ^ (bs.take (i + 1)).sum)) payload)
  | [], _, _, _, _, _, h => absurd h (by simp)
  | b :: bs, t0, pos, node, path, 0, _ =>
    ⟨withNode (path.take (16 * (2 ^ b - 1))) node (pos % 2 ^ b), by simp [climb]⟩
  | b :: bs, t0, pos, node, path, i + 1, h => by
    obtain ⟨payload, hp⟩ := climb_log_getElem? seed adrs bs (t0 + 1) (pos / 2 ^ b)
      (th seed (adrs (t0 + 1) (pos / 2 ^ b)) (withNode (path.take (16 * (2 ^ b - 1))) node (pos % 2 ^ b))).val
      (path.drop (16 * (2 ^ b - 1))) i (Nat.lt_of_succ_lt_succ h)
    refine ⟨payload, ?_⟩
    rw [climb, Traced.log_bind, th_log, List.cons_append, List.nil_append, List.getElem?_cons_succ, hp,
      List.take_succ_cons, List.sum_cons, Nat.pow_add, Nat.div_div_eq_div_mul,
      show t0 + 1 + i + 1 = t0 + (i + 1) + 1 by omega]

/-- In a tree of height `H` with `Q` quaternary levels, the climb from leaf `pos` hashes level `t`
(`1 ≤ t ≤ H − Q`) at node `pos >> s(t)`: the node index of SPEC "Hashing" types 2 and 3. -/
theorem climb_sched_adrs (seed : Bytes) (adrs : Nat → Nat → Adrs) {H Q : Nat} (h : 2 * Q ≤ H) (pos : Nat)
    (node path : Bytes) {t : Nat} (ht1 : 1 ≤ t) (ht : t ≤ H - Q) :
    ∃ payload, (climb seed adrs (sched H Q) 0 pos node path).log[t - 1]? =
      some (tweakInput seed (adrs t (pos / 2 ^ shift Q t)) payload) := by
  obtain ⟨payload, hp⟩ := climb_log_getElem? seed adrs (sched H Q) 0 pos node path (t - 1)
    (by rw [sched_length H Q h]; omega)
  refine ⟨payload, ?_⟩
  rw [hp, sched_take_sum H Q _ h, Nat.zero_add, show t - 1 + 1 = t by omega, Nat.min_eq_left ht]

/-! ## Climbs read their path only -/

/-- A climb reads the first `pathLen bs` bytes of its path only. -/
theorem climb_append_path (seed : Bytes) (adrs : Nat → Nat → Adrs) :
    ∀ (bs : List Nat) (t pos : Nat) (node path extra : Bytes), pathLen bs ≤ path.length →
      climb seed adrs bs t pos node (path ++ extra) = climb seed adrs bs t pos node path
  | [], _, _, _, _, _, _ => rfl
  | b :: bs, t, pos, node, path, extra, h => by
    simp only [pathLen, List.map_cons, List.sum_cons] at h
    simp only [climb]
    rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
    have hd : pathLen bs ≤ (path.drop (16 * (2 ^ b - 1))).length := by
      simp only [List.length_drop, pathLen]; omega
    have ih : ∀ n, climb seed adrs bs (t + 1) (pos / 2 ^ b) n (path.drop (16 * (2 ^ b - 1)) ++ extra) =
        climb seed adrs bs (t + 1) (pos / 2 ^ b) n (path.drop (16 * (2 ^ b - 1))) :=
      fun n => climb_append_path seed adrs bs _ _ n _ extra hd
    simp only [ih]

theorem climb_take_path (seed : Bytes) (adrs : Nat → Nat → Adrs) (bs : List Nat) (t pos : Nat) (node path : Bytes)
    (h : pathLen bs ≤ path.length) :
    climb seed adrs bs t pos node path = climb seed adrs bs t pos node (path.take (pathLen bs)) := by
  conv => lhs; rw [← List.take_append_drop (pathLen bs) path]
  exact climb_append_path seed adrs bs t pos node _ _ (by simp only [List.length_take]; omega)

/-! ## Folded tops -/

@[simp] theorem climbTop_log (seed : Bytes) (adrs : Nat → Nat → Adrs) (bs : List Nat) (pos : Nat)
    (node path : Bytes) : (climbTop seed adrs bs pos node path).log = (climb seed adrs bs 0 pos node path).log := by
  simp [climbTop]

theorem climbTop_val_length (seed : Bytes) (adrs : Nat → Nat → Adrs) (bs : List Nat) (pos : Nat)
    (node path : Bytes) (hn : node.length = 16) (hp : path.length = pathLen bs + 16) :
    (climbTop seed adrs bs pos node path).val.length = 32 := by
  simp only [climbTop, Traced.val_bind, Traced.val_pure, withNode, List.length_append, slice, List.length_take,
    List.length_drop, climb_val_length seed adrs bs 0 pos node path hn]
  have := Nat.mod_lt (pos / 2 ^ bs.sum) (by decide : 2 > 0)
  omega

/-- The signer's authentication path through `bs ++ [b]`: its path through `bs`, then the siblings of the
top level. -/
theorem authPath_append (seed : Bytes) (adrs : Nat → Nat → Adrs) (leaf : Nat → Traced Bytes) :
    ∀ (bs : List Nat) (b : Nat) (pre : List Nat) (pos : Nat),
      authPath seed adrs leaf (bs ++ [b]) pre pos =
        authPath seed adrs leaf bs pre pos ++
          siblings seed adrs leaf (pre ++ bs).reverse b (pos / 2 ^ (pre ++ bs).sum / 2 ^ b)
            (pos / 2 ^ (pre ++ bs).sum % 2 ^ b)
  | [], b, pre, pos => by simp [authPath]
  | c :: bs, b, pre, pos => by
    simp only [List.cons_append, authPath, List.append_assoc]
    rw [authPath_append seed adrs leaf bs b (pre ++ [c]) pos]
    simp [List.append_assoc]

/-- Completeness of a folded top: from leaf `pos`, the signer's authentication path through `bs` and a
binary top level gives the two children of the top node, left then right. -/
theorem climbTop_authPath (seed : Bytes) (adrs : Nat → Nat → Adrs) {leaf : Nat → Traced Bytes}
    (hleaf : ∀ m, (leaf m).val.length = 16) (bs : List Nat) (pos : Nat) :
    (climbTop seed adrs bs pos (leaf pos).val (authPath seed adrs leaf (bs ++ [1]) [] pos)).val =
      (treeNode seed adrs leaf bs.reverse (2 * (pos / 2 ^ bs.sum / 2))).val ++
        (treeNode seed adrs leaf bs.reverse (2 * (pos / 2 ^ bs.sum / 2) + 1)).val := by
  have hA := authPath_length seed adrs hleaf bs [] pos
  rw [authPath_append, List.nil_append] at *
  have hs := siblings_length seed adrs hleaf bs.reverse 1 (pos / 2 ^ bs.sum / 2 ^ 1) (pos / 2 ^ bs.sum % 2 ^ 1)
    (Nat.mod_lt _ (Nat.two_pow_pos 1))
  simp only [climbTop, Traced.val_bind, Traced.val_pure]
  rw [climb_append_path seed adrs bs 0 pos _ _ _ (by rw [hA]; exact Nat.le_refl _),
    climb_authPath seed adrs hleaf bs pos]
  have hsl : slice (authPath seed adrs leaf bs [] pos ++
      siblings seed adrs leaf bs.reverse 1 (pos / 2 ^ bs.sum / 2 ^ 1) (pos / 2 ^ bs.sum % 2 ^ 1)) (pathLen bs) 16 =
      siblings seed adrs leaf bs.reverse 1 (pos / 2 ^ bs.sum / 2 ^ 1) (pos / 2 ^ bs.sum % 2 ^ 1) := by
    rw [slice, List.drop_left' hA, List.take_of_length_le (by rw [hs]; decide)]
  rw [hsl]
  generalize hq : pos / 2 ^ bs.sum = q
  have hnode : (treeNode seed adrs leaf bs.reverse q).val =
      (treeNode seed adrs leaf bs.reverse (q / 2 ^ 1 * 2 ^ 1 + q % 2 ^ 1)).val := by
    rw [Nat.div_add_mod']
  rw [show q % 2 = q % 2 ^ 1 by rfl, hnode, siblings,
    withNode_flatten (f := fun c => (treeNode seed adrs leaf bs.reverse (q / 2 ^ 1 * 2 ^ 1 + c)).val)
      (fun c => treeNode_length seed adrs hleaf _ _) (Nat.mod_lt _ (Nat.two_pow_pos 1))]
  rw [show List.range (2 ^ 1) = [0, 1] from rfl]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, Nat.pow_one,
    Nat.add_zero, Nat.mul_comm (q / 2) 2]

/-- Binding of a folded top: two different (node, path) pairs, with paths as long as the verifier reads,
that give the same two children contain two distinct inputs with the same truncated hash at the same
step of the two transcripts. The pair is bound whole: the node, every sibling of the levels hashed, and
the sibling of the top level. -/
theorem climbTop_binding_pair (seed : Bytes) (adrs : Nat → Nat → Adrs) (bs : List Nat) (pos : Nat)
    (n1 n2 path1 path2 : Bytes) (l1 : n1.length = 16) (l2 : n2.length = 16)
    (p1 : path1.length = pathLen bs + 16) (p2 : path2.length = pathLen bs + 16) (hne : (n1, path1) ≠ (n2, path2))
    (h : (climbTop seed adrs bs pos n1 path1).val = (climbTop seed adrs bs pos n2 path2).val) :
    CollidesIn (climbTop seed adrs bs pos n1 path1).log (climbTop seed adrs bs pos n2 path2).log := by
  simp only [climbTop_log]
  simp only [climbTop, Traced.val_bind, Traced.val_pure] at h
  have q1 : (slice path1 (pathLen bs) 16).length = 16 := by simp only [slice, List.length_take, List.length_drop]; omega
  have q2 : (slice path2 (pathLen bs) 16).length = 16 := by simp only [slice, List.length_take, List.length_drop]; omega
  have hslot : 16 * (pos / 2 ^ bs.sum % 2) ≤ 16 := by have := Nat.mod_lt (pos / 2 ^ bs.sum) (by decide : 2 > 0); omega
  obtain ⟨hsib, hclimb⟩ := withNode_inj' (q1.trans q2.symm) (by rw [q1]; exact hslot)
    (by rw [climb_val_length _ _ _ _ _ _ _ l1, climb_val_length _ _ _ _ _ _ _ l2]) h
  rw [climb_take_path seed adrs bs 0 pos n1 path1 (by omega),
    climb_take_path seed adrs bs 0 pos n2 path2 (by omega)] at hclimb ⊢
  refine climb_binding_pair seed adrs bs 0 pos _ _ _ _ l1 l2 (by simp only [List.length_take]; omega)
    (by simp only [List.length_take]; omega) (fun e => hne ?_) hclimb
  obtain ⟨rfl, ht⟩ := Prod.mk.inj e
  have hd : path1.drop (pathLen bs) = path2.drop (pathLen bs) := by
    have e1 : path1.drop (pathLen bs) = slice path1 (pathLen bs) 16 := by
      rw [slice, List.take_of_length_le (by simp only [List.length_drop]; omega)]
    have e2 : path2.drop (pathLen bs) = slice path2 (pathLen bs) 16 := by
      rw [slice, List.take_of_length_le (by simp only [List.length_drop]; omega)]
    rw [e1, e2, hsib]
  rw [← List.take_append_drop (pathLen bs) path1, ← List.take_append_drop (pathLen bs) path2, ht, hd]

/-- Binding of `P_{j+1}` below the top layer (`P_1` when `d = 2`): two different (WOTS public key, path)
pairs at leaf `pos` of tree `tr` of layer `j`, with paths as long as the verifier reads, that give the same
children of the root contain a collision. -/
theorem layerTop_binding (seed : Bytes) (j tr hj qj pos : Nat) (hq : 2 * qj + 1 ≤ hj) (n1 n2 path1 path2 : Bytes)
    (l1 : n1.length = 16) (l2 : n2.length = 16) (p1 : path1.length = pathLen (sched hj qj))
    (p2 : path2.length = pathLen (sched hj qj)) (hne : (n1, path1) ≠ (n2, path2))
    (h : (climbTop seed (treeAdrs j tr) (sched (hj - 1) qj) pos n1 path1).val =
      (climbTop seed (treeAdrs j tr) (sched (hj - 1) qj) pos n2 path2).val) :
    CollidesIn (climbTop seed (treeAdrs j tr) (sched (hj - 1) qj) pos n1 path1).log
      (climbTop seed (treeAdrs j tr) (sched (hj - 1) qj) pos n2 path2).log := by
  have e : pathLen (sched hj qj) = pathLen (sched (hj - 1) qj) + 16 := by
    rw [pathLen_sched _ _ (by omega), pathLen_sched _ _ (by omega)]
    omega
  exact climbTop_binding_pair seed (treeAdrs j tr) _ pos n1 n2 path1 path2 l1 l2 (p1.trans e) (p2.trans e) hne h

end Fv
