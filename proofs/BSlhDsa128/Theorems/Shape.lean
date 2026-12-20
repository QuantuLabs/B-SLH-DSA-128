import BSlhDsa128.Theorems.Basic

/-! # Tree shape

The arity schedule `sched H Q` of a tree of height `H` with `Q` quaternary levels (SPEC "Tree shape"):
`H − Q` levels, sum `H`, an authentication path of `16·(H + Q)` bytes; its prefix sums are `s(t)`, so the
ancestor at level `t` of leaf `p` is node `p >> s(t)`, below `2^(H − s(t))`; below a binary top level it
is the schedule of height `H − 1`. -/

namespace BSlhDsa128

theorem sched_length (H Q : Nat) (h : 2 * Q ≤ H) : (sched H Q).length = H - Q := by
  simp only [sched, List.length_append, List.length_replicate]
  omega

theorem sched_sum (H Q : Nat) (h : 2 * Q ≤ H) : (sched H Q).sum = H := by
  simp only [sched, List.sum_append, List.sum_replicate_nat]
  omega

theorem pathLen_append (xs ys : List Nat) : pathLen (xs ++ ys) = pathLen xs + pathLen ys := by
  simp [pathLen, List.map_append, List.sum_append]

theorem pathLen_replicate (n b : Nat) : pathLen (List.replicate n b) = n * (16 * (2 ^ b - 1)) := by
  simp [pathLen, List.map_replicate, List.sum_replicate_nat]

/-- The authentication path of a tree of height `H` with `Q` quaternary levels has `16·(H + Q)` bytes:
three siblings per quaternary level, one per binary level. -/
theorem pathLen_sched (H Q : Nat) (h : 2 * Q ≤ H) : pathLen (sched H Q) = 16 * (H + Q) := by
  simp only [sched, pathLen_append, pathLen_replicate]
  have : (2 : Nat) ^ 2 - 1 = 3 := by decide
  rw [this]
  simp only [Nat.pow_one, Nat.add_one_sub_one]
  omega

/-- Below a binary top level (`2·Q < H`), a tree is the tree of height `H − 1`. -/
theorem sched_top (H Q : Nat) (h : 2 * Q + 1 ≤ H) : sched H Q = sched (H - 1) Q ++ [1] := by
  simp only [sched, List.append_assoc, ← List.replicate_succ']
  congr 2
  omega

/-- The prefix sums of the schedule are `s(t)` of SPEC "Tree shape". -/
theorem sched_take_sum (H Q t : Nat) (h : 2 * Q ≤ H) : ((sched H Q).take t).sum = shift Q (min t (H - Q)) := by
  simp only [sched, List.take_append, List.take_replicate, List.length_replicate, List.sum_append,
    List.sum_replicate_nat, shift]
  split <;> omega

/-- `s(t) ≤ H` on the levels `0 … H − Q`. -/
theorem shift_le (H Q t : Nat) (h : 2 * Q ≤ H) (ht : t ≤ H - Q) : shift Q t ≤ H := by
  unfold shift
  split <;> omega

/-- The ancestor at level `t` of a leaf of the tree is a node of that level. -/
theorem ancestor_lt (H Q t pos : Nat) (h : 2 * Q ≤ H) (ht : t ≤ H - Q) (hpos : pos < 2 ^ H) :
    pos / 2 ^ shift Q t < 2 ^ (H - shift Q t) := by
  have hs := shift_le H Q t h ht
  apply Nat.div_lt_of_lt_mul
  rw [← Nat.pow_add, Nat.add_sub_of_le hs]
  exact hpos

/-- Leaf `x` of FORS tree `i` (of `k`) has, at level `t`, an ancestor below `k·2^(a − s(t))`. -/
theorem fors_ancestor_lt (a Q t k i x : Nat) (h : 2 * Q ≤ a) (ht : t ≤ a - Q) (hi : i < k) (hx : x < 2 ^ a) :
    (i * 2 ^ a + x) / 2 ^ shift Q t < k * 2 ^ (a - shift Q t) := by
  have hs := shift_le a Q t h ht
  apply Nat.div_lt_of_lt_mul
  rw [Nat.mul_left_comm, ← Nat.pow_add, Nat.add_sub_of_le hs]
  have : (i + 1) * 2 ^ a ≤ k * 2 ^ a := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

end BSlhDsa128
