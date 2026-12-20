import BSlhDsa128.Theorems.Basic

/-! # Merkle trees

For any arity schedule. Completeness: from a leaf, the signer's authentication path climbs to the node
above that leaf at the top of the tree. Binding: two different nodes that climb from the same position
to the same node give, at the same step of the two transcripts, two distinct inputs with the same
truncated hash. -/

namespace BSlhDsa128

namespace Traced

theorem forList_val {α β} (f : α → Traced β) (xs : List α) :
    (forList f xs).val = xs.map fun x => (f x).val := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [forList, ih]

theorem forList_log {α β} (f : α → Traced β) (xs : List α) :
    (forList f xs).log = (xs.map fun x => (f x).log).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [forList, ih]

end Traced

theorem length_flatten_map {α} (f : α → Bytes) (n : Nat) :
    ∀ xs : List α, (∀ x ∈ xs, (f x).length = n) → ((xs.map f).flatten).length = n * xs.length
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      h x (List.mem_cons_self ..), length_flatten_map f n xs (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      Nat.mul_succ]
    omega

theorem range_split {slot A : Nat} (h : slot < A) :
    List.range A = List.range slot ++ slot :: List.range' (slot + 1) (A - slot - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, A = slot + (n + 1) := ⟨A - slot - 1, by omega⟩
  have hn : slot + (n + 1) - slot - 1 = n := by omega
  simp only [hn, List.range_eq_range']
  rw [← List.range'_append_1, List.range'_succ]
  simp

theorem filter_range_ne {slot A : Nat} (h : slot < A) :
    (List.range A).filter (· ≠ slot) = List.range slot ++ List.range' (slot + 1) (A - slot - 1) := by
  rw [range_split h, List.filter_append, List.filter_cons]
  simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
  congr 1
  · rw [List.filter_eq_self]
    intro c hc
    simp only [List.mem_range] at hc
    simp only [decide_eq_true_eq]
    omega
  · rw [List.filter_eq_self]
    intro c hc
    simp only [List.mem_range'_1] at hc
    simp only [decide_eq_true_eq]
    omega

/-- Placing the node at its slot among its siblings gives all the children in order. -/
theorem withNode_flatten {f : Nat → Bytes} (hf : ∀ c, (f c).length = 16) {slot A : Nat} (h : slot < A) :
    withNode ((((List.range A).filter (· ≠ slot)).map f).flatten) (f slot) slot =
      ((List.range A).map f).flatten := by
  rw [filter_range_ne h, range_split h]
  simp only [List.map_append, List.flatten_append, List.map_cons, List.flatten_cons, withNode]
  have hl : ((List.range slot).map f).flatten.length = 16 * slot := by
    rw [length_flatten_map f 16 _ (fun c _ => hf c), List.length_range]
  rw [List.take_left' hl, List.drop_left' hl, List.append_assoc]

/-- A node is determined by its children: equal `withNode` inputs with aligned siblings put the same node
at the slot. -/
theorem withNode_inj {s1 s2 n1 n2 : Bytes} {slot : Nat} (h1 : 16 * slot ≤ s1.length)
    (h2 : 16 * slot ≤ s2.length) (hn : n1.length = n2.length) (h : withNode s1 n1 slot = withNode s2 n2 slot) :
    n1 = n2 := by
  unfold withNode at h
  have l1 : (s1.take (16 * slot)).length = 16 * slot := by simp only [List.length_take]; omega
  have l2 : (s2.take (16 * slot)).length = 16 * slot := by simp only [List.length_take]; omega
  obtain ⟨h', -⟩ := List.append_inj h (by simp only [List.length_append, l1, l2, hn])
  exact (List.append_inj h' (by rw [l1, l2])).2

/-- The children of a parent determine both the node at the slot and its sibling block, when the blocks
have the same length. -/
theorem withNode_inj' {s1 s2 n1 n2 : Bytes} {slot : Nat} (hs : s1.length = s2.length)
    (h1 : 16 * slot ≤ s1.length) (hn : n1.length = n2.length) (h : withNode s1 n1 slot = withNode s2 n2 slot) :
    s1 = s2 ∧ n1 = n2 := by
  unfold withNode at h
  have l1 : (s1.take (16 * slot)).length = 16 * slot := by simp only [List.length_take]; omega
  have l2 : (s2.take (16 * slot)).length = 16 * slot := by simp only [List.length_take]; omega
  obtain ⟨h', hd⟩ := List.append_inj h (by simp only [List.length_append, l1, l2, hn])
  obtain ⟨ht, hn'⟩ := List.append_inj h' (by rw [l1, l2])
  refine ⟨?_, hn'⟩
  rw [← List.take_append_drop (16 * slot) s1, ← List.take_append_drop (16 * slot) s2, ht, hd]

theorem tweakInput_inj {seed : Bytes} {a : Adrs} {x y : Bytes} (h : tweakInput seed a x = tweakInput seed a y) :
    x = y :=
  List.append_cancel_left h

variable [HashModel]

@[simp] theorem hash_log (x : Bytes) : (hash x).log = [x] := rfl

theorem trunc_length (x : Bytes) : (trunc x).length = 16 := by
  simp [trunc]

@[simp] theorem th_val (seed : Bytes) (a : Adrs) (payload : Bytes) :
    (th seed a payload).val = trunc (tweakInput seed a payload) := rfl

@[simp] theorem th_log (seed : Bytes) (a : Adrs) (payload : Bytes) :
    (th seed a payload).log = [tweakInput seed a payload] := rfl

theorem th_length (seed : Bytes) (a : Adrs) (payload : Bytes) : (th seed a payload).val.length = 16 :=
  trunc_length _

theorem CollidesIn.head {x y : Bytes} {xs ys : List Bytes} (h : Collision x y) : CollidesIn (x :: xs) (y :: ys) :=
  ⟨x, y, by simp, h⟩

theorem CollidesIn.cons {x y : Bytes} {xs ys : List Bytes} (h : CollidesIn xs ys) : CollidesIn (x :: xs) (y :: ys) :=
  let ⟨u, v, hm, hc⟩ := h
  ⟨u, v, List.mem_cons_of_mem _ hm, hc⟩

theorem CollidesIn.append_left {xs ys us vs : List Bytes} (hl : xs.length = ys.length) (h : CollidesIn us vs) :
    CollidesIn (xs ++ us) (ys ++ vs) :=
  let ⟨u, v, hm, hc⟩ := h
  ⟨u, v, by rw [List.zip_append hl]; exact List.mem_append_right _ hm, hc⟩

theorem CollidesIn.append_right {xs ys us vs : List Bytes} (hl : xs.length = ys.length) (h : CollidesIn xs ys) :
    CollidesIn (xs ++ us) (ys ++ vs) :=
  let ⟨u, v, hm, hc⟩ := h
  ⟨u, v, by rw [List.zip_append hl]; exact List.mem_append_left _ hm, hc⟩

theorem climb_val_length (seed : Bytes) (adrs : Nat → Nat → Adrs) :
    ∀ (bs : List Nat) (t pos : Nat) (node path : Bytes), node.length = 16 →
      (climb seed adrs bs t pos node path).val.length = 16
  | [], _, _, _, _, h => h
  | b :: bs, t, pos, node, path, _ => by
    rw [climb, Traced.val_bind]
    exact climb_val_length seed adrs bs _ _ _ _ (th_length ..)

/-- A climb evaluates the hash once per level. -/
theorem climb_log_length (seed : Bytes) (adrs : Nat → Nat → Adrs) :
    ∀ (bs : List Nat) (t pos : Nat) (node path : Bytes), (climb seed adrs bs t pos node path).log.length = bs.length
  | [], _, _, _, _ => rfl
  | b :: bs, t, pos, node, path => by
    simp [climb, climb_log_length seed adrs bs]

section Signer

variable (seed : Bytes) (adrs : Nat → Nat → Adrs) {leaf : Nat → Traced Bytes}
  (hleaf : ∀ m, (leaf m).val.length = 16)
include hleaf

theorem treeNode_length : ∀ (rs : List Nat) (m : Nat), (treeNode seed adrs leaf rs m).val.length = 16
  | [], m => hleaf m
  | b :: rs, m => by rw [treeNode, Traced.val_bind]; exact th_length ..

theorem siblings_length (rs : List Nat) (b q slot : Nat) (hs : slot < 2 ^ b) :
    (siblings seed adrs leaf rs b q slot).length = 16 * (2 ^ b - 1) := by
  unfold siblings
  rw [length_flatten_map _ 16 _ (fun c _ => treeNode_length seed adrs hleaf rs _), filter_range_ne hs]
  simp only [List.length_append, List.length_range, List.length_range']
  omega

/-- The authentication path has the length the verifier reads. -/
theorem authPath_length :
    ∀ (bs pre : List Nat) (pos : Nat), (authPath seed adrs leaf bs pre pos).length = pathLen bs
  | [], _, _ => rfl
  | b :: bs, pre, pos => by
    rw [authPath, List.length_append,
      siblings_length seed adrs hleaf _ _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos b)), authPath_length bs]
    simp [pathLen]

/-- A node of the signer's tree is the tweaked hash of its siblings with the node below it at its slot. -/
theorem th_withNode_siblings (b : Nat) (rs : List Nat) (q : Nat) :
    (th seed (adrs (rs.length + 1) (q / 2 ^ b))
        (withNode (siblings seed adrs leaf rs b (q / 2 ^ b) (q % 2 ^ b)) (treeNode seed adrs leaf rs q).val
          (q % 2 ^ b))).val =
      (treeNode seed adrs leaf (b :: rs) (q / 2 ^ b)).val := by
  rw [treeNode, Traced.val_bind, Traced.forList_val]
  have hq : (treeNode seed adrs leaf rs q).val = (treeNode seed adrs leaf rs (q / 2 ^ b * 2 ^ b + q % 2 ^ b)).val := by
    rw [Nat.div_add_mod']
  rw [hq, siblings, withNode_flatten (f := fun c => (treeNode seed adrs leaf rs (q / 2 ^ b * 2 ^ b + c)).val)
    (fun c => treeNode_length seed adrs hleaf rs _) (Nat.mod_lt _ (Nat.two_pow_pos b))]

theorem climb_authPath_gen (pos : Nat) : ∀ (bs pre : List Nat),
    (climb seed adrs bs pre.length (pos / 2 ^ pre.sum) (treeNode seed adrs leaf pre.reverse (pos / 2 ^ pre.sum)).val
        (authPath seed adrs leaf bs pre pos)).val =
      (treeNode seed adrs leaf (pre ++ bs).reverse (pos / 2 ^ (pre ++ bs).sum)).val
  | [], pre => by simp [climb]
  | b :: bs, pre => by
    have ih := climb_authPath_gen pos bs (pre ++ [b])
    have hlen : (pre ++ [b]).length = pre.length + 1 := by simp
    have hsum : pos / 2 ^ (pre ++ [b]).sum = pos / 2 ^ pre.sum / 2 ^ b := by
      rw [List.sum_append, List.sum_singleton, Nat.pow_add, Nat.div_div_eq_div_mul]
    have hrev : (pre ++ [b]).reverse = b :: pre.reverse := by simp
    have happ : pre ++ [b] ++ bs = pre ++ b :: bs := by simp
    rw [hlen, hsum, hrev, happ] at ih
    rw [← ih, authPath, climb, Traced.val_bind]
    have hs := siblings_length seed adrs hleaf pre.reverse b (pos / 2 ^ pre.sum / 2 ^ b) _
      (Nat.mod_lt (pos / 2 ^ pre.sum) (Nat.two_pow_pos b))
    rw [List.take_left' hs, List.drop_left' hs]
    have key := th_withNode_siblings seed adrs hleaf b pre.reverse (pos / 2 ^ pre.sum)
    rw [List.length_reverse] at key
    rw [key]

/-- Completeness: from leaf `pos`, the signer's authentication path climbs to node `pos / 2^(Σ bs)` at
the top of the tree. -/
theorem climb_authPath (bs : List Nat) (pos : Nat) :
    (climb seed adrs bs 0 pos (leaf pos).val (authPath seed adrs leaf bs [] pos)).val =
      (treeNode seed adrs leaf bs.reverse (pos / 2 ^ bs.sum)).val := by
  simpa [treeNode] using climb_authPath_gen seed adrs hleaf pos bs []

end Signer

/-- Binding: two different 16-byte nodes that climb from the same position to the same node, with paths
of the length the verifier reads, give two distinct inputs with the same truncated hash at the same step
of the two transcripts. -/
theorem climb_binding (seed : Bytes) (adrs : Nat → Nat → Adrs) :
    ∀ (bs : List Nat) (t pos : Nat) (n1 n2 path1 path2 : Bytes),
      n1.length = 16 → n2.length = 16 → pathLen bs ≤ path1.length → pathLen bs ≤ path2.length → n1 ≠ n2 →
      (climb seed adrs bs t pos n1 path1).val = (climb seed adrs bs t pos n2 path2).val →
      CollidesIn (climb seed adrs bs t pos n1 path1).log (climb seed adrs bs t pos n2 path2).log
  | [], _, _, _, _, _, _, _, _, _, _, hne, h => absurd h (by simpa [climb] using hne)
  | b :: bs, t, pos, n1, n2, path1, path2, l1, l2, p1, p2, hne, h => by
    simp only [climb, Traced.val_bind, Traced.log_bind, th_val, th_log, List.cons_append,
      List.nil_append] at h ⊢
    simp only [pathLen, List.map_cons, List.sum_cons] at p1 p2
    have hslot : pos % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
    by_cases ht : trunc (tweakInput seed (adrs (t + 1) (pos / 2 ^ b))
        (withNode (path1.take (16 * (2 ^ b - 1))) n1 (pos % 2 ^ b))) =
        trunc (tweakInput seed (adrs (t + 1) (pos / 2 ^ b))
          (withNode (path2.take (16 * (2 ^ b - 1))) n2 (pos % 2 ^ b)))
    · refine ⟨_, _, by simp, ?_, ht⟩
      intro he
      refine hne (withNode_inj ?_ ?_ (by rw [l1, l2]) (tweakInput_inj he))
      · simp only [List.length_take]; omega
      · simp only [List.length_take]; omega
    · obtain ⟨u, v, hm, hc⟩ := climb_binding seed adrs bs (t + 1) (pos / 2 ^ b) _ _ _ _ (trunc_length _)
        (trunc_length _) (by simp only [List.length_drop, pathLen] at p1 ⊢; omega)
        (by simp only [List.length_drop, pathLen] at p2 ⊢; omega) ht h
      exact ⟨u, v, List.mem_cons_of_mem _ hm, hc⟩

/-- For one tree and arity schedule, two different (node, path) pairs of the lengths the verifier reads
that climb from the same position to the same node give two distinct inputs with the same truncated hash
at the same step of the two transcripts. -/
theorem climb_binding_pair (seed : Bytes) (adrs : Nat → Nat → Adrs) :
    ∀ (bs : List Nat) (t pos : Nat) (n1 n2 path1 path2 : Bytes),
      n1.length = 16 → n2.length = 16 → path1.length = pathLen bs → path2.length = pathLen bs →
      (n1, path1) ≠ (n2, path2) →
      (climb seed adrs bs t pos n1 path1).val = (climb seed adrs bs t pos n2 path2).val →
      CollidesIn (climb seed adrs bs t pos n1 path1).log (climb seed adrs bs t pos n2 path2).log
  | [], _, _, n1, n2, path1, path2, _, _, p1, p2, hne, h => by
    simp only [pathLen, List.map_nil, List.sum_nil, List.length_eq_zero_iff] at p1 p2
    subst p1 p2
    exact absurd (by simpa [climb] using h) (fun e => hne (by rw [e]))
  | b :: bs, t, pos, n1, n2, path1, path2, l1, l2, p1, p2, hne, h => by
    simp only [climb, Traced.val_bind, Traced.log_bind, th_val, th_log, List.cons_append,
      List.nil_append] at h ⊢
    simp only [pathLen, List.map_cons, List.sum_cons] at p1 p2
    have hslot : pos % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
    have q1 : (path1.take (16 * (2 ^ b - 1))).length = 16 * (2 ^ b - 1) := by
      simp only [List.length_take]; omega
    have q2 : (path2.take (16 * (2 ^ b - 1))).length = 16 * (2 ^ b - 1) := by
      simp only [List.length_take]; omega
    have r1 : (path1.drop (16 * (2 ^ b - 1))).length = pathLen bs := by
      simp only [List.length_drop, pathLen]; omega
    have r2 : (path2.drop (16 * (2 ^ b - 1))).length = pathLen bs := by
      simp only [List.length_drop, pathLen]; omega
    by_cases ht : trunc (tweakInput seed (adrs (t + 1) (pos / 2 ^ b))
        (withNode (path1.take (16 * (2 ^ b - 1))) n1 (pos % 2 ^ b))) =
        trunc (tweakInput seed (adrs (t + 1) (pos / 2 ^ b))
          (withNode (path2.take (16 * (2 ^ b - 1))) n2 (pos % 2 ^ b)))
    · by_cases hx : tweakInput seed (adrs (t + 1) (pos / 2 ^ b))
          (withNode (path1.take (16 * (2 ^ b - 1))) n1 (pos % 2 ^ b)) =
          tweakInput seed (adrs (t + 1) (pos / 2 ^ b))
            (withNode (path2.take (16 * (2 ^ b - 1))) n2 (pos % 2 ^ b))
      · obtain ⟨hs, hn⟩ := withNode_inj' (q1.trans q2.symm) (by rw [q1]; omega) (by rw [l1, l2])
          (tweakInput_inj hx)
        have hd : path1.drop (16 * (2 ^ b - 1)) ≠ path2.drop (16 * (2 ^ b - 1)) := by
          intro hd
          apply hne
          rw [hn, ← List.take_append_drop (16 * (2 ^ b - 1)) path1,
            ← List.take_append_drop (16 * (2 ^ b - 1)) path2, hs, hd]
        rw [ht] at h ⊢
        exact CollidesIn.cons (climb_binding_pair seed adrs bs (t + 1) (pos / 2 ^ b) _ _ _ _ (trunc_length _)
          (trunc_length _) r1 r2 (fun e => hd (Prod.mk.inj e).2) h)
      · exact CollidesIn.head ⟨hx, ht⟩
    · exact CollidesIn.cons (climb_binding_pair seed adrs bs (t + 1) (pos / 2 ^ b) _ _ _ _ (trunc_length _)
        (trunc_length _) r1 r2 (fun e => ht (Prod.mk.inj e).1) h)

/-- Binding against the signer's tree: a 16-byte node other than leaf `pos` that climbs from `pos` to the
signer's root, with a path of the length the verifier reads, collides with the signer's own climb. -/
theorem climb_binding_authPath (seed : Bytes) (adrs : Nat → Nat → Adrs) {leaf : Nat → Traced Bytes}
    (hleaf : ∀ m, (leaf m).val.length = 16) (bs : List Nat) (pos : Nat) (n path : Bytes) (hn : n.length = 16)
    (hp : pathLen bs ≤ path.length) (hne : n ≠ (leaf pos).val)
    (h : (climb seed adrs bs 0 pos n path).val = (treeNode seed adrs leaf bs.reverse (pos / 2 ^ bs.sum)).val) :
    CollidesIn (climb seed adrs bs 0 pos n path).log
      (climb seed adrs bs 0 pos (leaf pos).val (authPath seed adrs leaf bs [] pos)).log :=
  climb_binding seed adrs bs 0 pos _ _ _ _ hn (hleaf pos) hp
    (by rw [authPath_length seed adrs hleaf]; exact Nat.le_refl _) hne
    (by rw [h, climb_authPath seed adrs hleaf])

end BSlhDsa128
