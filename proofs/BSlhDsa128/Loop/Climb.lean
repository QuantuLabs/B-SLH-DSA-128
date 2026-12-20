import BSlhDsa128.Loop.Chain

/-! # Loop-shaped specification: the Merkle climb

`levelFn` and `climbLoop` model a Merkle climb over two 108-byte buffers `x`, `y`
(`28 + 5·16` bytes) with the same 23-byte prefix (`PK.seed′`, then the ADRS type, layer and index). Level `t`
hashes the children region of one buffer, bytes `28 .. 28 + 16·2^b`: the node climbed so far stays at its
slot, the siblings from the signature fill the other slots in increasing position (`fill`), ADRS byte 7
and bytes 8..12 get the level and the parent index. The digest goes to the other buffer at the parent's
slot for the next level. The next `fill` overwrites the extra 16 bytes where they overlap the children
region. The hash ignores the rest. `climbFn_eq` proves that the walk is `BSlhDsa128.climb` with the same node
and hash inputs in order. The verifier's `climb` uses one 152-byte buffer of two halves.
`BSlhDsa128.Refine.Climb` proves it against `BSlhDsa128.climb` directly, with `hold` from here. -/

namespace BSlhDsa128.Loop

/-- The siblings `sib` (16 bytes each, increasing position) written into the slots of `src` other than
`slot`; slot `c` is bytes `28 + 16·c .. 28 + 16·(c + 1)`. -/
def fill (src sib : Bytes) (slot : Nat) : Bytes :=
  writeAt (writeAt src 28 (sib.take (16 * slot))) (28 + 16 * (slot + 1)) (sib.drop (16 * slot))

/-- The buffer that holds the node of level `t − 1` when level `t` is hashed: `x` at odd levels. -/
def hold (t : Nat) (x y : Bytes) : Bytes := if t % 2 = 1 then x else y

/-- What both buffers keep through the climb: 108 bytes, and the first 23 are `pre`. -/
def Inv2 (pre x y : Bytes) : Prop := x.length = 108 ∧ y.length = 108 ∧ x.take 23 = pre ∧ y.take 23 = pre

theorem Inv2.symm {pre x y : Bytes} (h : Inv2 pre x y) : Inv2 pre y x := ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

theorem hold_odd {t : Nat} {x y : Bytes} (h : t % 2 = 1) : hold t x y = x := ite_eq_left h

theorem hold_even {t : Nat} {x y : Bytes} (h : ¬t % 2 = 1) : hold t x y = y := ite_eq_right h

theorem encode_tree (j t lv m : Nat) :
    (Adrs.tree j t lv m).encode = (be 2 1 ++ be j 1 ++ be t 5) ++ be lv 1 ++ be m 4 := rfl

theorem encode_forsTree (g lv m : Nat) :
    (Adrs.forsTree g lv m).encode = (be 3 1 ++ be 0 1 ++ be g 5) ++ be lv 1 ++ be m 4 := rfl

theorem setB78 (src : Bytes) (t m : Nat) (hs : 28 ≤ src.length) :
    (setB8 (setB7 src t) m).length = src.length ∧
    (setB8 (setB7 src t) m).take 28 = src.take 23 ++ be t 1 ++ be m 4 ∧
    (setB8 (setB7 src t) m).take 23 = src.take 23 ∧
    ∀ k n, 28 ≤ k → slice (setB8 (setB7 src t) m) k n = slice src k n := by
  have h7l : (setB7 src t).length = src.length := writeAt_length _ _ _ (by rw [be_length]; omega)
  have h24 : (setB7 src t).take 24 = src.take 23 ++ be t 1 := by
    have := take_writeAt_end src (be t 1) 23 (by omega)
    rwa [be_length] at this
  have h28 : (setB8 (setB7 src t) m).take 28 = (setB7 src t).take 24 ++ be m 4 := by
    have := take_writeAt_end (setB7 src t) (be m 4) 24 (by omega)
    rwa [be_length] at this
  refine ⟨by rw [setB8_length _ _ (by omega), h7l], by rw [h28, h24], ?_, ?_⟩
  · rw [setB8, take_writeAt _ _ _ _ (by omega) (by omega), setB7, take_writeAt _ _ _ _ (by omega) (by omega)]
  · intro k n hk
    rw [setB8, slice_writeAt_after _ _ _ _ _ (by rw [be_length]; omega) (by omega), setB7,
      slice_writeAt_after _ _ _ _ _ (by rw [be_length]; omega) (by omega)]

/-- `fill` keeps the length and the prefix, and the children region is `withNode` of the siblings and of
the node at `slot`. -/
theorem fill_spec (s1 sib : Bytes) (slot B : Nat) (hs1 : s1.length = 108) (hB : B ≤ 4) (hslot : slot < B)
    (hsib : sib.length = 16 * (B - 1)) :
    (fill s1 sib slot).length = 108 ∧ (fill s1 sib slot).take 23 = s1.take 23 ∧
    (fill s1 sib slot).take (28 + 16 * B) = s1.take 28 ++ withNode sib (slice s1 (28 + 16 * slot) 16) slot := by
  have hA : (sib.take (16 * slot)).length = 16 * slot := by simp; omega
  have hC : (sib.drop (16 * slot)).length = 16 * (B - 1 - slot) := by simp; omega
  have hs2 : (writeAt s1 28 (sib.take (16 * slot))).length = 108 := by rw [writeAt_length _ _ _ (by omega), hs1]
  have p1 : (fill s1 sib slot).take 28 = s1.take 28 := by
    rw [fill, take_writeAt _ _ _ _ (by omega) (by omega), take_writeAt _ _ _ _ (by omega) (by omega)]
  have p2 : slice (fill s1 sib slot) 28 (16 * slot) = sib.take (16 * slot) := by
    rw [fill, slice_writeAt_before _ _ _ _ _ (by omega) (by omega), slice_writeAt _ _ _ _ (by omega) (by omega),
      List.take_of_length_le (by omega)]
  have p3 : slice (fill s1 sib slot) (28 + 16 * slot) 16 = slice s1 (28 + 16 * slot) 16 := by
    rw [fill, slice_writeAt_before _ _ _ _ _ (by omega) (by omega),
      slice_writeAt_after _ _ _ _ _ (by omega) (by omega)]
  have p4 : slice (fill s1 sib slot) (28 + 16 * slot + 16) (16 * (B - 1 - slot)) = sib.drop (16 * slot) := by
    rw [fill, show 28 + 16 * slot + 16 = 28 + 16 * (slot + 1) by omega,
      slice_writeAt _ _ _ _ (by omega) (by omega), List.take_of_length_le (by omega)]
  refine ⟨by rw [fill, writeAt_length _ _ _ (by omega), hs2], ?_, ?_⟩
  · rw [fill, take_writeAt _ _ _ _ (by omega) (by omega), take_writeAt _ _ _ _ (by omega) (by omega)]
  · rw [show 28 + 16 * B = 28 + 16 * slot + 16 + 16 * (B - 1 - slot) by omega, take_add_slice, take_add_slice,
      take_add_slice, p1, p2, p3, p4, withNode]
    simp only [List.append_assoc]

variable [HashModel]

/-- `level`: hashes level `t` (log2 arity `b`). The node of index `node` at level `t − 1` is in `src` at
its slot, its siblings are `sib`; the parent goes to `dst` at its slot for the next level (log2 arity
`e`). Returns both buffers. -/
def levelFn (src dst sib : Bytes) (node t b e : Nat) : Traced (Bytes × Bytes) := do
  let src := fill (setB8 (setB7 src t) (node / 2 ^ b)) sib (node % 2 ^ b)
  let dst ← hashTo (src.take (28 + 16 * 2 ^ b)) dst (28 + 16 * (node / 2 ^ b % 2 ^ e))
  pure (src, dst)

/-- `climb`: levels `t, t + 1, …` with the log2 arities `bs`, from the node of index `node` at level
`t − 1`, held by `hold t x y` at its slot; `path` holds the siblings, level after level; `e` is the log2
arity that places the last node. -/
def climbLoop (e : Nat) : List Nat → Nat → Bytes → Bytes → Bytes → Nat → Traced (Bytes × Bytes)
  | [], _, x, y, _, _ => pure (x, y)
  | b :: bs, t, x, y, path, node => do
    let sib := path.take (16 * (2 ^ b - 1))
    let r ← if t % 2 = 1 then levelFn x y sib node t b (bs.headD e)
      else Prod.swap <$> levelFn y x sib node t b (bs.headD e)
    climbLoop e bs (t + 1) r.1 r.2 (path.drop (16 * (2 ^ b - 1))) (node / 2 ^ b)

/-- The climb from the node of index `node` at level 0, in `x` at its slot: the node reached, read from
its slot. -/
def climbFn (e : Nat) (bs : List Nat) (x y path : Bytes) (node : Nat) : Traced Bytes := do
  let r ← climbLoop e bs 1 x y path node
  pure (slice (hold (bs.length + 1) r.1 r.2) (28 + 16 * (node / 2 ^ bs.sum % 2 ^ e)) 16)

theorem levelFn_spec (pre src dst sib : Bytes) (node t b e : Nat) (hb : b ≤ 2) (he : e ≤ 2)
    (hi : Inv2 pre src dst) (hsib : sib.length = 16 * (2 ^ b - 1)) :
    (levelFn src dst sib node t b e).log =
      [pre ++ be t 1 ++ be (node / 2 ^ b) 4 ++
        withNode sib (slice src (28 + 16 * (node % 2 ^ b)) 16) (node % 2 ^ b)] ∧
    Inv2 pre (levelFn src dst sib node t b e).val.1 (levelFn src dst sib node t b e).val.2 ∧
    slice (levelFn src dst sib node t b e).val.2 (28 + 16 * (node / 2 ^ b % 2 ^ e)) 16 =
      trunc (pre ++ be t 1 ++ be (node / 2 ^ b) 4 ++
        withNode sib (slice src (28 + 16 * (node % 2 ^ b)) 16) (node % 2 ^ b)) := by
  obtain ⟨hs, hd, hps, hpd⟩ := hi
  have hB : 2 ^ b ≤ 4 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) hb
    simpa using this
  have hE : 2 ^ e ≤ 4 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) he
    simpa using this
  have hslot : node % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
  have hdslot : node / 2 ^ b % 2 ^ e < 2 ^ e := Nat.mod_lt _ (Nat.two_pow_pos e)
  obtain ⟨h1l, h1t, h123, h1s⟩ := setB78 src t (node / 2 ^ b) (by omega)
  obtain ⟨hFl, hF23, hF⟩ :=
    fill_spec (setB8 (setB7 src t) (node / 2 ^ b)) sib (node % 2 ^ b) (2 ^ b) (by omega) hB hslot hsib
  rw [h1s _ _ (by omega), h1t, hps] at hF
  rw [h123, hps] at hF23
  have hv1 : (levelFn src dst sib node t b e).val.1 = fill (setB8 (setB7 src t) (node / 2 ^ b)) sib (node % 2 ^ b) :=
    rfl
  have hv2 : (levelFn src dst sib node t b e).val.2 = writeAt dst (28 + 16 * (node / 2 ^ b % 2 ^ e))
      (HashModel.sha256 ((fill (setB8 (setB7 src t) (node / 2 ^ b)) sib (node % 2 ^ b)).take
        (28 + 16 * 2 ^ b))).toList := rfl
  have hd32 : ∀ x : Bytes, (HashModel.sha256 x).toList.length = 32 := by simp
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [levelFn, Traced.log_bind, hashTo_log, Traced.log_pure, List.append_nil]
    rw [hF]
  · rw [hv1, hFl]
  · rw [hv2, writeAt_length _ _ _ (by rw [hd32]; omega), hd]
  · rw [hv1, hF23]
  · rw [hv2, take_writeAt _ _ _ _ (by omega) (by omega), hpd]
  · rw [hv2, slice_writeAt _ _ _ _ (by rw [hd32]; omega) (by omega), ← hF]
    rfl

theorem climbLoop_spec (seed a7 : Bytes) (adrs : Nat → Nat → Adrs)
    (hadrs : ∀ lv m, (adrs lv m).encode = a7 ++ be lv 1 ++ be m 4) (e : Nat) (he : e ≤ 2) :
    ∀ (bs : List Nat) (t0 : Nat) (x y path : Bytes) (node : Nat), (∀ b ∈ bs, b ≤ 2) →
      pathLen bs ≤ path.length → Inv2 (seed ++ a7) x y →
      Inv2 (seed ++ a7) (climbLoop e bs (t0 + 1) x y path node).val.1
        (climbLoop e bs (t0 + 1) x y path node).val.2 ∧
      slice (hold (t0 + 1 + bs.length) (climbLoop e bs (t0 + 1) x y path node).val.1
          (climbLoop e bs (t0 + 1) x y path node).val.2) (28 + 16 * (node / 2 ^ bs.sum % 2 ^ e)) 16 =
        (climb seed adrs bs t0 node (slice (hold (t0 + 1) x y) (28 + 16 * (node % 2 ^ bs.headD e)) 16)
          path).val ∧
      (climbLoop e bs (t0 + 1) x y path node).log =
        (climb seed adrs bs t0 node (slice (hold (t0 + 1) x y) (28 + 16 * (node % 2 ^ bs.headD e)) 16)
          path).log := by
  intro bs
  induction bs with
  | nil =>
    intro t0 x y path node _ _ hi
    exact ⟨hi, by simp [climbLoop, climb], rfl⟩
  | cons b bs ih =>
    intro t0 x y path node hbs hpath hi
    have hb : b ≤ 2 := hbs b (List.mem_cons_self ..)
    have hbs' : ∀ b' ∈ bs, b' ≤ 2 := fun b' h => hbs b' (List.mem_cons_of_mem _ h)
    have hpl : pathLen (b :: bs) = 16 * (2 ^ b - 1) + pathLen bs := by simp [pathLen]
    have hsib : (path.take (16 * (2 ^ b - 1))).length = 16 * (2 ^ b - 1) := by simp; omega
    have hpath' : pathLen bs ≤ (path.drop (16 * (2 ^ b - 1))).length := by simp; omega
    have he' : bs.headD e ≤ 2 := by
      cases bs with
      | nil => exact he
      | cons b' _ => exact hbs' b' (List.mem_cons_self ..)
    have hdiv : node / 2 ^ (b :: bs).sum = node / 2 ^ b / 2 ^ bs.sum := by
      rw [List.sum_cons, Nat.pow_add, Nat.div_div_eq_div_mul]
    have hlen : t0 + 1 + (b :: bs).length = t0 + 1 + 1 + bs.length := by simp; omega
    have hin : ∀ W, seed ++ a7 ++ be (t0 + 1) 1 ++ be (node / 2 ^ b) 4 ++ W =
        tweakInput seed (adrs (t0 + 1) (node / 2 ^ b)) W := by
      intro W; simp [tweakInput, hadrs]
    rw [hlen, hdiv, show (b :: bs).headD e = b from rfl]
    by_cases ht : (t0 + 1) % 2 = 1
    · obtain ⟨hlog, hi', hval⟩ := levelFn_spec (seed ++ a7) x y (path.take (16 * (2 ^ b - 1))) node (t0 + 1) b
        (bs.headD e) hb he' hi hsib
      have ih' := ih (t0 + 1) _ _ (path.drop (16 * (2 ^ b - 1))) (node / 2 ^ b) hbs' hpath' hi'
      rw [hold_even (t := t0 + 1 + 1) (by omega), hval, hin] at ih'
      rw [hin] at hlog
      rw [hold_odd ht]
      simp only [climbLoop, climb, ite_eq_left ht, Traced.val_bind, Traced.log_bind, th_val, th_log, hlog]
      exact ⟨ih'.1, ih'.2.1, by rw [ih'.2.2]⟩
    · obtain ⟨hlog, hi', hval⟩ := levelFn_spec (seed ++ a7) y x (path.take (16 * (2 ^ b - 1))) node (t0 + 1) b
        (bs.headD e) hb he' hi.symm hsib
      have ih' := ih (t0 + 1) _ _ (path.drop (16 * (2 ^ b - 1))) (node / 2 ^ b) hbs' hpath' hi'.symm
      rw [hold_odd (t := t0 + 1 + 1) (by omega), hval, hin] at ih'
      rw [hin] at hlog
      rw [hold_even ht]
      simp only [climbLoop, climb, ite_eq_right ht, Traced.val_bind, Traced.log_bind, Traced.val_map,
        Traced.log_map, th_val, th_log, hlog, Prod.fst_swap, Prod.snd_swap]
      exact ⟨ih'.1, ih'.2.1, by rw [ih'.2.2]⟩

/-- The climb of the verifier is the climb of the specification, in value and in hash inputs, for levels
of arity 2 or 4 and an address that varies only in its level and node fields. -/
theorem climbFn_eq (seed a7 : Bytes) (adrs : Nat → Nat → Adrs)
    (hadrs : ∀ lv m, (adrs lv m).encode = a7 ++ be lv 1 ++ be m 4) (e : Nat) (he : e ≤ 2) (bs : List Nat)
    (x y path : Bytes) (node : Nat) (hbs : ∀ b ∈ bs, b ≤ 2) (hpath : pathLen bs ≤ path.length)
    (hi : Inv2 (seed ++ a7) x y) :
    climbFn e bs x y path node = climb seed adrs bs 0 node (slice x (28 + 16 * (node % 2 ^ bs.headD e)) 16) path := by
  obtain ⟨-, hval, hlog⟩ := climbLoop_spec seed a7 adrs hadrs e he bs 0 x y path node hbs hpath hi
  rw [hold_odd (t := 0 + 1) (by decide)] at hval hlog
  apply Traced.ext
  · simp only [climbFn, Traced.val_bind, Traced.val_pure]
    rw [show bs.length + 1 = 0 + 1 + bs.length by omega]
    exact hval
  · simp only [climbFn, Traced.log_bind, Traced.log_pure, List.append_nil]
    exact hlog

end BSlhDsa128.Loop
