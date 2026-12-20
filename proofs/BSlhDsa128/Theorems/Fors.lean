import BSlhDsa128.Theorems.Fold

/-! # FORS+C

The digest fields as SPEC "Verification" step 1 reads them: from bit 0, most significant bit first, `x_0 …
x_{k−1}` (`a` bits each), `idx` (`h` bits), then `z` bits that must be zero; an accepted signature meets the
zero-bits condition. The node indices of SPEC "Hashing" type 3. Binding of `P_0`: two different FORS
signatures of the same digest that give the same `P_0` (the children of the roots, folded tops) contain a
collision. -/

namespace BSlhDsa128

theorem forsIndex_lt (p : Params) (dg : Bytes) (i : Nat) : forsIndex p dg i < 2 ^ p.a := bitsAt_lt _ _ _

theorem leafIndex_lt (p : Params) (dg : Bytes) : leafIndex p dg < 2 ^ p.h := bitsAt_lt _ _ _

/-- `x_i` is the number spelled by the `a` digest bits from bit `i·a`. -/
theorem forsIndex_eq_bits {p : Params} (hp : p.Valid) {dg : Bytes} (hdg : dg.length = 32) {i : Nat}
    (hi : i < p.k) : forsIndex p dg i = ofBits ((List.range' (i * p.a) p.a).map (bit dg)) := by
  apply bitsAt_eq_ofBits
  have h1 := hp.bits_le
  have h2 : (i + 1) * p.a ≤ p.k * p.a := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, Nat.one_mul] at h2
  rw [hdg]
  omega

/-- `idx` is the number spelled by the `h` digest bits after the FORS indices. -/
theorem leafIndex_eq_bits {p : Params} (hp : p.Valid) {dg : Bytes} (hdg : dg.length = 32) :
    leafIndex p dg = ofBits ((List.range' (p.k * p.a) p.h).map (bit dg)) :=
  bitsAt_eq_ofBits _ _ _ (by have := hp.bits_le; omega)

/-- The zero-bits condition holds exactly when the `z` digest bits after `idx` are all zero. -/
theorem zeroOK_iff {p : Params} (hp : p.Valid) {dg : Bytes} (hdg : dg.length = 32) :
    zeroOK p dg = true ↔ ∀ j ∈ List.range' (p.k * p.a + p.h) p.z, bit dg j = 0 := by
  rw [zeroOK, beq_iff_eq, bitsAt_eq_ofBits _ _ _ (by have := hp.bits_le; omega), ofBits_eq_zero_iff,
    List.forall_mem_map]

/-- The node `(i·2^a + x) >> s` of the climb from leaf `x` of tree `i` is `i·2^(a − s) + (x >> s)`, the
index of SPEC "Hashing" type 3 at level `t` for `s = s(t)`. -/
theorem fors_node_index (a s i x : Nat) (hs : s ≤ a) : (i * 2 ^ a + x) / 2 ^ s = i * 2 ^ (a - s) + x / 2 ^ s := by
  have : i * 2 ^ a = i * 2 ^ (a - s) * 2 ^ s := by rw [Nat.mul_assoc, Nat.pow_sub_mul_pow 2 hs]
  rw [this, Nat.add_comm (i * 2 ^ (a - s) * 2 ^ s) x, Nat.add_mul_div_right _ _ (Nat.two_pow_pos s), Nat.add_comm]

/-- The slot of that node among its siblings is `(x >> s) mod 2^b`, as in SPEC "Verification" step 2. -/
theorem fors_slot (a s b i x : Nat) (h : s + b ≤ a) : (i * 2 ^ a + x) / 2 ^ s % 2 ^ b = x / 2 ^ s % 2 ^ b := by
  rw [fors_node_index a s i x (by omega)]
  have : i * 2 ^ (a - s) = i * 2 ^ (a - s - b) * 2 ^ b := by
    rw [Nat.mul_assoc, Nat.pow_sub_mul_pow 2 (by omega : b ≤ a - s)]
  rw [this, Nat.add_comm, Nat.add_mul_mod_self_right]

theorem flatten_inj_len {n : Nat} (hn : 0 < n) : ∀ {xs ys : List Bytes}, (∀ x ∈ xs, x.length = n) →
    (∀ y ∈ ys, y.length = n) → xs.flatten = ys.flatten → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, hy, h => by
    have := hy y (List.mem_cons_self ..)
    simp only [List.flatten_nil, List.flatten_cons] at h
    have := congrArg List.length h
    simp only [List.length_nil, List.length_append] at this
    omega
  | x :: _, [], hx, _, h => by
    have := hx x (List.mem_cons_self ..)
    simp only [List.flatten_nil, List.flatten_cons] at h
    have := congrArg List.length h
    simp only [List.length_nil, List.length_append] at this
    omega
  | x :: xs, y :: ys, hx, hy, h => by
    simp only [List.flatten_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [hx x (List.mem_cons_self ..), hy y (List.mem_cons_self ..)])
    rw [h1, flatten_inj_len hn (fun a ha => hx a (List.mem_cons_of_mem _ ha))
      (fun a ha => hy a (List.mem_cons_of_mem _ ha)) h2]

theorem flatten_inj_16 {xs ys : List Bytes} (hx : ∀ x ∈ xs, x.length = 16) (hy : ∀ y ∈ ys, y.length = 16)
    (h : xs.flatten = ys.flatten) : xs = ys :=
  flatten_inj_len (by decide) hx hy h

theorem ForsPart.eq_of {f g : ForsPart} (h1 : f.sk = g.sk) (h2 : f.path = g.path) : f = g := by
  cases f
  cases g
  simp only at h1 h2
  rw [h1, h2]

/-- With `2·fq < a`, the FORS path has `16·(a − 1 + fq)` bytes below the top and 16 more at the top. -/
theorem fors_pathLen {p : Params} (hfq : 2 * p.fq + 1 ≤ p.a) :
    pathLen (sched p.a p.fq) = pathLen (sched (p.a - 1) p.fq) + 16 := by
  rw [pathLen_sched _ _ (by omega), pathLen_sched _ _ (by omega)]
  omega

variable [HashModel]

theorem forsTops_log_length (p : Params) (seed : Bytes) (g0 : Nat) (dg : Bytes) :
    ∀ (i : Nat) (fs : List ForsPart),
      (forsTops p seed g0 dg i fs).log.length = fs.length * (1 + (sched (p.a - 1) p.fq).length)
  | _, [] => by simp [forsTops]
  | i, f :: fs => by
    simp only [forsTops, Traced.log_bind, Traced.log_pure, th_log, List.length_append, List.length_cons,
      List.length_nil, climbTop_log, climb_log_length, forsTops_log_length p seed g0 dg (i + 1) fs, Nat.succ_mul]
    omega

theorem forsTops_val (p : Params) (hfq : 2 * p.fq + 1 ≤ p.a) (seed : Bytes) (g0 : Nat) (dg : Bytes) :
    ∀ (i : Nat) (fs : List ForsPart), (∀ f ∈ fs, f.path.length = pathLen (sched p.a p.fq)) →
      (forsTops p seed g0 dg i fs).val.length = fs.length ∧ ∀ r ∈ (forsTops p seed g0 dg i fs).val, r.length = 32
  | _, [], _ => by simp [forsTops]
  | i, f :: fs, hp => by
    have ih := forsTops_val p hfq seed g0 dg (i + 1) fs (fun g hg => hp g (List.mem_cons_of_mem _ hg))
    simp only [forsTops, Traced.val_bind, Traced.val_pure, List.length_cons, List.mem_cons]
    refine ⟨by rw [ih.1], ?_⟩
    rintro r (rfl | hr)
    · exact climbTop_val_length _ _ _ _ _ _ (th_length ..)
        (by rw [hp f (List.mem_cons_self ..), fors_pathLen hfq])
    · exact ih.2 r hr

/-- The FORS tops: two different lists of FORS signature parts of the same digest, with the path lengths
the verifier reads, that give the same children of the roots contain a collision at the same step of
their transcripts. -/
theorem forsTops_binding (p : Params) (hfq : 2 * p.fq + 1 ≤ p.a) (seed : Bytes) (g0 : Nat) (dg : Bytes) :
    ∀ (i : Nat) (fs1 fs2 : List ForsPart), fs1.length = fs2.length →
      (∀ f ∈ fs1, f.path.length = pathLen (sched p.a p.fq)) →
      (∀ f ∈ fs2, f.path.length = pathLen (sched p.a p.fq)) →
      fs1 ≠ fs2 → (forsTops p seed g0 dg i fs1).val = (forsTops p seed g0 dg i fs2).val →
      CollidesIn (forsTops p seed g0 dg i fs1).log (forsTops p seed g0 dg i fs2).log
  | _, [], [], _, _, _, hne, _ => absurd rfl hne
  | _, [], _ :: _, hl, _, _, _, _ => absurd hl (by simp)
  | _, _ :: _, [], hl, _, _, _, _ => absurd hl (by simp)
  | i, f1 :: fs1, f2 :: fs2, hl, h1, h2, hne, h => by
    simp only [forsTops, Traced.val_bind, Traced.val_pure, Traced.log_bind, Traced.log_pure, th_val, th_log,
      List.append_nil, List.cons_append, List.nil_append, List.cons.injEq] at h ⊢
    obtain ⟨htop, hrest⟩ := h
    have hc : ∀ n path, (climbTop seed (forsAdrs g0) (sched (p.a - 1) p.fq) (i * 2 ^ p.a + forsIndex p dg i)
        n path).log.length = (sched (p.a - 1) p.fq).length := by
      intro n path
      rw [climbTop_log, climb_log_length]
    by_cases hf : f1 = f2
    · subst hf
      refine CollidesIn.cons (CollidesIn.append_left rfl ?_)
      exact forsTops_binding p hfq seed g0 dg (i + 1) fs1 fs2 (by simpa using hl)
        (fun f hf => h1 f (List.mem_cons_of_mem _ hf)) (fun f hf => h2 f (List.mem_cons_of_mem _ hf))
        (fun e => hne (by rw [e])) hrest
    · by_cases hp : (trunc (tweakInput seed (forsAdrs g0 0 (i * 2 ^ p.a + forsIndex p dg i)) f1.sk), f1.path) =
          (trunc (tweakInput seed (forsAdrs g0 0 (i * 2 ^ p.a + forsIndex p dg i)) f2.sk), f2.path)
      · obtain ⟨hleaf, hpath⟩ := Prod.mk.inj hp
        exact CollidesIn.head ⟨fun e => hf (ForsPart.eq_of (tweakInput_inj e) hpath), hleaf⟩
      · exact CollidesIn.cons (CollidesIn.append_right (by rw [hc, hc])
          (climbTop_binding_pair seed (forsAdrs g0) _ _ _ _ _ _ (trunc_length _) (trunc_length _)
            (by rw [h1 f1 (List.mem_cons_self ..), fors_pathLen hfq])
            (by rw [h2 f2 (List.mem_cons_self ..), fors_pathLen hfq]) hp htop))

/-- Binding of `P_0`: two different lists of FORS signature parts of one digest under one FORS instance,
with the tree count and path lengths the verifier reads, that give the same `P_0` contain two distinct
inputs with the same truncated hash at the same step of their transcripts. `P_0` binds, for every tree,
the secret value and every sibling of its path, the sibling of the top level included. -/
theorem forsMsg_binding (p : Params) (hfq : 2 * p.fq + 1 ≤ p.a) (seed : Bytes) (g0 : Nat) (dg : Bytes)
    (fs1 fs2 : List ForsPart) (hl : fs1.length = fs2.length)
    (h1 : ∀ f ∈ fs1, f.path.length = pathLen (sched p.a p.fq))
    (h2 : ∀ f ∈ fs2, f.path.length = pathLen (sched p.a p.fq)) (hne : fs1 ≠ fs2)
    (h : (forsTops p seed g0 dg 0 fs1).val.flatten = (forsTops p seed g0 dg 0 fs2).val.flatten) :
    CollidesIn (forsTops p seed g0 dg 0 fs1).log (forsTops p seed g0 dg 0 fs2).log :=
  forsTops_binding p hfq seed g0 dg 0 fs1 fs2 hl h1 h2 hne
    (flatten_inj_len (by decide) (forsTops_val p hfq seed g0 dg 0 fs1 h1).2 (forsTops_val p hfq seed g0 dg 0 fs2 h2).2 h)

/-- An accepted signature's message digest has its `z` bits after `idx` at zero. -/
theorem verify_zero_bits {p : Params} {pk ctx msg sig : Bytes} (h : verify p pk ctx msg sig = true) :
    ∀ j ∈ List.range' (p.k * p.a + p.h) p.z,
      bit (HashModel.sha256 (msgInput (boundSeed p (pk.take 16)) (pk.drop 16) (sig.take 16) ctx msg
        (slice sig 16 4))).toList j = 0 := by
  unfold verify verifyT at h
  split at h
  · rename_i hc
    have hv := (Params.valid_iff p).mp hc.1
    simp only [Traced.val_bind, hash, parse] at h
    split at h
    · rename_i hz
      exact (zeroOK_iff hv (by simp)).mp hz
    · simp at h
  · simp at h

end BSlhDsa128
