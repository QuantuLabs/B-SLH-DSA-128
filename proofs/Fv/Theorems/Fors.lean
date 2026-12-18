import Fv.Theorems.Merkle

/-! # FORS+C (theorem group d)

The digest fields as SPEC "Verification" step 1 reads them: from bit 0, most significant bit first, `x_0 …
x_{k−1}` (`a` bits each), `idx` (`h` bits), then `z` bits that must be zero; an accepted signature meets the
zero-bits condition. The node indices of SPEC "Hashing" type 3. Forest binding: two different FORS
signatures of the same digest that give the same FORS public key contain a collision. -/

namespace Fv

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
index of SPEC "Hashing" type 3 at level `t` for `s = bf·t`. -/
theorem fors_node_index (a s i x : Nat) (hs : s ≤ a) : (i * 2 ^ a + x) / 2 ^ s = i * 2 ^ (a - s) + x / 2 ^ s := by
  have : i * 2 ^ a = i * 2 ^ (a - s) * 2 ^ s := by rw [Nat.mul_assoc, Nat.pow_sub_mul_pow 2 hs]
  rw [this, Nat.add_comm (i * 2 ^ (a - s) * 2 ^ s) x, Nat.add_mul_div_right _ _ (Nat.two_pow_pos s), Nat.add_comm]

/-- The slot of that node among its siblings is `(x >> s) mod 2^b`, as in SPEC "Verification" step 2. -/
theorem fors_slot (a s b i x : Nat) (h : s + b ≤ a) : (i * 2 ^ a + x) / 2 ^ s % 2 ^ b = x / 2 ^ s % 2 ^ b := by
  rw [fors_node_index a s i x (by omega)]
  have : i * 2 ^ (a - s) = i * 2 ^ (a - s - b) * 2 ^ b := by
    rw [Nat.mul_assoc, Nat.pow_sub_mul_pow 2 (by omega : b ≤ a - s)]
  rw [this, Nat.add_comm, Nat.add_mul_mod_self_right]

theorem flatten_inj_16 : ∀ {xs ys : List Bytes}, (∀ x ∈ xs, x.length = 16) → (∀ y ∈ ys, y.length = 16) →
    xs.flatten = ys.flatten → xs = ys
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
    rw [h1, flatten_inj_16 (fun a ha => hx a (List.mem_cons_of_mem _ ha))
      (fun a ha => hy a (List.mem_cons_of_mem _ ha)) h2]

theorem ForsPart.eq_of {f g : ForsPart} (h1 : f.sk = g.sk) (h2 : f.path = g.path) : f = g := by
  cases f
  cases g
  simp only at h1 h2
  rw [h1, h2]

variable [HashModel]

theorem forsRoots_log_length (p : Params) (seed : Bytes) (g0 : Nat) (dg : Bytes) :
    ∀ (i : Nat) (fs : List ForsPart), (forsRoots p seed g0 dg i fs).log.length = fs.length * (1 + p.forsSchedule.length)
  | _, [] => by simp [forsRoots]
  | i, f :: fs => by
    simp only [forsRoots, Traced.log_bind, Traced.log_pure, th_log, List.length_append, List.length_cons,
      List.length_nil, climb_log_length, forsRoots_log_length p seed g0 dg (i + 1) fs, Nat.succ_mul]
    omega

theorem forsRoots_val (p : Params) (seed : Bytes) (g0 : Nat) (dg : Bytes) :
    ∀ (i : Nat) (fs : List ForsPart), (forsRoots p seed g0 dg i fs).val.length = fs.length ∧
      ∀ r ∈ (forsRoots p seed g0 dg i fs).val, r.length = 16
  | _, [] => by simp [forsRoots]
  | i, f :: fs => by
    have ih := forsRoots_val p seed g0 dg (i + 1) fs
    simp only [forsRoots, Traced.val_bind, Traced.val_pure, List.length_cons, List.mem_cons]
    refine ⟨by rw [ih.1], ?_⟩
    rintro r (rfl | hr)
    · exact climb_val_length _ _ _ _ _ _ _ (th_length ..)
    · exact ih.2 r hr

/-- The FORS roots: two different lists of FORS signature parts of the same digest, with the path lengths
the verifier reads, that give the same roots contain a collision at the same step of their transcripts. -/
theorem forsRoots_binding (p : Params) (seed : Bytes) (g0 : Nat) (dg : Bytes) :
    ∀ (i : Nat) (fs1 fs2 : List ForsPart), fs1.length = fs2.length →
      (∀ f ∈ fs1, f.path.length = pathLen p.forsSchedule) → (∀ f ∈ fs2, f.path.length = pathLen p.forsSchedule) →
      fs1 ≠ fs2 → (forsRoots p seed g0 dg i fs1).val = (forsRoots p seed g0 dg i fs2).val →
      CollidesIn (forsRoots p seed g0 dg i fs1).log (forsRoots p seed g0 dg i fs2).log
  | _, [], [], _, _, _, hne, _ => absurd rfl hne
  | _, [], _ :: _, hl, _, _, _, _ => absurd hl (by simp)
  | _, _ :: _, [], hl, _, _, _, _ => absurd hl (by simp)
  | i, f1 :: fs1, f2 :: fs2, hl, h1, h2, hne, h => by
    simp only [forsRoots, Traced.val_bind, Traced.val_pure, Traced.log_bind, Traced.log_pure, th_val, th_log,
      List.append_nil, List.cons_append, List.nil_append, List.cons.injEq] at h ⊢
    obtain ⟨hroot, hrest⟩ := h
    have hc := climb_log_length seed (forsAdrs g0) p.forsSchedule
    by_cases hf : f1 = f2
    · subst hf
      refine CollidesIn.cons (CollidesIn.append_left rfl ?_)
      exact forsRoots_binding p seed g0 dg (i + 1) fs1 fs2 (by simpa using hl)
        (fun f hf => h1 f (List.mem_cons_of_mem _ hf)) (fun f hf => h2 f (List.mem_cons_of_mem _ hf))
        (fun e => hne (by rw [e])) hrest
    · by_cases hp : (trunc (tweakInput seed (forsAdrs g0 0 (i * 2 ^ p.a + forsIndex p dg i)) f1.sk), f1.path) =
          (trunc (tweakInput seed (forsAdrs g0 0 (i * 2 ^ p.a + forsIndex p dg i)) f2.sk), f2.path)
      · obtain ⟨hleaf, hpath⟩ := Prod.mk.inj hp
        exact CollidesIn.head ⟨fun e => hf (ForsPart.eq_of (tweakInput_inj e) hpath), hleaf⟩
      · exact CollidesIn.cons (CollidesIn.append_right (by rw [hc, hc])
          (climb_binding_pair seed (forsAdrs g0) p.forsSchedule 0 _ _ _ _ _ (trunc_length _) (trunc_length _)
            (h1 f1 (List.mem_cons_self ..)) (h2 f2 (List.mem_cons_self ..)) hp hroot))

/-- Forest binding: two different lists of FORS signature parts of the same digest under the same FORS
instance, with the path lengths the verifier reads, that give the same FORS public key contain two distinct
inputs with the same truncated hash at the same step of their transcripts. -/
theorem forsPk_binding (p : Params) (seed : Bytes) (g0 : Nat) (dg : Bytes) (fs1 fs2 : List ForsPart)
    (hl : fs1.length = fs2.length) (h1 : ∀ f ∈ fs1, f.path.length = pathLen p.forsSchedule)
    (h2 : ∀ f ∈ fs2, f.path.length = pathLen p.forsSchedule) (hne : fs1 ≠ fs2)
    (h : (forsPkFromSig p seed g0 dg fs1).val = (forsPkFromSig p seed g0 dg fs2).val) :
    CollidesIn (forsPkFromSig p seed g0 dg fs1).log (forsPkFromSig p seed g0 dg fs2).log := by
  simp only [forsPkFromSig, Traced.val_bind, Traced.log_bind, th_val, th_log] at h ⊢
  have hlen : (forsRoots p seed g0 dg 0 fs1).log.length = (forsRoots p seed g0 dg 0 fs2).log.length := by
    rw [forsRoots_log_length, forsRoots_log_length, hl]
  by_cases hr : (forsRoots p seed g0 dg 0 fs1).val = (forsRoots p seed g0 dg 0 fs2).val
  · exact CollidesIn.append_right hlen (forsRoots_binding p seed g0 dg 0 fs1 fs2 hl h1 h2 hne hr)
  · refine CollidesIn.append_left hlen (CollidesIn.head ⟨fun e => hr ?_, h⟩)
    exact flatten_inj_16 (forsRoots_val p seed g0 dg 0 fs1).2 (forsRoots_val p seed g0 dg 0 fs2).2
      (tweakInput_inj e)

/-- An accepted signature's message digest has its `z` bits after `idx` at zero. -/
theorem verify_zero_bits {p : Params} {pk ctx msg sig : Bytes} (h : verify p pk ctx msg sig = true) :
    ∀ j ∈ List.range' (p.k * p.a + p.h) p.z,
      bit (HashModel.sha256 (msgInput (pk.take 16) (pk.drop 16) (sig.take 16) ctx msg)).toList j = 0 := by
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

end Fv
