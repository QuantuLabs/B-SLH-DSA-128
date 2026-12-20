import BSlhDsa128.Theorems.Fors
import BSlhDsa128.Theorems.Wots

/-! # Parsing and hash count

A signature whose length is not `size` is rejected without a hash evaluation. For a signature of length
`size`, the parsed fields have the SPEC lengths and, in order, are the signature; a list of fields with the
SPEC lengths is parsed back from its bytes. An accepting verification evaluates the hash exactly
`hash_calls` times. -/

namespace BSlhDsa128

/-! ## Signature layout -/

theorem parseFors_length (pl : Nat) : ∀ (n : Nat) (x : Bytes), (parseFors pl n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [parseFors, parseFors_length pl n]

theorem parseFors_bytes (pl : Nat) : ∀ (n : Nat) (x : Bytes),
    ((parseFors pl n x).map fun f => f.sk ++ f.path).flatten = x.take (n * (16 + pl))
  | 0, _ => by simp [parseFors]
  | n + 1, x => by
    simp only [parseFors, List.map_cons, List.flatten_cons, parseFors_bytes pl n, slice]
    rw [← List.take_add, ← List.take_add]
    congr 1
    rw [Nat.succ_mul]
    omega

theorem parseFors_wf (pl : Nat) : ∀ (n : Nat) (x : Bytes), n * (16 + pl) ≤ x.length →
    ∀ f ∈ parseFors pl n x, f.sk.length = 16 ∧ f.path.length = pl
  | 0, _, _ => by simp [parseFors]
  | n + 1, x, h => by
    rw [Nat.succ_mul] at h
    simp only [parseFors, List.mem_cons, forall_eq_or_imp, slice, List.length_take, List.length_drop]
    exact ⟨⟨by omega, by omega⟩, parseFors_wf pl n _ (by simp only [List.length_drop]; omega)⟩

theorem parseFors_flatten (pl : Nat) : ∀ (fs : List ForsPart) (rest : Bytes),
    (∀ f ∈ fs, f.sk.length = 16 ∧ f.path.length = pl) →
    parseFors pl fs.length ((fs.map fun f => f.sk ++ f.path).flatten ++ rest) = fs
  | [], _, _ => rfl
  | f :: fs, rest, h => by
    have ⟨h1, h2⟩ := h f (List.mem_cons_self ..)
    simp only [List.length_cons, parseFors, List.map_cons, List.flatten_cons, List.append_assoc, slice]
    have e1 : (f.sk ++ (f.path ++ ((fs.map fun f => f.sk ++ f.path).flatten ++ rest))).take 16 = f.sk :=
      List.take_left' h1
    have e2 : (f.sk ++ (f.path ++ ((fs.map fun f => f.sk ++ f.path).flatten ++ rest))).drop 16 =
        f.path ++ ((fs.map fun f => f.sk ++ f.path).flatten ++ rest) := List.drop_left' h1
    have e3 : (f.sk ++ (f.path ++ ((fs.map fun f => f.sk ++ f.path).flatten ++ rest))).drop (16 + pl) =
        (fs.map fun f => f.sk ++ f.path).flatten ++ rest := by
      rw [← List.append_assoc, List.drop_left' (by rw [List.length_append, h1, h2])]
    rw [e1, e2, e3, List.take_left' h2,
      parseFors_flatten pl fs rest (fun g hg => h g (List.mem_cons_of_mem _ hg))]

theorem parseLayers_length (p : Params) : ∀ (ts : List (Nat × Nat)) (x : Bytes),
    (parseLayers p ts x).length = ts.length
  | [], _ => rfl
  | _ :: ts, x => by simp [parseLayers, parseLayers_length p ts]

theorem parseLayers_bytes (p : Params) : ∀ (ts : List (Nat × Nat)) (x : Bytes),
    ((parseLayers p ts x).map fun L => L.ctr ++ L.chains ++ L.path).flatten = x.take (ts.map p.layerPartLen).sum
  | [], _ => by simp [parseLayers]
  | t :: ts, x => by
    simp only [parseLayers, List.map_cons, List.flatten_cons, parseLayers_bytes p ts, slice, List.sum_cons,
      Params.layerPartLen]
    rw [← List.take_add, ← List.take_add, ← List.take_add]

theorem parseLayers_wf (p : Params) : ∀ (ts : List (Nat × Nat)) (x : Bytes), (ts.map p.layerPartLen).sum ≤ x.length →
    ∀ L ∈ (parseLayers p ts x).zip ts, L.1.ctr.length = 4 ∧ L.1.chains.length = 16 * p.l ∧
      L.1.path.length = pathLen (sched L.2.1 L.2.2)
  | [], _, _ => by simp [parseLayers]
  | t :: ts, x, h => by
    simp only [List.map_cons, List.sum_cons, Params.layerPartLen] at h
    simp only [parseLayers, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, slice, List.length_take,
      List.length_drop]
    refine ⟨⟨by omega, by omega, by omega⟩, parseLayers_wf p ts _ ?_⟩
    simp only [List.length_drop, Params.layerPartLen]
    omega

theorem parseLayers_cons_append (p : Params) (t : Nat × Nat) (ts : List (Nat × Nat)) (L : LayerPart) (Y : Bytes)
    (h1 : L.ctr.length = 4) (h2 : L.chains.length = 16 * p.l) (h3 : L.path.length = pathLen (sched t.1 t.2)) :
    parseLayers p (t :: ts) ((L.ctr ++ L.chains ++ L.path) ++ Y) = L :: parseLayers p ts Y := by
  have hL : (L.ctr ++ L.chains ++ L.path).length = p.layerPartLen t := by
    simp only [List.length_append, h1, h2, h3, Params.layerPartLen]
  rw [parseLayers, List.drop_left' hL]
  congr 1
  cases L with
  | mk ctr chains path =>
    simp only at h1 h2 h3 ⊢
    simp only [LayerPart.mk.injEq, slice]
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.append_assoc]
      exact List.take_left' h1
    · simp only [List.append_assoc]
      rw [List.drop_left' h1]
      exact List.take_left' h2
    · rw [List.append_assoc (ctr ++ chains) path Y,
        List.drop_left' (by simp only [List.length_append, h1, h2]), List.take_left' h3]

theorem parseLayers_flatten (p : Params) : ∀ (ts : List (Nat × Nat)) (Ls : List LayerPart) (rest : Bytes),
    Ls.length = ts.length →
    (∀ L ∈ Ls.zip ts, L.1.ctr.length = 4 ∧ L.1.chains.length = 16 * p.l ∧
      L.1.path.length = pathLen (sched L.2.1 L.2.2)) →
    parseLayers p ts ((Ls.map fun L => L.ctr ++ L.chains ++ L.path).flatten ++ rest) = Ls
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hl, _ => absurd hl (by simp)
  | _ :: _, [], _, hl, _ => absurd hl (by simp)
  | t :: ts, L :: Ls, rest, hl, h => by
    have ⟨h1, h2, h3⟩ := h (L, t) (by simp)
    simp only [List.map_cons, List.flatten_cons]
    rw [List.append_assoc, parseLayers_cons_append p t ts L _ h1 h2 h3,
      parseLayers_flatten p ts Ls rest (by simpa using hl) (fun M hM => h M (List.mem_cons_of_mem _ hM))]

/-- The parsed fields, in order, are the signature. -/
theorem parse_bytes (p : Params) (sig : Bytes) (h : sig.length = p.sigLen) : (parse p sig).bytes = sig := by
  simp only [parse, SigParts.bytes, parseFors_bytes, parseLayers_bytes, slice]
  rw [← List.take_add, ← List.take_add, Params.forsPartLen, ← List.take_add, List.take_of_length_le]
  rw [h, Params.sigLen, Params.forsPartLen]
  omega

/-- The parsed fields have the lengths of SPEC "Signature". -/
theorem parse_wellFormed (p : Params) (sig : Bytes) (h : sig.length = p.sigLen) :
    (parse p sig).WellFormed p := by
  simp only [Params.sigLen, Params.forsPartLen] at h
  refine ⟨?_, ?_, parseFors_length _ _ _, parseFors_wf _ _ _ ?_, parseLayers_length _ _ _, parseLayers_wf _ _ _ ?_⟩
  · simp only [parse, List.length_take]; omega
  · simp only [parse, slice, List.length_take, List.length_drop]; omega
  · simp only [List.length_drop]; omega
  · simp only [List.length_drop, Params.forsPartLen]; omega

/-- A list of fields with the SPEC lengths has `size` bytes. -/
theorem SigParts.bytes_length {p : Params} {s : SigParts} (h : s.WellFormed p) : s.bytes.length = p.sigLen := by
  obtain ⟨hr, hc, hk, hf, hd, hL⟩ := h
  simp only [SigParts.bytes, List.length_append, hr, hc, Params.sigLen, Params.forsPartLen]
  rw [length_flatten_map _ (16 + pathLen (sched p.a p.fq)) _ (fun f hf' => by
    rw [List.length_append, (hf f hf').1, (hf f hf').2]), hk, Nat.mul_comm]
  congr 1
  have key : ∀ (Ls : List LayerPart) (ts : List (Nat × Nat)), Ls.length = ts.length →
      (∀ L ∈ Ls.zip ts, L.1.ctr.length = 4 ∧ L.1.chains.length = 16 * p.l ∧
        L.1.path.length = pathLen (sched L.2.1 L.2.2)) →
      ((Ls.map fun L => L.ctr ++ L.chains ++ L.path).flatten).length = (ts.map p.layerPartLen).sum := by
    intro Ls
    induction Ls with
    | nil => intro ts hl _; cases ts <;> simp_all
    | cons L Ls ih =>
      intro ts hl hz
      cases ts with
      | nil => simp at hl
      | cons t ts =>
        have ⟨h1, h2, h3⟩ := hz (L, t) (by simp)
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons, h1, h2, h3,
          Params.layerPartLen, ih ts (by simpa using hl) (fun M hM => hz M (List.mem_cons_of_mem _ hM))]
  exact key s.layers p.trees hd hL

/-- A list of fields with the SPEC lengths is parsed back from its bytes. -/
theorem parse_of_wellFormed {p : Params} {s : SigParts} (h : s.WellFormed p) : parse p s.bytes = s := by
  obtain ⟨hr, hc, hk, hf, hd, hL⟩ := h
  have hF : ((s.fors.map fun f => f.sk ++ f.path).flatten).length = p.k * p.forsPartLen := by
    rw [length_flatten_map _ (16 + pathLen (sched p.a p.fq)) _ (fun f hf' => by
      rw [List.length_append, (hf f hf').1, (hf f hf').2]), hk, Nat.mul_comm, Params.forsPartLen]
  cases s with
  | mk r ctr fors lys =>
    simp only [SigParts.bytes, parse] at hr hc hk hf hd hL hF ⊢
    generalize hFd : (fors.map fun f => f.sk ++ f.path).flatten = F at hF ⊢
    generalize hLd : (lys.map fun L => L.ctr ++ L.chains ++ L.path).flatten = Lf
    have hX : r ++ ctr ++ F ++ Lf = r ++ (ctr ++ (F ++ Lf)) := by simp only [List.append_assoc]
    have d20 : (r ++ (ctr ++ (F ++ Lf))).drop 20 = F ++ Lf := by
      rw [show (20 : Nat) = r.length + ctr.length by rw [hr, hc], ← List.drop_drop, List.drop_left' rfl,
        List.drop_left' rfl]
    have dL : (r ++ (ctr ++ (F ++ Lf))).drop (20 + p.k * p.forsPartLen) = Lf := by
      rw [show 20 + p.k * p.forsPartLen = r.length + ctr.length + F.length by rw [hr, hc, hF], ← List.drop_drop,
        ← List.drop_drop, List.drop_left' rfl, List.drop_left' rfl, List.drop_left' rfl]
    rw [hX, List.take_left' hr, slice, List.drop_left' hr, List.take_left' hc, d20, dL, ← hk, ← hFd,
      parseFors_flatten _ fors _ hf, ← hLd, ← List.append_nil ((lys.map fun L => L.ctr ++ L.chains ++ L.path).flatten),
      parseLayers_flatten p p.trees lys [] hd hL]

/-! ## Hash count -/

/-- Hash calls of the layers `ts` of an accepting verification: below the top layer, the top level of a
tree is not hashed. -/
def layersCalls (p : Params) : List (Nat × Nat) → Nat
  | [] => 0
  | [(h, q)] => p.T + 2 + (sched h q).length
  | (h, q) :: u :: us => p.T + 2 + (sched (h - 1) q).length + layersCalls p (u :: us)

theorem layersCalls_eq (p : Params) : ∀ (ts : List (Nat × Nat)), ts ≠ [] → treesOK ts = true →
    layersCalls p ts + (ts.length - 1) = (ts.map fun t => p.T + 2 + t.1 - t.2).sum
  | [], h, _ => absurd rfl h
  | [(h, q)], _, hok => by
    simp only [treesOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [layersCalls, sched_length h q hok.2, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega
  | (h, q) :: u :: us, _, hok => by
    obtain ⟨hq, hrest⟩ := treesOK_cons hok
    have ih := layersCalls_eq p (u :: us) (by simp) hrest
    simp only [layersCalls, List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [sched_length _ _ (by omega)]
    omega

variable [HashModel]

@[simp] theorem boundSeedT_val (p : Params) (seed : Bytes) : (boundSeedT p seed).val = boundSeed p seed := rfl

@[simp] theorem boundSeedT_log (p : Params) (seed : Bytes) : (boundSeedT p seed).log = [bindInput p seed] := rfl

theorem boundSeed_length (p : Params) (seed : Bytes) : (boundSeed p seed).length = 16 := th_length ..

/-- A signature whose length is not `size` is rejected, without a hash evaluation. -/
theorem verify_wrong_length {p : Params} {pk ctx msg sig : Bytes} (h : sig.length ≠ p.sigLen) :
    verify p pk ctx msg sig = false ∧ (verifyT p pk ctx msg sig).log = [] := by
  unfold verify verifyT
  rw [ite_eq_right (fun hc => h hc.2.2.2)]
  exact ⟨rfl, rfl⟩

theorem chainEnds_log_length (p : Params) (seed : Bytes) (j g : Nat) :
    ∀ (cs : List Nat) (vals : Bytes) (i : Nat), (chainEnds p seed j g cs vals i).log.length = steps p cs
  | [], _, _ => by simp [chainEnds, steps]
  | c :: cs, vals, i => by
    simp only [chainEnds, Traced.log_bind, Traced.log_pure, List.length_append, chain_log_length,
      chainEnds_log_length p seed j g cs, List.length_nil, steps, List.map_cons, List.sum_cons]
    omega

theorem wotsPkFromSig_log_length {p : Params} {seed : Bytes} {j g : Nat} {node ctr vals pk : Bytes}
    (h : (wotsPkFromSig p seed j g node ctr vals).val = some pk) :
    (wotsPkFromSig p seed j g node ctr vals).log.length = p.T + 2 := by
  unfold wotsPkFromSig at h ⊢
  simp only [Traced.val_bind, Traced.log_bind] at h ⊢
  split at h
  · simp at h
  · rename_i cs hd
    simp only [Traced.log_bind, Traced.log_pure, th_log, List.length_append, chainEnds_log_length,
      digits_steps hd, hash, List.length_cons, List.length_nil]
    omega

theorem layers_log_length (p : Params) (seed : Bytes) (idx : Nat) :
    ∀ (j s : Nat) (ts : List (Nat × Nat)) (Ls : List LayerPart) (P top : Bytes),
      (layers p seed idx j s ts Ls P).val = some top →
      (layers p seed idx j s ts Ls P).log.length = layersCalls p ts
  | _, _, [], _, _, _, h => by simp [layers] at h
  | _, _, _ :: _, [], _, _, h => by simp [layers] at h
  | j, s, (hj, qj) :: ts, L :: Ls, P, top, h => by
    unfold layers at h ⊢
    simp only [Traced.val_bind, Traced.log_bind] at h ⊢
    split at h
    · simp at h
    · rename_i pk hpk
      cases ts with
      | nil =>
        simp only [Traced.log_bind, Traced.log_pure, List.length_append, wotsPkFromSig_log_length hpk,
          climb_log_length, List.length_nil, layersCalls]
        omega
      | cons u us =>
        simp only [Traced.val_bind, Traced.log_bind] at h ⊢
        rw [List.length_append, List.length_append, wotsPkFromSig_log_length hpk, climbTop_log, climb_log_length,
          layers_log_length p seed idx _ _ (u :: us) Ls _ top h, layersCalls]
        omega

/-- An accepting verification evaluates the hash exactly `hash_calls` times. -/
theorem verify_hashCalls {p : Params} {pk ctx msg sig : Bytes} (h : verify p pk ctx msg sig = true) :
    (verifyT p pk ctx msg sig).log.length = p.hashCalls := by
  unfold verify verifyT at h
  unfold verifyT
  split at h
  · rename_i hc
    have hv := (Params.valid_iff p).mp hc.1
    rw [ite_eq_left hc]
    simp only [Traced.val_bind, Traced.log_bind, boundSeedT_val, boundSeedT_log] at h ⊢
    split at h
    · rename_i hz
      rw [ite_eq_left hz]
      simp only [Traced.val_bind, Traced.log_bind, Traced.val_pure, Traced.log_pure, decide_eq_true_eq] at h ⊢
      have hL := layers_log_length p _ _ _ _ _ _ _ _ h
      have hne : p.trees ≠ [] := fun e => by have := hv.d_pos; rw [← hv.trees_length, e] at this; simp at this
      have hE := layersCalls_eq p p.trees hne hv.trees_ok
      rw [hv.trees_length] at hE
      have hfq := hv.fq_lt
      simp only [List.length_append, hash_log, List.length_cons, List.length_nil]
      rw [hL, forsTops_log_length]
      simp only [parse, parseFors_length, sched_length _ _ (by omega : 2 * p.fq ≤ p.a - 1), Params.hashCalls]
      have := hv.d_pos
      rw [← hE]
      have : p.k * (1 + (p.a - 1 - p.fq)) = p.k * (p.a - p.fq) := by congr 1; omega
      omega
    · simp at h
  · simp at h

end BSlhDsa128
