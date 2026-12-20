import BSlhDsa128.Theorems.Complete

/-! # The WOTS+C forgery step

A WOTS+C signature that the verifier accepts under the public key of an honest WOTS key, compared with the
positions `pub` the honest signer published on each chain: either every digit of the forgery is at least the
published position, or the forgery contains, below the published position, the honest chain value (a value
the signer never published), or the forgery's and the key's computations contain two distinct inputs with
the same truncated hash. With the digits of an honest signature as published positions, the first case is
equality of the two digit vectors; for a key the signer never used, it is impossible. -/

namespace BSlhDsa128

theorem steps_eq_zero (p : Params) : ∀ cs : List Nat, (∀ c ∈ cs, p.w - 1 ≤ c) → steps p cs = 0
  | [], _ => rfl
  | c :: cs, h => by
    have := h c (List.mem_cons_self ..)
    have ih := steps_eq_zero p cs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [steps, List.map_cons, List.sum_cons] at ih ⊢
    omega

variable [HashModel]

/-- Two lists of hash inputs hold two distinct inputs with the same truncated hash. -/
def CollideAnywhere (xs ys : List Bytes) : Prop := ∃ x ∈ xs, ∃ y ∈ ys, Collision x y

theorem chainEnds_getElem? (p : Params) (seed : Bytes) (j g : Nat) :
    ∀ (cs : List Nat) (vals : Bytes) (i t c : Nat), cs[t]? = some c →
      (chainEnds p seed j g cs vals i).val[t]? =
        some (chain seed j g (i + t) (slice vals (16 * t) 16) c (p.w - 1 - c)).val
  | [], _, _, _, _, h => by simp at h
  | c' :: cs, vals, i, 0, c, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [chainEnds, slice]
  | c' :: cs, vals, i, t + 1, c, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [chainEnds, Traced.val_bind, Traced.val_pure, List.getElem?_cons_succ]
    rw [chainEnds_getElem? p seed j g cs _ (i + 1) t c h, slice, slice, List.drop_drop,
      show 16 + 16 * t = 16 * (t + 1) by omega, show i + 1 + t = i + (t + 1) by omega]

theorem chainEnds_log_mem (p : Params) (seed : Bytes) (j g : Nat) :
    ∀ (cs : List Nat) (vals : Bytes) (i t c : Nat), cs[t]? = some c →
      ∀ x ∈ (chain seed j g (i + t) (slice vals (16 * t) 16) c (p.w - 1 - c)).log,
        x ∈ (chainEnds p seed j g cs vals i).log
  | [], _, _, _, _, h => by simp at h
  | c' :: cs, vals, i, 0, c, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    intro x hx
    simp only [chainEnds, Traced.log_bind, Traced.log_pure, List.append_nil]
    exact List.mem_append_left _ (by simpa [slice] using hx)
  | c' :: cs, vals, i, t + 1, c, h => by
    simp only [List.getElem?_cons_succ] at h
    intro x hx
    simp only [chainEnds, Traced.log_bind, Traced.log_pure, List.append_nil]
    refine List.mem_append_right _ (chainEnds_log_mem p seed j g cs _ (i + 1) t c h x ?_)
    have e1 : i + 1 + t = i + (t + 1) := by omega
    have e2 : slice (vals.drop 16) (16 * t) 16 = slice vals (16 * (t + 1)) 16 := by
      rw [slice, slice, List.drop_drop, show 16 + 16 * t = 16 * (t + 1) by omega]
    rw [e1, e2]
    exact hx

theorem chainEnds_length16 (p : Params) (seed : Bytes) (j g : Nat) :
    ∀ (cs : List Nat) (vals : Bytes) (i : Nat), 16 * cs.length ≤ vals.length →
      ∀ e ∈ (chainEnds p seed j g cs vals i).val, e.length = 16
  | [], _, _, _ => by simp [chainEnds]
  | c :: cs, vals, i, hl => by
    simp only [List.length_cons] at hl
    simp only [chainEnds, Traced.val_bind, Traced.val_pure, List.mem_cons]
    rintro e (rfl | he)
    · exact chain_val_length seed j g i _ c _ (by simp only [List.length_take]; omega)
    · exact chainEnds_length16 p seed j g cs _ (i + 1) (by simp only [List.length_drop]; omega) e he

/-- The WOTS+C forgery step, against published positions `pub` (one per chain). -/
theorem wots_forgery (p : Params) (seed skSeed : Bytes) (j g : Nat) (pub : List Nat) (hpub : pub.length = p.l)
    {node ctr vals : Bytes} {cs : List Nat} (hcs : digits p (hash (wotsDigestInput seed j g node ctr)).val = some cs)
    (hvals : vals.length = 16 * p.l)
    (h : (wotsPkFromSig p seed j g node ctr vals).val = some (wotsPublic p seed skSeed j g).val) :
    Dominated pub cs ∨
    (∃ t c q : Nat, cs[t]? = some c ∧ pub[t]? = some q ∧ c < q ∧
      slice vals (16 * t) 16 = (chain seed j g t (wotsSecret seed skSeed j g t) 0 c).val) ∨
    CollideAnywhere (wotsPkFromSig p seed j g node ctr vals).log (wotsPublic p seed skSeed j g).log := by
  have hl := digits_length hcs
  have hlt := digits_lt hcs
  let E := (List.range p.l).map fun i => (chain seed j g i (wotsSecret seed skSeed j g i) 0 (p.w - 1)).val
  have hv : (wotsPkFromSig p seed j g node ctr vals).val =
      some (trunc (tweakInput seed (.wotsPk j g) (chainEnds p seed j g cs vals 0).val.flatten)) := by
    simp only [wotsPkFromSig, Traced.val_bind, hcs, Traced.val_pure, th_val]
  have hlog : (wotsPkFromSig p seed j g node ctr vals).log =
      [wotsDigestInput seed j g node ctr] ++ ((chainEnds p seed j g cs vals 0).log ++
        [tweakInput seed (.wotsPk j g) (chainEnds p seed j g cs vals 0).val.flatten]) := by
    simp only [wotsPkFromSig, Traced.log_bind, hcs, Traced.log_pure, th_log, hash_log, List.append_nil]
  have hpv : (wotsPublic p seed skSeed j g).val = trunc (tweakInput seed (.wotsPk j g) E.flatten) := by
    simp only [wotsPublic, Traced.val_bind, Traced.forList_val, th_val, E]
  have hplog : (wotsPublic p seed skSeed j g).log =
      ((List.range p.l).map fun i => (chain seed j g i (wotsSecret seed skSeed j g i) 0 (p.w - 1)).log).flatten ++
        [tweakInput seed (.wotsPk j g) E.flatten] := by
    simp only [wotsPublic, Traced.log_bind, Traced.forList_log, Traced.forList_val, th_log, E]
  rw [hv, hpv, Option.some.injEq] at h
  by_cases hin : (chainEnds p seed j g cs vals 0).val.flatten = E.flatten
  · have hends : (chainEnds p seed j g cs vals 0).val = E := by
      refine flatten_inj_16 (chainEnds_length16 p seed j g cs vals 0 (by rw [hl, hvals]; exact Nat.le_refl _))
        ?_ hin
      simp only [E, List.mem_map, List.mem_range]
      rintro e ⟨i, -, rfl⟩
      exact chain_val_length seed j g i _ 0 _ (wotsSecret_length ..)
    by_cases hdom : ∃ t c q : Nat, cs[t]? = some c ∧ pub[t]? = some q ∧ c < q
    · obtain ⟨t, c, q, hct, hqt, hcq⟩ := hdom
      have htl : t < p.l := by
        obtain ⟨ht, -⟩ := List.getElem_of_getElem? hct
        omega
      have hcw : c ≤ p.w - 1 := by
        have := hlt c (List.mem_of_getElem? hct)
        omega
      have hf := chainEnds_getElem? p seed j g cs vals 0 t c hct
      rw [hends, Nat.zero_add] at hf
      have hE : E[t]? = some (chain seed j g t (wotsSecret seed skSeed j g t) 0 (p.w - 1)).val := by
        simp only [E, List.getElem?_map, List.getElem?_range htl, Option.map_some]
      rw [hE, Option.some.injEq] at hf
      have hsplit := chain_add seed j g t (wotsSecret seed skSeed j g t) 0 c (p.w - 1 - c)
      rw [Nat.add_sub_of_le hcw, Nat.zero_add] at hsplit
      by_cases hval : slice vals (16 * t) 16 = (chain seed j g t (wotsSecret seed skSeed j g t) 0 c).val
      · exact Or.inr (Or.inl ⟨t, c, q, hct, hqt, hcq, hval⟩)
      · refine Or.inr (Or.inr ?_)
        have hend : (chain seed j g t (slice vals (16 * t) 16) c (p.w - 1 - c)).val =
            (chain seed j g t (chain seed j g t (wotsSecret seed skSeed j g t) 0 c).val c (p.w - 1 - c)).val := by
          rw [← hf, hsplit, Traced.val_bind]
        obtain ⟨x, y, hm, hc⟩ := chain_binding seed j g t _ _ c (p.w - 1 - c) hval hend
        have ⟨hx, hy⟩ := List.of_mem_zip hm
        refine ⟨x, ?_, y, ?_, hc⟩
        · rw [hlog]
          exact List.mem_append_right _ (List.mem_append_left _
            (chainEnds_log_mem p seed j g cs vals 0 t c hct x (by rw [Nat.zero_add]; exact hx)))
        · rw [hplog]
          refine List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨t, List.mem_range.mpr htl, rfl⟩, ?_⟩)
          rw [hsplit, Traced.log_bind]
          exact List.mem_append_right _ hy
    · refine Or.inl ⟨by rw [hpub, hl], fun i hx hy => Nat.le_of_not_lt fun hlt' => hdom ⟨i, _, _, ?_, ?_, hlt'⟩⟩
      · exact List.getElem?_eq_getElem hy
      · exact List.getElem?_eq_getElem hx
  · exact Or.inr (Or.inr ⟨_, by rw [hlog]; simp, _, by rw [hplog]; simp, fun e => hin (tweakInput_inj e), h⟩)

/-- A WOTS+C signature accepted under the public key of a key that the signer used once, with digits `cs₀`:
either it has the same digits, or it contains an honest chain value below the position the signer
published on that chain, or the two computations contain a collision. -/
theorem wots_forgery_signed (p : Params) (seed skSeed : Bytes) (j g : Nat) {node₀ ctr₀ node ctr vals : Bytes}
    {cs₀ cs : List Nat} (hcs₀ : digits p (hash (wotsDigestInput seed j g node₀ ctr₀)).val = some cs₀)
    (hcs : digits p (hash (wotsDigestInput seed j g node ctr)).val = some cs) (hvals : vals.length = 16 * p.l)
    (h : (wotsPkFromSig p seed j g node ctr vals).val = some (wotsPublic p seed skSeed j g).val) :
    cs = cs₀ ∨
    (∃ t c q : Nat, cs[t]? = some c ∧ cs₀[t]? = some q ∧ c < q ∧
      slice vals (16 * t) 16 = (chain seed j g t (wotsSecret seed skSeed j g t) 0 c).val) ∨
    CollideAnywhere (wotsPkFromSig p seed j g node ctr vals).log (wotsPublic p seed skSeed j g).log := by
  rcases wots_forgery p seed skSeed j g cs₀ (digits_length hcs₀) hcs hvals h with hd | hr | hc
  · exact Or.inl (digits_dominance hcs₀ hcs hd).symm
  · exact Or.inr (Or.inl hr)
  · exact Or.inr (Or.inr hc)

/-- A WOTS+C signature accepted under the public key of a key that the signer never used (only the chain
ends are public): it contains an honest chain value below the chain end, or the two computations contain
a collision. -/
theorem wots_forgery_unused {p : Params} (hv : p.Valid) (seed skSeed : Bytes) (j g : Nat) {node ctr vals : Bytes}
    {cs : List Nat} (hcs : digits p (hash (wotsDigestInput seed j g node ctr)).val = some cs)
    (hvals : vals.length = 16 * p.l)
    (h : (wotsPkFromSig p seed j g node ctr vals).val = some (wotsPublic p seed skSeed j g).val) :
    (∃ t c : Nat, cs[t]? = some c ∧ c < p.w - 1 ∧
      slice vals (16 * t) 16 = (chain seed j g t (wotsSecret seed skSeed j g t) 0 c).val) ∨
    CollideAnywhere (wotsPkFromSig p seed j g node ctr vals).log (wotsPublic p seed skSeed j g).log := by
  rcases wots_forgery p seed skSeed j g (List.replicate p.l (p.w - 1)) List.length_replicate hcs hvals h
    with hd | ⟨t, c, q, hct, hqt, hcq, hval⟩ | hc
  · exfalso
    have hall : ∀ c ∈ cs, p.w - 1 ≤ c := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have := hd.2 i (by rw [hd.1]; exact hi) hi
      simpa using this
    have := digits_steps hcs
    rw [steps_eq_zero p cs hall] at this
    exact absurd this (Nat.ne_of_lt hv.T_pos)
  · rw [List.getElem?_replicate] at hqt
    split at hqt
    · simp only [Option.some.injEq] at hqt
      exact Or.inl ⟨t, c, hct, hqt ▸ hcq, hval⟩
    · simp at hqt
  · exact Or.inr hc

end BSlhDsa128
