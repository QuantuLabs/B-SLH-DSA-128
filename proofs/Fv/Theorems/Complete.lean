import Fv.Theorems.Parse
import Fv.Theorems.Sets
import Fv.Spec.Sign

/-! # Completeness

For every hash interpretation, the model signer's signatures are accepted when its randomizer and message
counter meet the zero-bits condition and its WOTS+C counters give accepted digests. -/

namespace Fv

variable [HashModel]

section Lemmas

variable (p : Params) (seed skSeed : Bytes)

theorem chain_val_length (j g i : Nat) : ∀ (x : Bytes) (start s : Nat), x.length = 16 →
    (chain seed j g i x start s).val.length = 16
  | _, _, 0, h => h
  | x, start, s + 1, _ => by
    rw [chain, Traced.val_bind]
    exact chain_val_length j g i _ _ _ (th_length ..)

theorem wotsSecret_length (j g i : Nat) : (wotsSecret seed skSeed j g i).length = 16 := th_length ..

theorem wotsPublic_length (j g : Nat) : (wotsPublic p seed skSeed j g).val.length = 16 := by
  rw [wotsPublic, Traced.val_bind]
  exact th_length ..

theorem wotsSigValues_length (j g : Nat) : ∀ (cs : List Nat) (i : Nat),
    (wotsSigValues seed skSeed j g cs i).length = 16 * cs.length
  | [], _ => rfl
  | c :: cs, i => by
    rw [wotsSigValues, List.length_append, chain_val_length seed j g i _ 0 c (wotsSecret_length ..),
      wotsSigValues_length j g cs (i + 1), List.length_cons]
    omega

/-- The verifier's chain ends from the signer's chain values are the ends of the full chains. -/
theorem chainEnds_sign (j g : Nat) : ∀ (cs : List Nat) (i : Nat), (∀ c ∈ cs, c ≤ p.w - 1) →
    (chainEnds p seed j g cs (wotsSigValues seed skSeed j g cs i) i).val =
      (List.range' i cs.length).map fun i' => (chain seed j g i' (wotsSecret seed skSeed j g i') 0 (p.w - 1)).val
  | [], _, _ => rfl
  | c :: cs, i, h => by
    have hc := h c (List.mem_cons_self ..)
    have hl := chain_val_length seed j g i (wotsSecret seed skSeed j g i) 0 c (wotsSecret_length ..)
    simp only [chainEnds, wotsSigValues, Traced.val_bind, Traced.val_pure, List.length_cons, List.range'_succ,
      List.map_cons]
    rw [List.take_left' hl, List.drop_left' hl,
      chainEnds_sign j g cs (i + 1) (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    congr 1
    have := congrArg Traced.val (chain_add seed j g i (wotsSecret seed skSeed j g i) 0 c (p.w - 1 - c))
    rw [Traced.val_bind, Nat.zero_add, Nat.add_sub_of_le hc] at this
    exact this.symm

/-- WOTS+C completeness: the signer's chain values under an accepted digest give its public key. -/
theorem wotsPkFromSig_sign {j g : Nat} {P c : Bytes} {cs : List Nat}
    (hcs : digits p (hash (wotsDigestInput seed j g P c)).val = some cs) :
    (wotsPkFromSig p seed j g P c (wotsSigValues seed skSeed j g cs 0)).val =
      some (wotsPublic p seed skSeed j g).val := by
  simp only [wotsPkFromSig, Traced.val_bind, hcs, Traced.val_pure]
  rw [chainEnds_sign p seed skSeed j g cs 0 (fun x hx => by have := digits_lt hcs x hx; omega),
    digits_length hcs]
  simp only [wotsPublic, Traced.val_bind, Traced.forList_val, List.range_eq_range']

theorem forsLeaf_length (g0 m : Nat) : (forsLeaf seed skSeed g0 m).val.length = 16 := th_length ..

theorem treeRoot_length (j tr hj qj : Nat) : (treeRoot p seed skSeed j tr hj qj).length = 16 :=
  treeNode_length seed _ (fun _ => wotsPublic_length p seed skSeed j _) _ _

end Lemmas

/-- FORS completeness: the tops recomputed from the signer's FORS parts are the children of the roots of its
trees. -/
theorem forsTops_sign {p : Params} (hv : p.Valid) (seed skSeed : Bytes) (g0 : Nat) (dg : Bytes) :
    ∀ (n i : Nat), (forsTops p seed g0 dg i (signFors p seed skSeed g0 dg i n)).val =
      (List.range' i n).map (forsTop p seed skSeed g0)
  | 0, _ => rfl
  | n + 1, i => by
    have hfq := hv.fq_lt
    simp only [signFors, forsTops, Traced.val_bind, Traced.val_pure, List.range'_succ, List.map_cons]
    rw [forsTops_sign hv seed skSeed g0 dg n (i + 1)]
    congr 1
    have h := climbTop_authPath seed (forsAdrs g0) (forsLeaf_length seed skSeed g0) (sched (p.a - 1) p.fq)
      (i * 2 ^ p.a + forsIndex p dg i)
    rw [← sched_top _ _ hfq, sched_sum _ _ (by omega)] at h
    have hi : (i * 2 ^ p.a + forsIndex p dg i) / 2 ^ (p.a - 1) / 2 = i := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ, show (p.a - 1).succ = p.a by omega, Nat.mul_comm,
        Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (forsIndex_lt p dg i), Nat.add_zero]
    rw [hi] at h
    exact h

theorem forsMsg_sign {p : Params} (hv : p.Valid) (seed skSeed : Bytes) (g0 : Nat) (dg : Bytes) :
    (forsTops p seed g0 dg 0 (signFors p seed skSeed g0 dg 0 p.k)).val.flatten = forsMsg p seed skSeed g0 := by
  rw [forsTops_sign hv, forsMsg, List.range_eq_range']

/-- Leaf `g mod 2^hj` of tree `g >> hj` is the public key of WOTS key `g`. -/
theorem wotsLeaf_mod {p : Params} (seed skSeed : Bytes) (j g hj : Nat) :
    (wotsPublic p seed skSeed j g).val = (wotsLeaf p seed skSeed j (g / 2 ^ hj) hj (g % 2 ^ hj)).val := by
  rw [wotsLeaf, Nat.div_add_mod']

/-- Hypertree completeness at the top layer: from the WOTS public key of key `g`, the signer's path
climbs to the root of its tree. -/
theorem climb_sign {p : Params} (seed skSeed : Bytes) (j g hj qj : Nat) (hq : 2 * qj ≤ hj) :
    (climb seed (treeAdrs j (g / 2 ^ hj)) (sched hj qj) 0 (g % 2 ^ hj) (wotsPublic p seed skSeed j g).val
        (authPath seed (treeAdrs j (g / 2 ^ hj)) (wotsLeaf p seed skSeed j (g / 2 ^ hj) hj) (sched hj qj) []
          (g % 2 ^ hj))).val =
      treeRoot p seed skSeed j (g / 2 ^ hj) hj qj := by
  rw [wotsLeaf_mod seed skSeed j g hj, climb_authPath seed _ (leaf := wotsLeaf p seed skSeed j (g / 2 ^ hj) hj)
    (fun _ => wotsPublic_length p seed skSeed j _), treeRoot, sched_sum _ _ hq,
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos hj))]

/-- Hypertree completeness below the top layer: from the WOTS public key of key `g`, the signer's path gives
the two children of the root of its tree. -/
theorem climbTop_sign {p : Params} (seed skSeed : Bytes) (j g hj qj : Nat) (hq : 2 * qj + 1 ≤ hj) :
    (climbTop seed (treeAdrs j (g / 2 ^ hj)) (sched (hj - 1) qj) (g % 2 ^ hj) (wotsPublic p seed skSeed j g).val
        (authPath seed (treeAdrs j (g / 2 ^ hj)) (wotsLeaf p seed skSeed j (g / 2 ^ hj) hj) (sched hj qj) []
          (g % 2 ^ hj))).val =
      treeTop p seed skSeed j (g / 2 ^ hj) hj qj := by
  rw [wotsLeaf_mod seed skSeed j g hj, sched_top _ _ hq, climbTop_authPath seed _
    (leaf := wotsLeaf p seed skSeed j (g / 2 ^ hj) hj) (fun _ => wotsPublic_length p seed skSeed j _),
    sched_sum _ _ (by omega), treeTop]
  have : g % 2 ^ hj / 2 ^ (hj - 1) / 2 = 0 := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ, show (hj - 1).succ = hj by omega]
    exact Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos hj))
  rw [this]

/-- The root of the top tree reached through the layers `j, j+1, …` with trees `ts` from the signer's parts. -/
def honestRoot (p : Params) (seed skSeed : Bytes) (idx : Nat) : Nat → Nat → List (Nat × Nat) → Bytes
  | _, _, [] => []
  | j, s, [(h, q)] => treeRoot p seed skSeed j (idx / 2 ^ s / 2 ^ h) h q
  | j, s, (h, _) :: u :: us => honestRoot p seed skSeed idx (j + 1) (s + h) (u :: us)

theorem layers_sign {p : Params} (seed skSeed : Bytes) (wctr : Nat → Nat → Bytes → Bytes) (idx : Nat)
    (hdig : ∀ j g P, (digits p (hash (wotsDigestInput seed j g P (wctr j g P))).val).isSome) :
    ∀ (ts : List (Nat × Nat)) (j s : Nat) (P : Bytes), ts ≠ [] → treesOK ts = true →
      (layers p seed idx j s ts (signLayers p seed skSeed wctr idx j s ts P) P).val =
        some (honestRoot p seed skSeed idx j s ts)
  | [], _, _, _, h, _ => absurd rfl h
  | [(hj, qj)], j, s, P, _, hok => by
    simp only [treesOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp (hdig j (idx / 2 ^ s) P)
    simp only [signLayers, layers, Traced.val_bind, hcs, Option.getD_some, wotsPkFromSig_sign p seed skSeed hcs,
      Traced.val_pure, climb_sign seed skSeed j _ hj qj hok.2, honestRoot]
  | (hj, qj) :: u :: us, j, s, P, _, hok => by
    obtain ⟨hq, hrest⟩ := treesOK_cons hok
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp (hdig j (idx / 2 ^ s) P)
    simp only [signLayers, layers, Traced.val_bind, hcs, Option.getD_some, wotsPkFromSig_sign p seed skSeed hcs,
      climbTop_sign seed skSeed j _ hj qj hq, honestRoot]
    exact layers_sign seed skSeed wctr idx hdig (u :: us) (j + 1) (s + hj) _ (by simp) hrest

theorem honestRoot_last (p : Params) (seed skSeed : Bytes) (idx : Nat) : ∀ (ts : List (Nat × Nat)) (j s : Nat),
    ts ≠ [] → honestRoot p seed skSeed idx j s ts =
      treeRoot p seed skSeed (j + ts.length - 1) (idx / 2 ^ (s + (ts.map Prod.fst).sum))
        (ts.getLast?.getD (0, 0)).1 (ts.getLast?.getD (0, 0)).2
  | [], _, _, h => absurd rfl h
  | [(h, q)], j, s, _ => by
    simp [honestRoot, Nat.pow_add, Nat.div_div_eq_div_mul]
  | (h, q) :: u :: us, j, s, _ => by
    rw [honestRoot, honestRoot_last p seed skSeed idx (u :: us) (j + 1) (s + h) (by simp)]
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.getLast?_cons_cons]
    congr 2
    · omega
    · rw [Nat.add_assoc]

theorem signFors_length (p : Params) (seed skSeed : Bytes) (g0 : Nat) (dg : Bytes) :
    ∀ (n i : Nat), (signFors p seed skSeed g0 dg i n).length = n
  | 0, _ => rfl
  | n + 1, i => by simp [signFors, signFors_length p seed skSeed g0 dg n]

theorem signFors_wf (p : Params) (seed skSeed : Bytes) (g0 : Nat) (dg : Bytes) :
    ∀ (n i : Nat), ∀ f ∈ signFors p seed skSeed g0 dg i n,
      f.sk.length = 16 ∧ f.path.length = pathLen (sched p.a p.fq)
  | 0, _ => by simp [signFors]
  | n + 1, i => by
    simp only [signFors, List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨th_length .., authPath_length seed _ (forsLeaf_length seed skSeed g0) _ _ _⟩,
      signFors_wf p seed skSeed g0 dg n (i + 1)⟩

theorem signLayers_length (p : Params) (seed skSeed : Bytes) (wctr : Nat → Nat → Bytes → Bytes) (idx : Nat) :
    ∀ (ts : List (Nat × Nat)) (j s : Nat) (P : Bytes), (signLayers p seed skSeed wctr idx j s ts P).length = ts.length
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | _ :: t :: ts, j, s, P => by
    rw [signLayers, List.length_cons, List.length_cons]
    exact congrArg Nat.succ (signLayers_length p seed skSeed wctr idx (t :: ts) _ _ _)

theorem signLayers_wf (p : Params) (seed skSeed : Bytes) (wctr : Nat → Nat → Bytes → Bytes) (idx : Nat)
    (hwctr : ∀ j g P, (wctr j g P).length = 4)
    (hdig : ∀ j g P, (digits p (hash (wotsDigestInput seed j g P (wctr j g P))).val).isSome) :
    ∀ (ts : List (Nat × Nat)) (j s : Nat) (P : Bytes), ∀ L ∈ (signLayers p seed skSeed wctr idx j s ts P).zip ts,
      L.1.ctr.length = 4 ∧ L.1.chains.length = 16 * p.l ∧ L.1.path.length = pathLen (sched L.2.1 L.2.2)
  | [], _, _, _ => by simp [signLayers]
  | (hj, qj) :: ts, j, s, P => by
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp (hdig j (idx / 2 ^ s) P)
    simp only [signLayers, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, hcs, Option.getD_some]
    refine ⟨⟨hwctr .., by rw [wotsSigValues_length, digits_length hcs],
      authPath_length seed _ (fun m => wotsPublic_length p seed skSeed j _) _ _ _⟩, ?_⟩
    cases ts with
    | nil => simp
    | cons t ts => exact signLayers_wf p seed skSeed wctr idx hwctr hdig (t :: ts) (j + 1) (s + hj) _

/-- The honest value signed at layer `j` along the path of leaf `idx`: `P_0 = forsMsg`, and
`P_{j+1} = treeTop` of tree `g_{j+1}` at layer `j`. -/
def layerHonestP (p : Params) (seed' skSeed : Bytes) : Nat → Nat → Bytes
  | 0, g => forsMsg p seed' skSeed g
  | j + 1, g => treeTop p seed' skSeed j g (p.heights.getD j 0) (p.quats.getD j 0)

theorem layers_sign_honest {p : Params} (hv : p.Valid) (seed' skSeed : Bytes)
    (wctr : Nat → Nat → Bytes → Bytes) (idx : Nat)
    (hdig : ∀ j < p.d,
      let g := idx / 2 ^ (p.heights.take j).sum
      let P := layerHonestP p seed' skSeed j g
      (digits p (hash (wotsDigestInput seed' j g P (wctr j g P))).val).isSome) :
    (layers p seed' idx 0 0 p.trees
        (signLayers p seed' skSeed wctr idx 0 0 p.trees (forsMsg p seed' skSeed idx))
        (forsMsg p seed' skSeed idx)).val =
      some (honestRoot p seed' skSeed idx 0 0 p.trees) := by
  have hd_cases : p.d = 1 ∨ p.d = 2 := by have := hv.d_pos; have := hv.d_le; omega
  rcases hd_cases with hd1 | hd2
  · cases hh : p.heights with
    | nil => simp [Params.d, hh] at hd1
    | cons h0 hs =>
      cases hs with
      | cons _ _ => simp [Params.d, hh] at hd1
      | nil =>
        cases hq_eq : p.quats with
        | nil => have := hv.quats_length; rw [hq_eq, hd1] at this; simp at this
        | cons q0 qs_l =>
          cases qs_l with
          | cons _ _ => have := hv.quats_length; rw [hq_eq, hd1] at this; simp at this
          | nil =>
            have htrees : p.trees = [(h0, q0)] := by simp [Params.trees, hh, hq_eq]
            have hok := hv.trees_ok
            rw [htrees] at hok ⊢
            simp only [treesOK, Bool.and_eq_true, decide_eq_true_eq] at hok
            obtain ⟨cs0, hcs0⟩ := Option.isSome_iff_exists.mp (hdig 0 (by omega))
            simp only [List.take_zero, List.sum_nil, Nat.pow_zero, Nat.div_one, layerHonestP] at hcs0
            simp only [signLayers, layers, Nat.pow_zero, Nat.div_one, Traced.val_bind, hcs0, Option.getD_some,
              wotsPkFromSig_sign p seed' skSeed hcs0, Traced.val_pure, climb_sign seed' skSeed 0 _ h0 q0 hok.2,
              honestRoot]
  · cases hh : p.heights with
    | nil => simp [Params.d, hh] at hd2
    | cons h0 hs =>
      cases hs with
      | nil => simp [Params.d, hh] at hd2
      | cons h1 hs2 =>
        cases hs2 with
        | cons _ _ => simp [Params.d, hh] at hd2
        | nil =>
          cases hq_eq : p.quats with
          | nil => have := hv.quats_length; rw [hq_eq, hd2] at this; simp at this
          | cons q0 qs1 =>
            cases qs1 with
            | nil => have := hv.quats_length; rw [hq_eq, hd2] at this; simp at this
            | cons q1 qs2 =>
              cases qs2 with
              | cons _ _ => have := hv.quats_length; rw [hq_eq, hd2] at this; simp at this
              | nil =>
                have htrees : p.trees = [(h0, q0), (h1, q1)] := by simp [Params.trees, hh, hq_eq]
                have hok := hv.trees_ok
                rw [htrees] at hok ⊢
                obtain ⟨hq0, hok1⟩ := treesOK_cons hok
                simp only [treesOK, Bool.and_eq_true, decide_eq_true_eq] at hok1
                obtain ⟨cs0, hcs0⟩ := Option.isSome_iff_exists.mp (hdig 0 (by omega))
                simp only [List.take_zero, List.sum_nil, Nat.pow_zero, Nat.div_one, layerHonestP] at hcs0
                obtain ⟨cs1, hcs1⟩ := Option.isSome_iff_exists.mp (hdig 1 (by omega))
                simp only [hh, hq_eq, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil,
                  Nat.add_zero, layerHonestP, List.getD_cons_zero] at hcs1
                simp only [signLayers, layers, Nat.pow_zero, Nat.div_one, Nat.zero_add, Traced.val_bind, hcs0,
                  Option.getD_some, wotsPkFromSig_sign p seed' skSeed hcs0, climbTop_sign seed' skSeed 0 _ h0 q0 hq0,
                  hcs1, wotsPkFromSig_sign p seed' skSeed hcs1, Traced.val_pure,
                  climb_sign seed' skSeed 1 _ h1 q1 hok1.2, honestRoot]

theorem signLayers_wf_honest {p : Params} (hv : p.Valid) (seed' skSeed : Bytes)
    (wctr : Nat → Nat → Bytes → Bytes) (idx : Nat)
    (hwctr : ∀ j < p.d,
      let g := idx / 2 ^ (p.heights.take j).sum
      let P := layerHonestP p seed' skSeed j g
      (wctr j g P).length = 4)
    (hdig : ∀ j < p.d,
      let g := idx / 2 ^ (p.heights.take j).sum
      let P := layerHonestP p seed' skSeed j g
      (digits p (hash (wotsDigestInput seed' j g P (wctr j g P))).val).isSome) :
    ∀ L ∈ (signLayers p seed' skSeed wctr idx 0 0 p.trees (forsMsg p seed' skSeed idx)).zip p.trees,
      L.1.ctr.length = 4 ∧ L.1.chains.length = 16 * p.l ∧ L.1.path.length = pathLen (sched L.2.1 L.2.2) := by
  have hd_cases : p.d = 1 ∨ p.d = 2 := by have := hv.d_pos; have := hv.d_le; omega
  rcases hd_cases with hd1 | hd2
  · cases hh : p.heights with
    | nil => simp [Params.d, hh] at hd1
    | cons h0 hs =>
      cases hs with
      | cons _ _ => simp [Params.d, hh] at hd1
      | nil =>
        cases hq_eq : p.quats with
        | nil => have := hv.quats_length; rw [hq_eq, hd1] at this; simp at this
        | cons q0 qs_l =>
          cases qs_l with
          | cons _ _ => have := hv.quats_length; rw [hq_eq, hd1] at this; simp at this
          | nil =>
            have htrees : p.trees = [(h0, q0)] := by simp [Params.trees, hh, hq_eq]
            rw [htrees]
            obtain ⟨cs0, hcs0⟩ := Option.isSome_iff_exists.mp (hdig 0 (by omega))
            have hw0 := hwctr 0 (by omega)
            simp only [List.take_zero, List.sum_nil, Nat.pow_zero, Nat.div_one, layerHonestP] at hcs0 hw0
            simp only [signLayers, Nat.pow_zero, Nat.div_one, List.zip_cons_cons, List.zip_nil_right,
              List.mem_singleton, hcs0, Option.getD_some]
            rintro L rfl
            exact ⟨hw0, by rw [wotsSigValues_length, digits_length hcs0],
              authPath_length seed' _ (fun _ => wotsPublic_length p seed' skSeed 0 _) _ _ _⟩
  · cases hh : p.heights with
    | nil => simp [Params.d, hh] at hd2
    | cons h0 hs =>
      cases hs with
      | nil => simp [Params.d, hh] at hd2
      | cons h1 hs2 =>
        cases hs2 with
        | cons _ _ => simp [Params.d, hh] at hd2
        | nil =>
          cases hq_eq : p.quats with
          | nil => have := hv.quats_length; rw [hq_eq, hd2] at this; simp at this
          | cons q0 qs1 =>
            cases qs1 with
            | nil => have := hv.quats_length; rw [hq_eq, hd2] at this; simp at this
            | cons q1 qs2 =>
              cases qs2 with
              | cons _ _ => have := hv.quats_length; rw [hq_eq, hd2] at this; simp at this
              | nil =>
                have htrees : p.trees = [(h0, q0), (h1, q1)] := by simp [Params.trees, hh, hq_eq]
                rw [htrees]
                obtain ⟨cs0, hcs0⟩ := Option.isSome_iff_exists.mp (hdig 0 (by omega))
                have hw0 := hwctr 0 (by omega)
                simp only [List.take_zero, List.sum_nil, Nat.pow_zero, Nat.div_one, layerHonestP] at hcs0 hw0
                obtain ⟨cs1, hcs1⟩ := Option.isSome_iff_exists.mp (hdig 1 (by omega))
                have hw1 := hwctr 1 (by omega)
                simp only [hh, hq_eq, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil,
                  Nat.add_zero, layerHonestP, List.getD_cons_zero] at hcs1 hw1
                simp only [signLayers, Nat.pow_zero, Nat.div_one, Nat.zero_add, List.zip_cons_cons,
                  List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, hcs0, hcs1, Option.getD_some]
                rintro L (rfl | rfl)
                · exact ⟨hw0, by rw [wotsSigValues_length, digits_length hcs0],
                    authPath_length seed' _ (fun _ => wotsPublic_length p seed' skSeed 0 _) _ _ _⟩
                · exact ⟨hw1, by rw [wotsSigValues_length, digits_length hcs1],
                    authPath_length seed' _ (fun _ => wotsPublic_length p seed' skSeed 1 _) _ _ _⟩

/-- Completeness (honest-`P` form): requires the WOTS+C counter length and digest acceptance only at the
honest signed value `P_j` of the `d` WOTS keys actually used by the signature. -/
theorem sign_complete_honest {p : Params} (hp : p.valid = true) {seed skSeed R ctr ctx msg : Bytes}
    {wctr : Nat → Nat → Bytes → Bytes} (hseed : seed.length = 16) (hR : R.length = 16) (hc : ctr.length = 4)
    (hctx : ctx.length ≤ 255)
    (hzero : zeroOK p (hash (msgInput (boundSeed p seed) (pkRoot p seed skSeed) R ctx msg ctr)).val = true)
    (hwctr : ∀ j < p.d,
      let seed' := boundSeed p seed
      let idx := leafIndex p (hash (msgInput seed' (pkRoot p seed skSeed) R ctx msg ctr)).val
      let g := idx / 2 ^ (p.heights.take j).sum
      let P := layerHonestP p seed' skSeed j g
      (wctr j g P).length = 4)
    (hdig : ∀ j < p.d,
      let seed' := boundSeed p seed
      let idx := leafIndex p (hash (msgInput seed' (pkRoot p seed skSeed) R ctx msg ctr)).val
      let g := idx / 2 ^ (p.heights.take j).sum
      let P := layerHonestP p seed' skSeed j g
      (digits p (hash (wotsDigestInput seed' j g P (wctr j g P))).val).isSome) :
    verify p (seed ++ pkRoot p seed skSeed) ctx msg (sign p seed skSeed R ctr wctr ctx msg).bytes = true := by
  have hv := (Params.valid_iff p).mp hp
  let seed' := boundSeed p seed
  have hwf : (sign p seed skSeed R ctr wctr ctx msg).WellFormed p :=
    ⟨hR, hc, signFors_length .., signFors_wf p seed' skSeed _ _ p.k 0, signLayers_length ..,
      signLayers_wf_honest hv seed' skSeed wctr _ hwctr hdig⟩
  have hroot : (pkRoot p seed skSeed).length = 16 := treeRoot_length ..
  have hpk : (seed ++ pkRoot p seed skSeed).length = 32 := by rw [List.length_append, hseed, hroot]
  have hne : p.trees ≠ [] := fun e => by have := hv.d_pos; rw [← hv.trees_length, e] at this; simp at this
  have hidx : ∀ dg, leafIndex p dg / 2 ^ (0 + (p.trees.map Prod.fst).sum) = 0 := fun dg => by
    rw [Nat.zero_add, p.trees_map_fst hv.quats_length]
    exact Nat.div_eq_of_lt (leafIndex_lt p dg)
  unfold verify verifyT
  rw [ite_eq_left ⟨hp, hpk, hctx, SigParts.bytes_length hwf⟩, parse_of_wellFormed hwf, List.take_left' hseed,
    List.drop_left' hseed]
  simp only [sign, Traced.val_bind, boundSeedT_val, hzero, ↓reduceIte, Traced.val_pure, forsMsg_sign hv,
    layers_sign_honest hv (boundSeed p seed) skSeed wctr _ hdig,
    honestRoot_last p (boundSeed p seed) skSeed _ _ 0 0 hne, hidx, decide_eq_true_eq]
  rw [Nat.zero_add, hv.trees_length]
  rfl

/-- Completeness: for every hash interpretation, valid parameters, `PK.seed` of 16 bytes, a randomizer of
16 bytes and a 4-byte message counter whose message digest (under `PK.seed′ = boundSeed p seed`) has its
`z` bits at zero, a context of at most 255 bytes, and 4-byte WOTS+C counters that give an accepted digest
for every key and signed value, the model signer's signature is accepted under `PK.seed ∥ PK.root`. -/
theorem sign_complete {p : Params} (hp : p.valid = true) {seed skSeed R ctr ctx msg : Bytes}
    {wctr : Nat → Nat → Bytes → Bytes} (hseed : seed.length = 16) (hR : R.length = 16) (hc : ctr.length = 4)
    (hctx : ctx.length ≤ 255) (hwctr : ∀ j g P, (wctr j g P).length = 4)
    (hzero : zeroOK p (hash (msgInput (boundSeed p seed) (pkRoot p seed skSeed) R ctx msg ctr)).val = true)
    (hdig : ∀ j g P, (digits p (hash (wotsDigestInput (boundSeed p seed) j g P (wctr j g P))).val).isSome) :
    verify p (seed ++ pkRoot p seed skSeed) ctx msg (sign p seed skSeed R ctr wctr ctx msg).bytes = true :=
  sign_complete_honest hp hseed hR hc hctx hzero (fun _ _ => hwctr ..) (fun _ _ => hdig ..)

end Fv
