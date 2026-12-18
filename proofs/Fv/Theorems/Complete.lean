import Fv.Theorems.Parse
import Fv.Theorems.Sets
import Fv.Spec.Sign

/-! # Completeness (theorem group g)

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
  | _ :: ts, j, s, P => by simp [signLayers, signLayers_length p seed skSeed wctr idx ts]

theorem signLayers_wf (p : Params) (seed skSeed : Bytes) (wctr : Nat → Nat → Bytes → Bytes) (idx : Nat)
    (hwctr : ∀ j g P, (wctr j g P).length = 4)
    (hdig : ∀ j g P, (digits p (hash (wotsDigestInput seed j g P (wctr j g P))).val).isSome) :
    ∀ (ts : List (Nat × Nat)) (j s : Nat) (P : Bytes), ∀ L ∈ (signLayers p seed skSeed wctr idx j s ts P).zip ts,
      L.1.ctr.length = 4 ∧ L.1.chains.length = 16 * p.l ∧ L.1.path.length = pathLen (sched L.2.1 L.2.2)
  | [], _, _, _ => by simp [signLayers]
  | (hj, qj) :: ts, j, s, P => by
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp (hdig j (idx / 2 ^ s) P)
    simp only [signLayers, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, hcs, Option.getD_some]
    exact ⟨⟨hwctr .., by rw [wotsSigValues_length, digits_length hcs],
      authPath_length seed _ (fun m => wotsPublic_length p seed skSeed j _) _ _ _⟩,
      signLayers_wf p seed skSeed wctr idx hwctr hdig ts (j + 1) (s + hj) _⟩

/-- Completeness: for every hash interpretation, valid parameters, `PK.seed` of 16 bytes, a randomizer of
16 bytes and a 4-byte message counter whose message digest has its `z` bits at zero, a context of at most
255 bytes, and 4-byte WOTS+C counters that give an accepted digest for every key and signed value, the model
signer's signature is accepted under `PK.seed ∥ PK.root`. -/
theorem sign_complete {p : Params} (hp : p.valid = true) {seed skSeed R ctr ctx msg : Bytes}
    {wctr : Nat → Nat → Bytes → Bytes} (hseed : seed.length = 16) (hR : R.length = 16) (hc : ctr.length = 4)
    (hctx : ctx.length ≤ 255) (hwctr : ∀ j g P, (wctr j g P).length = 4)
    (hzero : zeroOK p (hash (msgInput seed (pkRoot p seed skSeed) R ctx msg ctr)).val = true)
    (hdig : ∀ j g P, (digits p (hash (wotsDigestInput seed j g P (wctr j g P))).val).isSome) :
    verify p (seed ++ pkRoot p seed skSeed) ctx msg (sign p seed skSeed R ctr wctr ctx msg).bytes = true := by
  have hv := (Params.valid_iff p).mp hp
  have hwf : (sign p seed skSeed R ctr wctr ctx msg).WellFormed p :=
    ⟨hR, hc, signFors_length .., signFors_wf p seed skSeed _ _ p.k 0, signLayers_length ..,
      signLayers_wf p seed skSeed wctr _ hwctr hdig p.trees 0 0 _⟩
  have hroot : (pkRoot p seed skSeed).length = 16 := treeRoot_length ..
  have hpk : (seed ++ pkRoot p seed skSeed).length = 32 := by rw [List.length_append, hseed, hroot]
  have hne : p.trees ≠ [] := fun e => by have := hv.d_pos; rw [← hv.trees_length, e] at this; simp at this
  have hidx : ∀ dg, leafIndex p dg / 2 ^ (0 + (p.trees.map Prod.fst).sum) = 0 := fun dg => by
    rw [Nat.zero_add, p.trees_map_fst hv.quats_length]
    exact Nat.div_eq_of_lt (leafIndex_lt p dg)
  unfold verify verifyT
  rw [ite_eq_left ⟨hp, hpk, hctx, SigParts.bytes_length hwf⟩, parse_of_wellFormed hwf, List.take_left' hseed,
    List.drop_left' hseed]
  simp only [sign, Traced.val_bind, hzero, ↓reduceIte, Traced.val_pure, forsMsg_sign hv,
    layers_sign seed skSeed wctr _ hdig p.trees 0 0 _ hne hv.trees_ok,
    honestRoot_last p seed skSeed _ _ 0 0 hne, hidx, decide_eq_true_eq]
  rw [Nat.zero_add, hv.trees_length]
  rfl

end Fv
