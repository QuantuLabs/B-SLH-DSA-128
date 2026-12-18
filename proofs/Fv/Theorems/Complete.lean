import Fv.Theorems.Parse
import Fv.Spec.Sign

/-! # Completeness (theorem group g)

For every hash interpretation, the model signer's signatures are accepted when its randomizer meets the
zero-bits condition and its counters give accepted WOTS+C digests. -/

namespace Fv

theorem forsSchedule_sum {p : Params} (hv : p.Valid) : p.forsSchedule.sum = p.a := by
  rw [Params.forsSchedule, List.sum_replicate_nat, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hv.a_dvd)]

theorem treeSchedule_sum (p : Params) {hj : Nat} (h : hj % p.bx = 0) : (p.treeSchedule hj).sum = hj := by
  rw [Params.treeSchedule, List.sum_replicate_nat, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)]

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
theorem wotsPkFromSig_sign {j g : Nat} {node c : Bytes} {cs : List Nat}
    (hcs : digits p (hash (wotsDigestInput seed j g c node)).val = some cs) :
    (wotsPkFromSig p seed j g node c (wotsSigValues seed skSeed j g cs 0)).val =
      some (wotsPublic p seed skSeed j g).val := by
  simp only [wotsPkFromSig, Traced.val_bind, hcs, Traced.val_pure]
  rw [chainEnds_sign p seed skSeed j g cs 0 (fun x hx => by have := digits_lt hcs x hx; omega),
    digits_length hcs]
  simp only [wotsPublic, Traced.val_bind, Traced.forList_val, List.range_eq_range']

theorem forsLeaf_length (g0 m : Nat) : (forsLeaf seed skSeed g0 m).val.length = 16 := th_length ..

theorem treeRoot_length (j tr hj : Nat) : (treeRoot p seed skSeed j tr hj).length = 16 :=
  treeNode_length seed _ (fun _ => wotsPublic_length p seed skSeed j _) _ _

end Lemmas

/-- FORS completeness: the roots recomputed from the signer's FORS parts are the roots of its trees. -/
theorem forsRoots_sign {p : Params} (hv : p.Valid) (seed skSeed : Bytes) (g0 : Nat) (dg : Bytes) :
    ∀ (n i : Nat), (forsRoots p seed g0 dg i (signFors p seed skSeed g0 dg i n)).val =
      (List.range' i n).map (forsRoot p seed skSeed g0)
  | 0, _ => rfl
  | n + 1, i => by
    simp only [signFors, forsRoots, Traced.val_bind, Traced.val_pure, List.range'_succ, List.map_cons]
    rw [forsRoots_sign hv seed skSeed g0 dg n (i + 1)]
    congr 1
    have h := climb_authPath seed (forsAdrs g0) (forsLeaf_length seed skSeed g0) p.forsSchedule
      (i * 2 ^ p.a + forsIndex p dg i)
    have hi : (i * 2 ^ p.a + forsIndex p dg i) / 2 ^ p.a = i := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (forsIndex_lt p dg i), Nat.add_zero]
    rw [forsSchedule_sum hv, hi] at h
    exact h

theorem forsPkFromSig_sign {p : Params} (hv : p.Valid) (seed skSeed : Bytes) (g0 : Nat) (dg : Bytes) :
    (forsPkFromSig p seed g0 dg (signFors p seed skSeed g0 dg 0 p.k)).val = forsPublic p seed skSeed g0 := by
  simp only [forsPkFromSig, Traced.val_bind, forsRoots_sign hv, forsPublic, List.range_eq_range']

/-- Hypertree completeness: from the WOTS public key of key `g`, the signer's path climbs to the root of
its tree. -/
theorem climb_sign {p : Params} (seed skSeed : Bytes) (j g hj : Nat) (h : hj % p.bx = 0) :
    (climb seed (treeAdrs j (g / 2 ^ hj)) (p.treeSchedule hj) 0 (g % 2 ^ hj) (wotsPublic p seed skSeed j g).val
        (authPath seed (treeAdrs j (g / 2 ^ hj)) (wotsLeaf p seed skSeed j (g / 2 ^ hj) hj) (p.treeSchedule hj) []
          (g % 2 ^ hj))).val =
      treeRoot p seed skSeed j (g / 2 ^ hj) hj := by
  have hleaf : (wotsPublic p seed skSeed j g).val =
      (wotsLeaf p seed skSeed j (g / 2 ^ hj) hj (g % 2 ^ hj)).val := by
    rw [wotsLeaf, Nat.div_add_mod']
  rw [hleaf, climb_authPath seed _ (leaf := wotsLeaf p seed skSeed j (g / 2 ^ hj) hj)
    (fun _ => wotsPublic_length p seed skSeed j _), treeRoot,
    treeSchedule_sum p h, Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos hj))]

/-- The roots the verifier reaches through the layers `j, j+1, …` of heights `hs` from the signer's parts. -/
def honestTop (p : Params) (seed skSeed : Bytes) (idx : Nat) : Nat → Nat → List Nat → Bytes → Bytes
  | _, _, [], node => node
  | j, s, hj :: hs, _ => honestTop p seed skSeed idx (j + 1) (s + hj) hs (treeRoot p seed skSeed j (idx / 2 ^ s / 2 ^ hj) hj)

theorem layers_sign {p : Params} (seed skSeed : Bytes) (ctr : Nat → Nat → Bytes → Bytes) (idx : Nat)
    (hdig : ∀ j g node, (digits p (hash (wotsDigestInput seed j g (ctr j g node) node)).val).isSome) :
    ∀ (hs : List Nat) (j s : Nat) (node : Bytes), (∀ hj ∈ hs, hj % p.bx = 0) →
      (layers p seed idx j s hs (signLayers p seed skSeed ctr idx j s hs node) node).val =
        some (honestTop p seed skSeed idx j s hs node)
  | [], _, _, _, _ => rfl
  | hj :: hs, j, s, node, hdvd => by
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp (hdig j (idx / 2 ^ s) node)
    simp only [signLayers, layers, Traced.val_bind, hcs, Option.getD_some,
      wotsPkFromSig_sign p seed skSeed hcs, climb_sign seed skSeed j _ hj (hdvd hj (List.mem_cons_self ..))]
    exact layers_sign seed skSeed ctr idx hdig hs (j + 1) (s + hj) _
      (fun h hm => hdvd h (List.mem_cons_of_mem _ hm))

theorem honestTop_last (p : Params) (seed skSeed : Bytes) (idx : Nat) : ∀ (hs : List Nat) (j s : Nat) (node : Bytes),
    hs ≠ [] → honestTop p seed skSeed idx j s hs node =
      treeRoot p seed skSeed (j + hs.length - 1) (idx / 2 ^ (s + hs.sum)) (hs.getLast?.getD 0)
  | [], _, _, _, h => absurd rfl h
  | [hj], j, s, node, _ => by
    simp [honestTop, Nat.pow_add, Nat.div_div_eq_div_mul]
  | hj :: hj' :: hs, j, s, node, _ => by
    rw [honestTop, honestTop_last p seed skSeed idx (hj' :: hs) (j + 1) (s + hj) _ (by simp)]
    simp only [List.length_cons, List.sum_cons, List.getLast?_cons_cons]
    congr 2
    · omega
    · rw [Nat.add_assoc]

theorem signFors_length (p : Params) (seed skSeed : Bytes) (g0 : Nat) (dg : Bytes) :
    ∀ (n i : Nat), (signFors p seed skSeed g0 dg i n).length = n
  | 0, _ => rfl
  | n + 1, i => by simp [signFors, signFors_length p seed skSeed g0 dg n]

theorem signFors_wf (p : Params) (seed skSeed : Bytes) (g0 : Nat) (dg : Bytes) :
    ∀ (n i : Nat), ∀ f ∈ signFors p seed skSeed g0 dg i n, f.sk.length = 16 ∧ f.path.length = pathLen p.forsSchedule
  | 0, _ => by simp [signFors]
  | n + 1, i => by
    simp only [signFors, List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨th_length .., authPath_length seed _ (forsLeaf_length seed skSeed g0) _ _ _⟩,
      signFors_wf p seed skSeed g0 dg n (i + 1)⟩

theorem signLayers_length (p : Params) (seed skSeed : Bytes) (ctr : Nat → Nat → Bytes → Bytes) (idx : Nat) :
    ∀ (hs : List Nat) (j s : Nat) (node : Bytes), (signLayers p seed skSeed ctr idx j s hs node).length = hs.length
  | [], _, _, _ => rfl
  | _ :: hs, j, s, node => by simp [signLayers, signLayers_length p seed skSeed ctr idx hs]

theorem signLayers_wf (p : Params) (seed skSeed : Bytes) (ctr : Nat → Nat → Bytes → Bytes) (idx : Nat)
    (hctr : ∀ j g node, (ctr j g node).length = 4)
    (hdig : ∀ j g node, (digits p (hash (wotsDigestInput seed j g (ctr j g node) node)).val).isSome) :
    ∀ (hs : List Nat) (j s : Nat) (node : Bytes), ∀ L ∈ (signLayers p seed skSeed ctr idx j s hs node).zip hs,
      L.1.ctr.length = 4 ∧ L.1.chains.length = 16 * p.l ∧ L.1.path.length = pathLen (p.treeSchedule L.2)
  | [], _, _, _ => by simp [signLayers]
  | hj :: hs, j, s, node => by
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp (hdig j (idx / 2 ^ s) node)
    simp only [signLayers, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, hcs, Option.getD_some]
    exact ⟨⟨hctr .., by rw [wotsSigValues_length, digits_length hcs],
      authPath_length seed _ (fun m => wotsPublic_length p seed skSeed j _) _ _ _⟩,
      signLayers_wf p seed skSeed ctr idx hctr hdig hs (j + 1) (s + hj) _⟩

/-- Completeness: for every hash interpretation, valid parameters, `PK.seed` of 16 bytes, a randomizer of
16 bytes whose message digest has its `z` bits at zero, a context of at most 255 bytes, and 4-byte
counters that give an accepted WOTS+C digest for every key and value, the model signer's signature is
accepted under `PK.seed ∥ PK.root`. -/
theorem sign_complete {p : Params} (hp : p.valid = true) {seed skSeed R ctx msg : Bytes}
    {ctr : Nat → Nat → Bytes → Bytes} (hseed : seed.length = 16) (hR : R.length = 16) (hctx : ctx.length ≤ 255)
    (hctr : ∀ j g node, (ctr j g node).length = 4)
    (hzero : zeroOK p (hash (msgInput seed (pkRoot p seed skSeed) R ctx msg)).val = true)
    (hdig : ∀ j g node, (digits p (hash (wotsDigestInput seed j g (ctr j g node) node)).val).isSome) :
    verify p (seed ++ pkRoot p seed skSeed) ctx msg (sign p seed skSeed R ctr ctx msg).bytes = true := by
  have hv := (Params.valid_iff p).mp hp
  have hwf : (sign p seed skSeed R ctr ctx msg).WellFormed p :=
    ⟨hR, signFors_length .., signFors_wf p seed skSeed _ _ p.k 0, signLayers_length ..,
      signLayers_wf p seed skSeed ctr _ hctr hdig p.heights 0 0 _⟩
  have hroot : (pkRoot p seed skSeed).length = 16 := treeRoot_length ..
  have hpk : (seed ++ pkRoot p seed skSeed).length = 32 := by rw [List.length_append, hseed, hroot]
  have hne : p.heights ≠ [] := fun h => by have := hv.d_pos; simp [Params.d, h] at this
  have hidx : ∀ dg, leafIndex p dg / 2 ^ p.heights.sum = 0 := fun dg => Nat.div_eq_of_lt (leafIndex_lt p dg)
  unfold verify verifyT
  rw [ite_eq_left ⟨hp, hpk, hctx, SigParts.bytes_length hwf⟩, parse_of_wellFormed hwf, List.take_left' hseed,
    List.drop_left' hseed]
  simp only [sign, Traced.val_bind, hzero, ↓reduceIte, Traced.val_pure, forsPkFromSig_sign hv,
    layers_sign seed skSeed ctr _ hdig p.heights 0 0 _ hv.heights_dvd, honestTop_last p seed skSeed _ _ 0 0 _ hne,
    Nat.zero_add, hidx, decide_eq_true_eq]
  rfl

end Fv
