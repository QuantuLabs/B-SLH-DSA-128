import BSlhDsa128.Theorems.Binding
import BSlhDsa128.Security.UniformOracle
import BSlhDsa128.Security.CounterBounds

/-! # Multi-user SUF-CMA experiment (`U` keys, independent key tables)

Extends `BSlhDsa128.Security.UniformOracle` from a single key to an experiment with `U` keys
(`sufCmaGameMultiUser`). Each key's hash outputs are sampled in its own table; during the attack these
tables and a shared lazy oracle answer the queries. Signing uses the cached ideal-R signer of
`sufCmaGameUniformPub`, not HMAC. Correspondence to ordinary key generation against one shared oracle
is not established here. An adaptive adversary `M : (Fin U → Bytes) → MultiAdv U Q qs`
receives all `U` public keys, makes at most `Q` hash oracle queries and at most `qs i` signing queries
to each user `i : Fin U`, and outputs a target user `u* : Fin U` together with a candidate forgery
`(ctx*, msg*, sig*)`.

Key generation samples for each user `i : Fin U`:
- an independent uniform 16-byte `PK.seed_i ← unifSecret`,
- a uniform public table and real WOTS+C counter searches `(Y_pub_i, wctr_i, rejWots_i) ← samplePubWithWotsCtr p maxWotsCtr`,
- an independent uniform `SK.seed_i ← unifSecret` and secret table `Y_sec_i ← sampleMap (secDomainAdrs p)`.

Domain separation across keys:
- Every hash input of user `i` is either `bindInput p (keys i).seed` (byte 16 = `0x09`) or a tweak
  input `tweakInput (boundSeedY (keys i).Y_pub) a payload` with `a ≠ .params` (first 16 bytes =
  `PK.seed′_i`, byte 16 `< 9`).
- Whenever `NoKeyCollision keys` holds (all `U` `PK.seed_i` pairwise distinct and all `U`
  `PK.seed′_i = boundSeedY (keys i).Y_pub` pairwise distinct — failing with probability at most
  `U * (U - 1) / 2^128`), the `U` users' key-generation, signing, and verification domains are
  pairwise disjoint.
- Therefore, for each fixed target user `u* : Fin U`, a pure zero-extra-query reduction (`compileAdv`)
  simulates all `U - 1` other users locally on a statically disjoint partition of the oracle and
  forwards at most `Q` hash queries and `qs u*` signing queries to the single-user challenger
  `sufCmaGameUniformPub`.

Main results:
- `rom_suf_cma_security_multi_user_or_collision` / `rom_suf_cma_security_multi_user`:
  for every valid `p`, `U : Nat`, `maxWotsCtr, maxMsgCtr ≤ 2^32`, `∀ u, qs u ≤ q`, and `M`:
  `Pr[win] ≤ Pr[win ∨ ¬ NoKeyCollision] ≤ U * ((3Q + 2·hashCalls) / 2^128 + (Q + 1)·epsBin q ...) + U*(U − 1) / 2^128`.
- `B_SLH_DSA_128_suf_cma_multi_user_or_collision_tight` / `B_SLH_DSA_128_suf_cma_multi_user_tight`:
  for `B_SLH_DSA_128` at `∀ u, qs u ≤ 2^34` and `maxWotsCtr, maxMsgCtr ≤ 2^32`:
  `Pr[win] ≤ Pr[win ∨ ¬ NoKeyCollision] ≤ U * (13Q + 3441) / 2^130 + U*(U − 1) / 2^128`.
- Non-vacuity and sanity: `sufCmaGameMultiUser_one_eq` (at `U = 1`, exact equality with
  `sufCmaGameUniformPub` averaged over `PK.seed ← unifSecret`), `multiUser_replay_loses`,
  `B_SLH_DSA_128_multi_user_keygen_fail_le`, and `B_SLH_DSA_128_multiUser_one_replay_verifies_ge`. -/

namespace BSlhDsa128
namespace Security

open NNQ Dist BSlhDsa128.Sets

/-! ## Section 0: Probability-1 support congruence helper -/

private theorem sumFin_ge_at {m idx : Nat} (gfn : Nat → NNQ) (h : idx < m) :
    gfn idx ≤ sumFin m gfn := by
  induction m with
  | zero => omega
  | succ m' ih =>
    rw [sumFin]
    by_cases hm : idx = m'
    · subst idx
      have := add_le_add (zero_le (sumFin m' gfn)) (le_refl (gfn m'))
      rwa [zero_add] at this
    · have := add_le_add (ih (by omega)) (zero_le (gfn m'))
      rwa [add_zero] at this

private theorem divNat_eq_zero_imp {x : NNQ} {m : Nat} (hm : 0 < m) (h : divNat x m hm = 0) : x = 0 := by
  refine Quotient.inductionOn x (fun q h => ?_) h
  unfold divNat at h
  change ofFrac (q.num * 1) (q.den * m) _ = ofFrac 0 1 (by decide) at h
  rw [eq_iff] at h
  have hnum : q.num = 0 := by
    have hmul : q.num * 1 * 1 = 0 * (q.den * m) := h
    omega
  exact Quotient.sound (by change q.num * 1 = 0 * q.den; omega)

private theorem prob_ne_zero_of_expect_zero {α : Type} (d : Dist α) (f : α → NNQ)
    (hf0 : expect d f = 0) : prob d (fun a => ¬ f a = 0) = 0 := by
  induction d with
  | pure a =>
    simp only [expect_pure] at hf0
    simp [prob_pure, hf0]
  | unif m hm =>
    unfold prob expect
    have hsum0 : sumFin m (fun idx => if h : idx < m then f ⟨idx, h⟩ else 0) = 0 :=
      divNat_eq_zero_imp hm hf0
    have hzero_each : ∀ idx (h : idx < m), f ⟨idx, h⟩ = 0 := fun idx h => by
      have hle := sumFin_ge_at (fun j => if hj : j < m then f ⟨j, hj⟩ else 0) h
      rw [dite_eq_left h, hsum0] at hle
      exact nnq_le_antisymm hle (zero_le _)
    have hs0 : sumFin m (fun idx => if h : idx < m then
        @ite NNQ (¬ f ⟨idx, h⟩ = 0) (Classical.propDecidable _) 1 0 else 0) = 0 := by
      calc _ = sumFin m (fun _ => 0) := sumFin_congr fun idx h => by
            rw [dite_eq_left h, ite_eq_right (fun hn => hn (hzero_each idx h))]
        _ = 0 := by rw [sumFin_const, mul_zero]
    rw [hs0]; exact divNat_zero m hm
  | bind d1 k1 ih1 ih2 =>
    rw [expect_bind] at hf0
    rw [prob_bind]
    have h1 := ih1 (fun a => expect (k1 a) f) hf0
    have h2 : expect d1 (fun a => prob (k1 a) (fun b => ¬ f b = 0)) ≤
        prob d1 (fun a => ¬ expect (k1 a) f = 0) := by
      unfold prob
      refine expect_le d1 fun a => ?_
      by_cases ha : expect (k1 a) f = 0
      · rw [ite_eq_right (fun hn => hn ha)]
        change prob (k1 a) (fun b => ¬ f b = 0) ≤ 0
        rw [ih2 a f ha]; exact le_refl 0
      · rw [ite_eq_left ha]; exact prob_le_one _ _
    rw [h1] at h2
    exact nnq_le_antisymm h2 (zero_le _)

private theorem expect_congr_of_prob_not_zero {α : Type} (d : Dist α) {P : α → Prop} {h1 h2 : α → NNQ}
    (hp0 : prob d (fun a => ¬ P a) = 0) (heq : ∀ a, P a → h1 a = h2 a) :
    expect d h1 = expect d h2 := by
  induction d with
  | pure a =>
    simp only [prob_pure] at hp0
    by_cases ha : P a
    · exact heq a ha
    · rw [ite_eq_left ha] at hp0
      have h10 : ofFrac 1 1 (by decide) = ofFrac 0 1 (by decide) := hp0
      rw [eq_iff] at h10; simp at h10
  | unif n hn =>
    simp only [expect]
    congr 1
    refine sumFin_congr fun idx hidx => ?_
    simp only [dite_eq_left hidx]
    refine heq ⟨idx, hidx⟩ (Classical.byContradiction fun hnot => ?_)
    have hge : divNat 1 n hn ≤ prob (.unif n hn) (fun a => ¬ P a) := by
      unfold prob expect
      refine divNat_le n hn ?_
      have h1le : (1 : NNQ) ≤ if h : idx < n then @ite NNQ (¬ P ⟨idx, h⟩) (Classical.propDecidable _) 1 0 else 0 := by
        rw [dite_eq_left hidx, ite_eq_left hnot]; exact le_refl 1
      exact le_trans h1le (sumFin_ge_at (fun j => if h : j < n then @ite NNQ (¬ P ⟨j, h⟩) (Classical.propDecidable _) 1 0 else 0) hidx)
    rw [hp0] at hge
    unfold divNat at hge
    change ofFrac (1 * 1) (1 * n) _ ≤ ofFrac 0 1 (by decide) at hge
    rw [le_iff] at hge; simp at hge
  | bind d k ihd ihk =>
    simp only [expect]
    rw [prob_bind] at hp0
    exact ihd (prob_ne_zero_of_expect_zero d _ hp0) (fun a ha => ihk a ha heq)

private theorem expect_congr_of_prob_one {α : Type} {d : Dist α} {P : α → Prop} {h1 h2 : α → NNQ}
    (hP : prob d P = 1) (heq : ∀ a, P a → h1 a = h2 a) :
    expect d h1 = expect d h2 :=
  expect_congr_of_prob_not_zero d (prob_not_eq_zero hP) heq

private theorem expect_le_of_prob_one_any {α : Type} {d : Dist α} {P : α → Prop} {h1 h2 : α → NNQ}
    (hP : prob d P = 1) (hle : ∀ a, P a → h1 a ≤ h2 a) :
    expect d h1 ≤ expect d h2 := by
  rw [expect_congr_of_prob_one hP (h2 := fun a => @ite NNQ (P a) (Classical.propDecidable _) (h1 a) 0)
        (fun a ha => (ite_eq_left ha).symm),
      expect_congr_of_prob_one hP (h2 := fun a => @ite NNQ (P a) (Classical.propDecidable _) (h2 a) 0)
        (fun a ha => (ite_eq_left ha).symm)]
  refine expect_le d fun a => ?_
  by_cases ha : P a
  · rw [ite_eq_left ha, ite_eq_left ha]; exact hle a ha
  · rw [ite_eq_right ha, ite_eq_right ha]; exact le_refl 0

/-- Prepend an element to a `Fin n → α` family. -/
def finCons {α : Type} {n : Nat} (x : α) (xs : Fin n → α) : Fin (n + 1) → α :=
  Fin.cases x xs

private theorem prob_unifSecret_length : prob unifSecret (fun s => s.length = 16) = 1 := by
  unfold unifSecret prob
  rw [expect_bind]
  exact (expect_congr _ fun x => by rw [expect_pure, ite_eq_left (be_length x.val 16)]).trans (expect_const _ 1)

/-! ## Section 1: Multi-user key sampling and key-collision bound -/

/-- Full key material sampled for one user in the multi-user game. -/
structure UserKey where
  seed : Bytes
  Y_pub : Adrs → Vector UInt8 32
  wctr : Nat → Nat → Bytes → Bytes
  rejWots : List (Bytes × Vector UInt8 32)
  skSeed : Bytes
  Y_sec : Adrs → Vector UInt8 32

/-- Public key `PK.seed ∥ PK.root` of a `UserKey`. -/
def UserKey.pk (p : Params) (k : UserKey) : Bytes :=
  k.seed ++ pkRootY p k.Y_pub

/-- Well-formedness of a sampled `UserKey`. -/
def UserKey.Valid (p : Params) (k : UserKey) : Prop :=
  k.seed.length = 16 ∧ ValidPubTable p k.Y_pub k.wctr ∧ ValidRejWots p k.Y_pub k.wctr k.rejWots

/-- Sample one independent user key (uniform 16-byte `PK.seed`, uniform public table with real
WOTS+C counter searches, uniform 16-byte `SK.seed`, uniform secret table). Returns `none` if any
WOTS+C counter search exhausts `maxWotsCtr`. -/
def sampleUserKey (p : Params) (maxWotsCtr : Nat) : Dist (Option UserKey) :=
  .bind unifSecret fun seed =>
  .bind (samplePubWithWotsCtr p maxWotsCtr) fun
    | none => .pure none
    | some (Y_pub, wctr, rejWots) =>
      .bind unifSecret fun skSeed =>
      .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
      .pure (some ⟨seed, Y_pub, wctr, rejWots, skSeed, Y_sec⟩)

/-- Sample `U` independent user keys. Returns `none` if any user's WOTS+C counter search fails. -/
def sampleUserKeys (p : Params) (maxWotsCtr : Nat) : (U : Nat) → Dist (Option (Fin U → UserKey))
  | 0 => .pure (some Fin.elim0)
  | U + 1 =>
    .bind (sampleUserKey p maxWotsCtr) fun
      | none => .pure none
      | some k0 =>
        .bind (sampleUserKeys p maxWotsCtr U) fun
          | none => .pure none
          | some ks => .pure (some (finCons k0 ks))

/-- Sample all user keys except a fixed target user `uStar : Fin U`, returning a key-insertion map
`UserKey → Fin U → UserKey`. -/
def sampleUserKeysExcept (p : Params) (maxWotsCtr : Nat) :
    (U : Nat) → (uStar : Fin U) → Dist (Option (UserKey → Fin U → UserKey))
  | 0, uStar => Fin.elim0 uStar
  | U + 1, uStar =>
    Fin.cases
      (.bind (sampleUserKeys p maxWotsCtr U) fun
        | none => .pure none
        | some ks => .pure (some fun k0 => finCons k0 ks))
      (fun i =>
        .bind (sampleUserKey p maxWotsCtr) fun
          | none => .pure none
          | some k0 =>
            .bind (sampleUserKeysExcept p maxWotsCtr U i) fun
              | none => .pure none
              | some ins => .pure (some fun kStar => finCons k0 (ins kStar)))
      uStar

/-- All `U` users have pairwise distinct `PK.seed` and pairwise distinct derived `PK.seed′`. -/
def NoKeyCollision {U : Nat} (keys : Fin U → UserKey) : Prop :=
  (∀ i j : Fin U, i ≠ j → (keys i).seed ≠ (keys j).seed) ∧
  (∀ i j : Fin U, i ≠ j → boundSeedY (keys i).Y_pub ≠ boundSeedY (keys j).Y_pub)

/-- Computable boolean test equivalent to `NoKeyCollision`. -/
def noKeyCollisionBool {U : Nat} (keys : Fin U → UserKey) : Bool :=
  (List.finRange U).all fun i =>
    (List.finRange U).all fun j =>
      (i == j) || ((keys i).seed != (keys j).seed && boundSeedY (keys i).Y_pub != boundSeedY (keys j).Y_pub)

private theorem noKeyCollisionBool_eq_true_iff {U : Nat} (keys : Fin U → UserKey) :
    noKeyCollisionBool keys = true ↔ NoKeyCollision keys := by
  unfold noKeyCollisionBool NoKeyCollision
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
    · rcases h i j with rfl | ⟨hs, _⟩
      · exact absurd rfl hij
      · exact hs
    · rcases h i j with rfl | ⟨_, hb⟩
      · exact absurd rfl hij
      · exact hb
  · intro ⟨hs, hb⟩ i j
    by_cases hij : i = j
    · exact Or.inl hij
    · exact Or.inr ⟨hs i j hij, hb i j hij⟩

private theorem noKeyCollisionBool_eq_false_iff {U : Nat} (keys : Fin U → UserKey) :
    noKeyCollisionBool keys = false ↔ ¬ NoKeyCollision keys := by
  cases h : noKeyCollisionBool keys with
  | true => simp [(noKeyCollisionBool_eq_true_iff keys).mp h]
  | false =>
    simp only [true_iff]
    intro hnc
    have := (noKeyCollisionBool_eq_true_iff keys).mpr hnc
    rw [h] at this; cases this

private theorem expect_sampleUserKeys_split (p : Params) (maxWotsCtr : Nat) :
    ∀ (U : Nat) (uStar : Fin U) (F : Option (Fin U → UserKey) → NNQ),
      F none = 0 →
      expect (sampleUserKeys p maxWotsCtr U) F =
        expect (sampleUserKeysExcept p maxWotsCtr U uStar) fun
          | none => 0
          | some ins =>
            expect (sampleUserKey p maxWotsCtr) fun
              | none => 0
              | some kStar => F (some (ins kStar))
  | 0, uStar, _, _ => Fin.elim0 uStar
  | U + 1, uStar, F, hnone => by
    cases uStar using Fin.cases with
    | zero =>
      simp only [sampleUserKeys, sampleUserKeysExcept, Fin.cases_zero, expect_bind]
      have h1 : (fun opt : Option UserKey =>
          expect (match opt with
            | none => .pure none
            | some k0 =>
              .bind (sampleUserKeys p maxWotsCtr U) fun
                | none => .pure none
                | some ks => .pure (some (finCons k0 ks))) F) =
          fun opt => expect (sampleUserKeys p maxWotsCtr U) fun optKs =>
            match opt, optKs with
            | some k0, some ks => F (some (finCons k0 ks))
            | _, _ => 0 := by
        funext opt
        cases opt with
        | none => simp [expect_pure, expect_zero, hnone]
        | some k0 =>
          simp only [expect_bind]
          refine expect_congr _ fun optKs => ?_
          cases optKs <;> simp [expect_pure, hnone]
      rw [h1, expect_swap]
      refine expect_congr (sampleUserKeys p maxWotsCtr U) fun optKs => ?_
      cases optKs with
      | none => simp [expect_pure, expect_zero]
      | some ks =>
        simp only [expect_pure]
        refine expect_congr (sampleUserKey p maxWotsCtr) fun optK => ?_
        cases optK <;> rfl
    | succ i =>
      simp only [sampleUserKeys, sampleUserKeysExcept, Fin.cases_succ, expect_bind]
      refine expect_congr (sampleUserKey p maxWotsCtr) fun optK0 => ?_
      cases optK0 with
      | none => simp [expect_pure, hnone]
      | some k0 =>
        have hL : expect (.bind (sampleUserKeys p maxWotsCtr U) fun
              | none => .pure none
              | some ks => .pure (some (finCons k0 ks))) F =
            expect (sampleUserKeys p maxWotsCtr U) fun
              | none => 0
              | some ks => F (some (finCons k0 ks)) := by
          rw [expect_bind]
          refine expect_congr _ fun optKs => ?_
          cases optKs <;> simp [expect_pure, hnone]
        rw [hL, expect_sampleUserKeys_split p maxWotsCtr U i
          (fun | none => 0 | some ks => F (some (finCons k0 ks))) rfl, expect_bind]
        refine expect_congr (sampleUserKeysExcept p maxWotsCtr U i) fun optIns => ?_
        cases optIns <;> simp [expect_pure]

/-- Support properties of the insertion map returned by `sampleUserKeysExcept`. -/
private def ValidExcept (p : Params) {U : Nat} (uStar : Fin U)
    (ins : UserKey → Fin U → UserKey) : Prop :=
  (∀ k, ins k uStar = k) ∧
  (∀ k1 k2 (v : Fin U), v ≠ uStar → ins k1 v = ins k2 v) ∧
  (∀ k (v : Fin U), v ≠ uStar → (ins k v).Valid p)

private theorem prob_sampleUserKey_valid {p : Params} (hv : p.Valid) {maxWotsCtr : Nat}
    (hmax : maxWotsCtr ≤ 2 ^ 32) :
    prob (sampleUserKey p maxWotsCtr) (fun | none => True | some k => k.Valid p) = 1 := by
  unfold sampleUserKey
  rw [prob_bind]
  have h1 : ∀ seed : Bytes, seed.length = 16 →
      prob (.bind (samplePubWithWotsCtr p maxWotsCtr) fun
        | none => .pure none
        | some (Y_pub, wctr, rejWots) =>
          .bind unifSecret fun skSeed =>
          .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
          .pure (some (UserKey.mk seed Y_pub wctr rejWots skSeed Y_sec)))
        (fun | none => True | some k => k.Valid p) = 1 := by
    intro seed hseed
    rw [prob_bind]
    have hpub := prob_samplePubWithWotsCtr_valid hv hmax
    rw [expect_congr_of_prob_one hpub (h2 := fun _ => 1) fun opt hok => ?_]
    · exact expect_const _ 1
    · cases opt with
      | none => simp [prob_pure]
      | some triple =>
        rcases triple with ⟨Y_pub, wctr, rejWots⟩
        simp only [prob_bind, prob_pure]
        calc expect unifSecret (fun skSeed => expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
              @ite NNQ (UserKey.Valid p (UserKey.mk seed Y_pub wctr rejWots skSeed Y_sec)) (Classical.propDecidable _) 1 0)
            = expect unifSecret (fun _ => expect (sampleMap (secDomainAdrs p)) fun _ => 1) :=
              expect_congr _ fun _ => expect_congr _ fun _ => ite_eq_left ⟨hseed, hok.1, hok.2⟩
          _ = 1 := by rw [expect_const, expect_const]
  rw [expect_congr_of_prob_one prob_unifSecret_length (h2 := fun _ => 1) h1]
  exact expect_const _ 1

private theorem prob_sampleUserKeys_valid {p : Params} (hv : p.Valid) {maxWotsCtr : Nat}
    (hmax : maxWotsCtr ≤ 2 ^ 32) :
    ∀ (U : Nat),
      prob (sampleUserKeys p maxWotsCtr U)
        (fun | none => True | some keys => ∀ i : Fin U, (keys i).Valid p) = 1
  | 0 => by simp [sampleUserKeys, prob_pure]
  | U + 1 => by
    unfold sampleUserKeys
    rw [prob_bind]
    have hk0 := prob_sampleUserKey_valid hv hmax
    have hks := prob_sampleUserKeys_valid hv hmax U
    rw [expect_congr_of_prob_one hk0 (h2 := fun _ => 1) fun opt hk => ?_]
    · exact expect_const _ 1
    · cases opt with
      | none => simp [prob_pure]
      | some k0 =>
        rw [prob_bind]
        rw [expect_congr_of_prob_one hks (h2 := fun _ => 1) fun optKs hall => ?_]
        · exact expect_const _ 1
        · cases optKs with
          | none => simp [prob_pure]
          | some ks =>
            simp only [prob_pure]
            exact ite_eq_left (fun i => Fin.cases hk hall i)

private theorem prob_sampleUserKeysExcept_valid {p : Params} (hv : p.Valid) {maxWotsCtr : Nat}
    (hmax : maxWotsCtr ≤ 2 ^ 32) :
    ∀ (U : Nat) (uStar : Fin U),
      prob (sampleUserKeysExcept p maxWotsCtr U uStar)
        (fun | none => True | some ins => ValidExcept p uStar ins) = 1
  | 0, uStar => Fin.elim0 uStar
  | U + 1, uStar => by
    cases uStar using Fin.cases with
    | zero =>
      simp only [sampleUserKeysExcept, Fin.cases_zero, prob_bind]
      have hks := prob_sampleUserKeys_valid hv hmax U
      rw [expect_congr_of_prob_one hks (h2 := fun _ => 1) fun optKs hall => ?_]
      · exact expect_const _ 1
      · cases optKs with
        | none => simp [prob_pure]
        | some ks =>
          simp only [prob_pure]
          refine ite_eq_left ⟨fun _ => rfl, fun _ _ v hv0 => ?_, fun _ v hv0 => ?_⟩
          · exact Fin.cases (fun h => absurd rfl h) (fun _ _ => rfl) v hv0
          · exact Fin.cases (fun h => absurd rfl h) (fun i _ => hall i) v hv0
    | succ i =>
      simp only [sampleUserKeysExcept, Fin.cases_succ, prob_bind]
      have hk0 := prob_sampleUserKey_valid hv hmax
      have hins := prob_sampleUserKeysExcept_valid hv hmax U i
      rw [expect_congr_of_prob_one hk0 (h2 := fun _ => 1) fun optK hk => ?_]
      · exact expect_const _ 1
      · cases optK with
        | none => simp [prob_pure]
        | some k0 =>
          rw [prob_bind]
          rw [expect_congr_of_prob_one hins (h2 := fun _ => 1) fun optIns hve => ?_]
          · exact expect_const _ 1
          · cases optIns with
            | none => simp [prob_pure]
            | some ins =>
              simp only [prob_pure]
              refine ite_eq_left ⟨fun k => hve.1 k, fun k1 k2 v hv' => ?_, fun k v hv' => ?_⟩
              · exact Fin.cases (fun _ => rfl) (fun j hj => hve.2.1 k1 k2 j (fun h => hj (congrArg Fin.succ h))) v hv'
              · exact Fin.cases (fun _ => hk) (fun j hj => hve.2.2 k j (fun h => hj (congrArg Fin.succ h))) v hv'

/-- `sampleWotsKeys` only updates `.wotsDigest` entries, never `.params`, so `boundSeedY` is invariant. -/
private theorem sampleWotsKeys_boundSeed_eq (p : Params) (maxWotsCtr : Nat)
    (Y_base : Adrs → Vector UInt8 32) :
    ∀ (ks : List (Nat × Nat)) (Y_cur : Adrs → Vector UInt8 32)
      (wctr_cur : Nat → Nat → Bytes → Bytes) (rej : List (Bytes × Vector UInt8 32)),
      Y_cur .params = Y_base .params →
      prob (sampleWotsKeys p maxWotsCtr Y_base ks Y_cur wctr_cur rej)
        (fun | none => True | some (Y_pub, _, _) => boundSeedY Y_pub = boundSeedY Y_base) = 1
  | [], Y_cur, _, _, hpar => by
    simp only [sampleWotsKeys, prob_pure, boundSeedY, truncY, hpar]
    exact ite_eq_left trivial
  | (j, g) :: ks, Y_cur, wctr_cur, rej, hpar => by
    unfold sampleWotsKeys
    rw [prob_bind, ← expect_const (searchWotsCtr p (boundSeedY Y_base) j g (honestPY p Y_base j g) 0 maxWotsCtr rej) 1]
    refine expect_congr _ fun opt => ?_
    cases opt with
    | none => simp [prob_pure]
    | some triple =>
      rcases triple with ⟨ctr, v, rej'⟩
      refine sampleWotsKeys_boundSeed_eq p maxWotsCtr Y_base ks _ _ rej' ?_
      simpa using hpar

/-- For any fixed 16-byte target `t`, the derived `PK.seed′ = boundSeedY Y_pub` sampled by
`samplePubWithWotsCtr` equals `t` with probability at most `2^(−128)`. -/
theorem prob_samplePubWithWotsCtr_boundSeed_eq_le (p : Params) (maxWotsCtr : Nat) (t : Bytes) :
    prob (samplePubWithWotsCtr p maxWotsCtr)
      (fun | none => False | some (Y_pub, _, _) => boundSeedY Y_pub = t) ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) := by
  unfold samplePubWithWotsCtr pubNonWotsDigAdrs
  rw [sampleMap, prob_bind, expect_bind]
  have hstep : ∀ v : Vector UInt8 32,
      expect (sampleMap (wotsPkAdrs p ++ treeDomAdrs p ++ forsTreeDomAdrs p)) (fun f =>
        expect (.pure (fun b => if b = .params then v else f b)) fun Y_base =>
          prob (sampleWotsKeys p maxWotsCtr Y_base (wotsKeyPairs p) Y_base (fun _ _ _ => be 0 4) [])
            (fun | none => False | some (Y_pub, _, _) => boundSeedY Y_pub = t)) ≤
      @ite NNQ (v.toList.take 16 = t) (Classical.propDecidable _) 1 0 := by
    intro v
    by_cases hv : v.toList.take 16 = t
    · rw [ite_eq_left hv, ← expect_const (sampleMap _) 1]
      refine expect_le _ fun f => by rw [expect_pure]; exact prob_le_one _ _
    · rw [ite_eq_right hv, ← expect_zero (sampleMap _)]
      refine expect_le _ fun f => ?_
      rw [expect_pure]
      let Y_base := fun b => if b = .params then v else f b
      have hbs : boundSeedY Y_base = v.toList.take 16 := by simp [boundSeedY, truncY, Y_base]
      have h1 := sampleWotsKeys_boundSeed_eq p maxWotsCtr Y_base (wotsKeyPairs p) Y_base (fun _ _ _ => be 0 4) [] rfl
      have hsub : prob (sampleWotsKeys p maxWotsCtr Y_base (wotsKeyPairs p) Y_base (fun _ _ _ => be 0 4) [])
            (fun | none => False | some (Y_pub, _, _) => boundSeedY Y_pub = t) ≤
          prob (sampleWotsKeys p maxWotsCtr Y_base (wotsKeyPairs p) Y_base (fun _ _ _ => be 0 4) [])
            (fun opt => ¬ match opt with
              | none => True | some (Y_pub, _, _) => boundSeedY Y_pub = boundSeedY Y_base) := by
        refine prob_mono _ fun opt hopt => ?_
        cases opt with
        | none => exact False.elim hopt
        | some triple =>
          rcases triple with ⟨Y_pub, _, _⟩
          intro heq; exact hv (hbs ▸ heq.symm.trans hopt)
      rw [prob_not_eq_zero h1] at hsub
      exact hsub
  exact le_trans (expect_le unifDigestVec hstep) (prob_unifDigestVec_trunc_le t)

private theorem prob_sampleUserKey_seed_eq_le (p : Params) (maxWotsCtr : Nat) (t : Bytes) :
    prob (sampleUserKey p maxWotsCtr) (fun | none => False | some k => k.seed = t) ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) := by
  unfold sampleUserKey
  rw [prob_bind]
  have hle : expect unifSecret (fun seed =>
      prob (.bind (samplePubWithWotsCtr p maxWotsCtr) fun
        | none => .pure none
        | some (Y_pub, wctr, rejWots) =>
          .bind unifSecret fun skSeed =>
          .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
          .pure (some (UserKey.mk seed Y_pub wctr rejWots skSeed Y_sec)))
        (fun | none => False | some k => k.seed = t)) ≤
      prob unifSecret (fun seed => seed = t) := by
    unfold prob
    refine expect_le unifSecret fun seed => ?_
    by_cases hs : seed = t
    · rw [ite_eq_left hs]; exact prob_le_one _ _
    · rw [ite_eq_right hs]
      have hz : prob (.bind (samplePubWithWotsCtr p maxWotsCtr) fun
          | none => .pure none
          | some (Y_pub, wctr, rejWots) =>
            .bind unifSecret fun skSeed =>
            .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
            .pure (some (UserKey.mk seed Y_pub wctr rejWots skSeed Y_sec)))
          (fun | none => False | some k => k.seed = t) = 0 := by
        rw [prob_bind, ← expect_zero (samplePubWithWotsCtr p maxWotsCtr)]
        refine expect_congr _ fun opt => ?_
        cases opt with
        | none => simp [prob_pure]
        | some triple =>
          rcases triple with ⟨Y_pub, wctr, rejWots⟩
          simp only [prob_bind, prob_pure, ite_eq_right hs, expect_zero]
      unfold prob at hz; rw [hz]; exact le_refl 0
  exact le_trans hle (prob_unifSecret_eq_le t)

private theorem prob_sampleUserKey_boundSeed_eq_le (p : Params) (maxWotsCtr : Nat) (t : Bytes) :
    prob (sampleUserKey p maxWotsCtr) (fun | none => False | some k => boundSeedY k.Y_pub = t) ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) := by
  unfold sampleUserKey
  rw [prob_bind, ← expect_const unifSecret (ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128))]
  refine expect_le unifSecret fun seed => ?_
  rw [prob_bind]
  have hle : expect (samplePubWithWotsCtr p maxWotsCtr) (fun opt =>
      prob (match opt with
        | none => .pure none
        | some (Y_pub, wctr, rejWots) =>
          .bind unifSecret fun skSeed =>
          .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
          .pure (some (UserKey.mk seed Y_pub wctr rejWots skSeed Y_sec)))
        (fun | none => False | some k => boundSeedY k.Y_pub = t)) ≤
      prob (samplePubWithWotsCtr p maxWotsCtr)
        (fun | none => False | some (Y_pub, _, _) => boundSeedY Y_pub = t) := by
    unfold prob
    refine expect_le _ fun opt => ?_
    cases opt with
    | none => simp [expect_pure]; exact le_refl 0
    | some triple =>
      rcases triple with ⟨Y_pub, wctr, rejWots⟩
      by_cases hb : boundSeedY Y_pub = t
      · rw [ite_eq_left hb]; exact prob_le_one _ _
      · rw [ite_eq_right hb]
        simp only [expect_bind, expect_pure, ite_eq_right hb, expect_zero]
        exact le_refl 0
  exact le_trans hle (prob_samplePubWithWotsCtr_boundSeed_eq_le p maxWotsCtr t)

/-- Probability that any pair among `U` independently sampled keys collides on either `PK.seed`
or `PK.seed′ = boundSeedY Y_pub` is at most `U * (U - 1) / 2^128`. -/
theorem prob_keyCollision_le (p : Params) (maxWotsCtr : Nat) :
    ∀ (U : Nat),
      prob (sampleUserKeys p maxWotsCtr U)
        (fun | none => False | some keys => ¬ NoKeyCollision keys) ≤
        ofFrac (U * (U - 1)) (2 ^ 128) (Nat.two_pow_pos 128)
  | 0 => by
    simp only [sampleUserKeys, prob_pure]
    have hnc : NoKeyCollision Fin.elim0 := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    rw [ite_eq_right (fun hn => hn hnc)]
    exact zero_le _
  | n + 1 => by
    unfold sampleUserKeys
    rw [prob_bind]
    have hle_of_eq : ∀ {a b : NNQ}, a = b → a ≤ b := fun {a _} h => h ▸ le_refl a
    have hsplit : (expect (sampleUserKeys p maxWotsCtr n) fun optKs =>
          expect (sampleUserKey p maxWotsCtr) fun optK0 =>
            match optK0, optKs with
            | some k0, some ks =>
              @ite NNQ (¬ NoKeyCollision (finCons k0 ks)) (Classical.propDecidable _) 1 0
            | _, _ => 0) ≤
        expect (sampleUserKeys p maxWotsCtr n) fun optKs =>
          match optKs with
          | none => 0
          | some ks =>
            @ite NNQ (¬ NoKeyCollision ks) (Classical.propDecidable _) 1 0 +
            prob (sampleUserKey p maxWotsCtr) (fun | none => False | some k0 => ∃ j : Fin n, k0.seed = (ks j).seed) +
            prob (sampleUserKey p maxWotsCtr) (fun | none => False | some k0 => ∃ j : Fin n, boundSeedY k0.Y_pub = boundSeedY (ks j).Y_pub) := by
      refine expect_le (sampleUserKeys p maxWotsCtr n) fun optKs => ?_
      cases optKs with
      | none =>
        dsimp only
        have hz : expect (sampleUserKey p maxWotsCtr) (fun optK0 =>
            match optK0, (none : Option (Fin n → UserKey)) with
            | some k0, some ks => @ite NNQ (¬ NoKeyCollision (finCons k0 ks)) (Classical.propDecidable _) 1 0
            | _, _ => 0) = 0 :=
          (expect_congr _ fun optK0 => by cases optK0 <;> rfl).trans (expect_zero _)
        rw [hz]; exact le_refl 0
      | some ks =>
        have himp : ∀ k0 : UserKey, ¬ NoKeyCollision (finCons k0 ks) →
            (¬ NoKeyCollision ks) ∨
            (∃ j : Fin n, k0.seed = (ks j).seed) ∨
            (∃ j : Fin n, boundSeedY k0.Y_pub = boundSeedY (ks j).Y_pub) := by
          intro k0 hnc
          by_cases hks : NoKeyCollision ks
          · by_cases hs : ∃ j : Fin n, k0.seed = (ks j).seed
            · exact Or.inr (Or.inl hs)
            · by_cases hb : ∃ j : Fin n, boundSeedY k0.Y_pub = boundSeedY (ks j).Y_pub
              · exact Or.inr (Or.inr hb)
              · exfalso; apply hnc
                refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
                · cases i using Fin.cases with
                  | zero =>
                    cases j using Fin.cases with
                    | zero => exact absurd rfl hij
                    | succ j' => exact fun heq => hs ⟨j', heq⟩
                  | succ i' =>
                    cases j using Fin.cases with
                    | zero => exact fun heq => hs ⟨i', heq.symm⟩
                    | succ j' => exact hks.1 i' j' (fun h => hij (congrArg Fin.succ h))
                · cases i using Fin.cases with
                  | zero =>
                    cases j using Fin.cases with
                    | zero => exact absurd rfl hij
                    | succ j' => exact fun heq => hb ⟨j', heq⟩
                  | succ i' =>
                    cases j using Fin.cases with
                    | zero => exact fun heq => hb ⟨i', heq.symm⟩
                    | succ j' => exact hks.2 i' j' (fun h => hij (congrArg Fin.succ h))
          · exact Or.inl hks
        let P_ks : Option UserKey → Prop := fun optK0 =>
          match optK0 with
          | none => False
          | some _ => ¬ NoKeyCollision ks
        let P_seed : Option UserKey → Prop := fun optK0 =>
          match optK0 with
          | none => False
          | some k0 => ∃ j : Fin n, k0.seed = (ks j).seed
        let P_bs : Option UserKey → Prop := fun optK0 =>
          match optK0 with
          | none => False
          | some k0 => ∃ j : Fin n, boundSeedY k0.Y_pub = boundSeedY (ks j).Y_pub
        have hpt0 : expect (sampleUserKey p maxWotsCtr) (fun optK0 =>
              match optK0, some ks with
              | some k0, some ks => @ite NNQ (¬ NoKeyCollision (finCons k0 ks)) (Classical.propDecidable _) 1 0
              | _, _ => 0) =
            expect (sampleUserKey p maxWotsCtr) (fun optK0 =>
              match optK0 with
              | none => (0 : NNQ)
              | some k0 => @ite NNQ (¬ NoKeyCollision (finCons k0 ks)) (Classical.propDecidable _) 1 0) :=
          expect_congr _ fun optK0 => by cases optK0 <;> rfl
        have hpt : expect (sampleUserKey p maxWotsCtr) (fun optK0 =>
              match optK0 with
              | none => (0 : NNQ)
              | some k0 => @ite NNQ (¬ NoKeyCollision (finCons k0 ks)) (Classical.propDecidable _) 1 0) ≤
            prob (sampleUserKey p maxWotsCtr) (fun optK0 => P_ks optK0 ∨ (P_seed optK0 ∨ P_bs optK0)) := by
          unfold prob
          refine expect_le _ fun optK0 => ?_
          cases optK0 with
          | none => exact zero_le _
          | some k0 =>
            dsimp only
            by_cases h : ¬ NoKeyCollision (finCons k0 ks)
            · rw [ite_eq_left h]
              have hr : P_ks (some k0) ∨ (P_seed (some k0) ∨ P_bs (some k0)) := himp k0 h
              rw [ite_eq_left hr]; exact le_refl 1
            · rw [ite_eq_right h]; exact zero_le _
        rw [hpt0]
        refine le_trans hpt ?_
        have hub1 := prob_or_le (sampleUserKey p maxWotsCtr) P_ks (fun opt => P_seed opt ∨ P_bs opt)
        have hub2 := prob_or_le (sampleUserKey p maxWotsCtr) P_seed P_bs
        have hconst : prob (sampleUserKey p maxWotsCtr) P_ks ≤
            @ite NNQ (¬ NoKeyCollision ks) (Classical.propDecidable _) 1 0 := by
          by_cases h : ¬ NoKeyCollision ks
          · rw [ite_eq_left h]; exact prob_le_one _ _
          · rw [ite_eq_right h]
            have hz : prob (sampleUserKey p maxWotsCtr) P_ks = 0 := by
              unfold prob
              refine (expect_congr _ fun opt => ?_).trans (expect_zero _)
              cases opt with
              | none => dsimp only [P_ks]; exact ite_eq_right (fun hf : False => hf)
              | some _ => dsimp only [P_ks]; exact ite_eq_right h
            rw [hz]; exact le_refl 0
        refine le_trans hub1 ?_
        dsimp only
        rw [add_assoc]
        exact add_le_add hconst hub2
    refine le_trans (hle_of_eq ?_) (le_trans hsplit ?_)
    · refine (expect_congr (sampleUserKey p maxWotsCtr) fun optK0 => ?_).trans (expect_swap ..)
      cases optK0 with
      | none => simp [prob_pure, expect_zero]
      | some k0 =>
        rw [prob_bind]
        refine expect_congr (sampleUserKeys p maxWotsCtr n) fun optKs => ?_
        cases optKs <;> simp [prob_pure]
    have hpt2 : ∀ optKs : Option (Fin n → UserKey),
        (match optKs with
          | none => (0 : NNQ)
          | some ks =>
            @ite NNQ (¬ NoKeyCollision ks) (Classical.propDecidable _) 1 0 +
            prob (sampleUserKey p maxWotsCtr) (fun | none => False | some k0 => ∃ j : Fin n, k0.seed = (ks j).seed) +
            prob (sampleUserKey p maxWotsCtr) (fun | none => False | some k0 => ∃ j : Fin n, boundSeedY k0.Y_pub = boundSeedY (ks j).Y_pub)) ≤
        @ite NNQ (match optKs with | none => False | some ks => ¬ NoKeyCollision ks) (Classical.propDecidable _) 1 0 +
        ofFrac (2 * n) (2 ^ 128) (Nat.two_pow_pos 128) := by
      intro optKs
      cases optKs with
      | none => simp only [ite_false]; exact zero_le _
      | some ks =>
        have hseed_ub : prob (sampleUserKey p maxWotsCtr)
            (fun | none => False | some k0 => ∃ j : Fin n, k0.seed = (ks j).seed) ≤
            ofFrac n (2 ^ 128) (Nat.two_pow_pos 128) := by
          have h1 : prob (sampleUserKey p maxWotsCtr)
                (fun | none => False | some k0 => ∃ j : Fin n, k0.seed = (ks j).seed) ≤
              prob (sampleUserKey p maxWotsCtr)
                (fun opt => ∃ j ∈ List.finRange n, match opt with | none => False | some k0 => k0.seed = (ks j).seed) :=
            prob_mono _ fun opt h => by
              cases opt with
              | none => exact False.elim h
              | some k0 => obtain ⟨j, hj⟩ := h; exact ⟨j, List.mem_finRange j, hj⟩
          refine le_trans h1 ?_
          have h2 := prob_exists_list_le (sampleUserKey p maxWotsCtr) (List.finRange n)
            (fun j opt => match opt with | none => False | some k0 => k0.seed = (ks j).seed)
            (ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128))
            (fun j _ => prob_sampleUserKey_seed_eq_le p maxWotsCtr (ks j).seed)
          refine le_trans h2 ?_
          rw [List.length_finRange]
          change ofFrac n 1 _ * ofFrac 1 (2 ^ 128) _ ≤ _
          rw [mul_ofFrac, NNQ.le_iff]; simp
        have hbs_ub : prob (sampleUserKey p maxWotsCtr)
            (fun | none => False | some k0 => ∃ j : Fin n, boundSeedY k0.Y_pub = boundSeedY (ks j).Y_pub) ≤
            ofFrac n (2 ^ 128) (Nat.two_pow_pos 128) := by
          have h1 : prob (sampleUserKey p maxWotsCtr)
                (fun | none => False | some k0 => ∃ j : Fin n, boundSeedY k0.Y_pub = boundSeedY (ks j).Y_pub) ≤
              prob (sampleUserKey p maxWotsCtr)
                (fun opt => ∃ j ∈ List.finRange n, match opt with | none => False | some k0 => boundSeedY k0.Y_pub = boundSeedY (ks j).Y_pub) :=
            prob_mono _ fun opt h => by
              cases opt with
              | none => exact False.elim h
              | some k0 => obtain ⟨j, hj⟩ := h; exact ⟨j, List.mem_finRange j, hj⟩
          refine le_trans h1 ?_
          have h2 := prob_exists_list_le (sampleUserKey p maxWotsCtr) (List.finRange n)
            (fun j opt => match opt with | none => False | some k0 => boundSeedY k0.Y_pub = boundSeedY (ks j).Y_pub)
            (ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128))
            (fun j _ => prob_sampleUserKey_boundSeed_eq_le p maxWotsCtr (boundSeedY (ks j).Y_pub))
          refine le_trans h2 ?_
          rw [List.length_finRange]
          change ofFrac n 1 _ * ofFrac 1 (2 ^ 128) _ ≤ _
          rw [mul_ofFrac, NNQ.le_iff]; simp
        dsimp only
        rw [add_assoc]
        refine add_le_add (le_refl _) (le_trans (add_le_add hseed_ub hbs_ub) ?_)
        rw [add_ofFrac_same, show n + n = 2 * n by omega]; exact le_refl _
    refine le_trans (expect_le (sampleUserKeys p maxWotsCtr n) hpt2) ?_
    rw [expect_add, expect_const]
    have hih := prob_keyCollision_le p maxWotsCtr n
    refine le_trans (add_le_add hih (le_refl _)) ?_
    rw [add_ofFrac_same, le_iff]
    refine Nat.mul_le_mul_right _ ?_
    have hnat : n * (n - 1) + 2 * n = (n + 1) * n := by
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
        omega
    simp only [Nat.add_sub_cancel]; omega

/-- Probability that any of the `U` users' WOTS+C counter searches exhausts `maxWotsCtr`. -/
theorem prob_sampleUserKeys_none_le (p : Params) (maxWotsCtr : Nat) :
    ∀ (U : Nat),
      prob (sampleUserKeys p maxWotsCtr U) (·.isNone = true) ≤
        ofNat U * prob (samplePubWithWotsCtr p maxWotsCtr) (·.isNone = true)
  | 0 => by simp [sampleUserKeys, prob_pure]; exact zero_le _
  | n + 1 => by
    unfold sampleUserKeys
    rw [prob_bind]
    have h1 : expect (sampleUserKey p maxWotsCtr) (fun opt =>
          prob (match opt with
            | none => .pure none
            | some k0 =>
              .bind (sampleUserKeys p maxWotsCtr n) fun
                | none => .pure none
                | some ks => .pure (some (finCons k0 ks)))
            (·.isNone = true)) ≤
        prob (sampleUserKey p maxWotsCtr) (·.isNone = true) +
        prob (sampleUserKeys p maxWotsCtr n) (·.isNone = true) := by
      have hpt : ∀ opt : Option UserKey,
          prob (match opt with
            | none => .pure none
            | some k0 =>
              .bind (sampleUserKeys p maxWotsCtr n) fun
                | none => .pure none
                | some ks => .pure (some (finCons k0 ks)))
            (·.isNone = true) ≤
          @ite NNQ (opt.isNone = true) (Classical.propDecidable _) 1 0 +
          prob (sampleUserKeys p maxWotsCtr n) (·.isNone = true) := fun opt => by
        cases opt with
        | none =>
          simp only [prob_pure, Option.isNone_none, ↓reduceIte]
          have := add_le_add (le_refl (1 : NNQ)) (zero_le (prob (sampleUserKeys p maxWotsCtr n) (·.isNone = true)))
          rwa [add_zero] at this
        | some k0 =>
          simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, zero_add, prob_bind]
          unfold prob
          refine expect_le _ fun optKs => ?_
          cases optKs <;> simp [expect_pure] <;> exact le_refl _
      refine le_trans (expect_le _ hpt) ?_
      rw [expect_add, expect_const]; exact le_refl _
    have hone : prob (sampleUserKey p maxWotsCtr) (·.isNone = true) =
        prob (samplePubWithWotsCtr p maxWotsCtr) (·.isNone = true) := by
      unfold sampleUserKey
      rw [prob_bind, ← expect_const unifSecret (prob (samplePubWithWotsCtr p maxWotsCtr) (·.isNone = true))]
      refine expect_congr unifSecret fun seed => ?_
      rw [prob_bind]
      unfold prob
      refine expect_congr (samplePubWithWotsCtr p maxWotsCtr) fun opt => ?_
      cases opt with
      | none => simp [expect_pure]
      | some triple =>
        rcases triple with ⟨Y_pub, wctr, rejWots⟩
        simp [expect_bind, expect_pure, expect_zero]
    refine le_trans h1 ?_
    rw [hone]
    refine le_trans (add_le_add (le_refl _) (prob_sampleUserKeys_none_le p maxWotsCtr n)) ?_
    have hsucc : ofNat (n + 1) = 1 + ofNat n := by
      change ofFrac (n + 1) 1 _ = ofFrac 1 1 _ + ofFrac n 1 _
      rw [add_ofFrac_same, Nat.add_comm]
    rw [hsucc, right_distrib, one_mul]
    exact le_refl _

/-! ## Section 2: Per-user domain partition and shared deterministic oracle -/

/-- Whether a hash input `x` belongs to user `k`'s hash domain: either `bindInput p k.seed`
(byte 16 = 9) or any tweak input under `boundSeedY k.Y_pub` with address type `< 9`. -/
def inUserDomain (p : Params) (k : UserKey) (x : Bytes) : Bool :=
  (x == bindInput p k.seed) ||
  (x.take 16 == boundSeedY k.Y_pub && decide ((x.getD 16 99).toNat < 9))

/-- Whether `x` belongs to any non-target user `v ≠ uStar`'s hash domain. Depends only on `keys v`
for `v ≠ uStar`. -/
def inOtherDomain (p : Params) {U : Nat} (uStar : Fin U) (keys : Fin U → UserKey) (x : Bytes) : Bool :=
  (List.finRange U).any fun v => (v != uStar) && inUserDomain p (keys v) x

private theorem tweakInput_byte16 {seed payload : Bytes} (hs : seed.length = 16) (a : Adrs) :
    ((tweakInput seed a payload).getD 16 99).toNat = a.type % 256 := by
  unfold tweakInput Adrs.encode Adrs.type
  rcases h : a.fields with ⟨ty, layer, index, b7, b8⟩
  have hbe1 : be ty 1 = [UInt8.ofNat (ty % 256)] := rfl
  have h1 : seed ++ (be ty 1 ++ be layer 1 ++ be index 5 ++ be b7 1 ++ be b8 4) ++ payload =
      seed ++ (UInt8.ofNat (ty % 256) :: (be layer 1 ++ be index 5 ++ be b7 1 ++ be b8 4 ++ payload)) := by
    rw [hbe1]; simp [List.append_assoc]
  rw [h1]
  have hget : (seed ++ (UInt8.ofNat (ty % 256) :: (be layer 1 ++ be index 5 ++ be b7 1 ++ be b8 4 ++ payload)))[16]? =
      some (UInt8.ofNat (ty % 256)) := by
    rw [List.getElem?_append_right (by omega), hs, Nat.sub_self, List.getElem?_cons_zero]
  simp only [List.getD, hget, Option.getD_some]
  change (ty % 256) % 256 = ty % 256
  exact Nat.mod_mod ty 256

private theorem adrs_type_lt_9 {a : Adrs} (hne : a ≠ .params) : a.type < 9 := by
  cases a with
  | params => exact absurd rfl hne
  | wotsHash _ _ _ _ | wotsPk _ _ | tree _ _ _ _ | forsTree _ _ _ | wotsDigest _ _
  | msgDigest | wotsPrf _ _ _ | forsPrf _ _ => simp [Adrs.type, Adrs.fields]

private theorem bindInput_byte16 (p : Params) {seed : Bytes} (hs : seed.length = 16) :
    ((bindInput p seed).getD 16 99).toNat = 9 := by
  unfold bindInput
  rw [tweakInput_byte16 hs .params]
  rfl

private theorem bindInput_take16 (p : Params) {seed : Bytes} (hs : seed.length = 16) :
    (bindInput p seed).take 16 = seed := by
  unfold bindInput tweakInput
  rw [List.append_assoc, List.take_left' hs]

private theorem tweakInput_take16 {seed payload : Bytes} (hs : seed.length = 16) (a : Adrs) :
    (tweakInput seed a payload).take 16 = seed := by
  unfold tweakInput
  rw [List.append_assoc, List.take_left' hs]

private theorem bindInput_inUserDomain (p : Params) (k : UserKey) :
    inUserDomain p k (bindInput p k.seed) = true := by
  simp [inUserDomain]

private theorem tweakInput_inUserDomain (p : Params) (k : UserKey) {a : Adrs} (hne : a ≠ .params)
    (payload : Bytes) :
    inUserDomain p k (tweakInput (boundSeedY k.Y_pub) a payload) = true := by
  unfold inUserDomain
  have ht16 : (tweakInput (boundSeedY k.Y_pub) a payload).take 16 = boundSeedY k.Y_pub :=
    tweakInput_take16 (boundSeedY_length k.Y_pub) a
  have hb16 : ((tweakInput (boundSeedY k.Y_pub) a payload).getD 16 99).toNat < 9 := by
    rw [tweakInput_byte16 (boundSeedY_length k.Y_pub) a]
    have hlt := adrs_type_lt_9 hne
    rw [Nat.mod_eq_of_lt (by omega)]; exact hlt
  simp only [ht16, beq_self_eq_true, decide_eq_true hb16, Bool.and_true, Bool.or_true]

/-- Under `NoKeyCollision`, distinct users have disjoint `inUserDomain` sets. -/
private theorem inUserDomain_disjoint {p : Params} {U : Nat} {keys : Fin U → UserKey}
    (hnc : NoKeyCollision keys) (hlen : ∀ i : Fin U, (keys i).seed.length = 16)
    {i j : Fin U} (hne : i ≠ j) {x : Bytes}
    (hi : inUserDomain p (keys i) x = true) :
    inUserDomain p (keys j) x = false := by
  cases hj : inUserDomain p (keys j) x with
  | false => rfl
  | true =>
    exfalso
    unfold inUserDomain at hi hj
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi hj
    rcases hi with rfl | ⟨ht_i, hb_i⟩
    · rcases hj with heq | ⟨_, hb_j⟩
      · have := congrArg (List.take 16) heq
        rw [bindInput_take16 p (hlen i), bindInput_take16 p (hlen j)] at this
        exact hnc.1 i j hne this
      · rw [bindInput_byte16 p (hlen i)] at hb_j; omega
    · rcases hj with rfl | ⟨ht_j, _⟩
      · rw [bindInput_byte16 p (hlen j)] at hb_i; omega
      · exact hnc.2 i j hne (ht_i.symm.trans ht_j)

private theorem inUserDomain_not_inOtherDomain {p : Params} {U : Nat} {keys : Fin U → UserKey}
    (hnc : NoKeyCollision keys) (hlen : ∀ i : Fin U, (keys i).seed.length = 16)
    {uStar : Fin U} {x : Bytes} (hu : inUserDomain p (keys uStar) x = true) :
    inOtherDomain p uStar keys x = false := by
  unfold inOtherDomain
  rw [List.any_eq_false]
  intro v _
  simp only [Bool.and_eq_true, bne_iff_ne, not_and]
  intro hne hin
  have := inUserDomain_disjoint hnc hlen hne.symm hu
  rw [this] at hin; cases hin

private theorem inUserDomain_of_ne_inOtherDomain {p : Params} {U : Nat} {keys : Fin U → UserKey}
    {uStar i : Fin U} (hne : i ≠ uStar) {x : Bytes} (hi : inUserDomain p (keys i) x = true) :
    inOtherDomain p uStar keys x = true := by
  unfold inOtherDomain
  rw [List.any_eq_true]
  exact ⟨i, List.mem_finRange i, by simp [hne, hi]⟩

/-- Invariant on per-user `signed` lists: every entry belongs to user `k`'s domain. -/
def SignedInUserDomain (p : Params) (k : UserKey) (signed : List (Bytes × Vector UInt8 32)) : Prop :=
  ∀ kv ∈ signed, inUserDomain p k kv.1 = true

private theorem validRejWots_signedInUserDomain {p : Params} {k : UserKey}
    (hrej : ValidRejWots p k.Y_pub k.wctr k.rejWots) :
    SignedInUserDomain p k k.rejWots := by
  intro kv hkv
  obtain ⟨⟨j, g, c, -, -, -, -, hu⟩, -⟩ := hrej.2 kv hkv
  rw [hu]
  exact tweakInput_inUserDomain p k (fun h => by cases h) _

private theorem honestInputY_inUserDomain {p : Params} (k : UserKey) (a : Adrs) :
    inUserDomain p k (honestInputY p k.seed k.skSeed k.Y_pub k.Y_sec k.wctr a) = true := by
  cases a with
  | params => exact bindInput_inUserDomain p k
  | wotsHash _ _ _ _ | wotsPk _ _ | tree _ _ _ _ | forsTree _ _ _ | wotsDigest _ _
  | msgDigest | wotsPrf _ _ _ | forsPrf _ _ =>
    exact tweakInput_inUserDomain p k (fun h => by cases h) _

private theorem detReal_some_inUserDomain {p : Params} (hv : p.Valid) {k : UserKey}
    (hseed : k.seed.length = 16) {signed : List (Bytes × Vector UInt8 32)}
    (hsig : SignedInUserDomain p k signed) {x : Bytes} {v : Vector UInt8 32}
    (h : detReal p k.seed k.skSeed k.Y_pub k.Y_sec k.wctr signed x = some v) :
    inUserDomain p k x = true := by
  unfold detReal at h
  cases hl : lookupHonest p k.seed k.skSeed k.Y_pub k.Y_sec k.wctr x with
  | some w =>
    obtain ⟨a, _, hx, _⟩ := (lookupHonest_eq_some_iff hv hseed).mp hl
    rw [hx]; exact honestInputY_inUserDomain k a
  | none =>
    rw [hl] at h
    exact hsig (x, v) (lookupAssoc_eq_some_mem h)

/-- Single shared deterministic oracle across all `U` users. -/
def detMulti (p : Params) {U : Nat} (keys : Fin U → UserKey)
    (signeds : Fin U → List (Bytes × Vector UInt8 32)) (x : Bytes) : Option (Vector UInt8 32) :=
  (List.finRange U).findSome? fun i =>
    detReal p (keys i).seed (keys i).skSeed (keys i).Y_pub (keys i).Y_sec (keys i).wctr (signeds i) x

/-- Deterministic oracle restricted to non-target users `v ≠ uStar`. -/
def detOther (p : Params) {U : Nat} (uStar : Fin U) (keys : Fin U → UserKey)
    (signeds : Fin U → List (Bytes × Vector UInt8 32)) (x : Bytes) : Option (Vector UInt8 32) :=
  (List.finRange U).findSome? fun i =>
    if i == uStar then none
    else detReal p (keys i).seed (keys i).skSeed (keys i).Y_pub (keys i).Y_sec (keys i).wctr (signeds i) x

private theorem findSome?_eq_unique {α β : Type} {xs : List α} {f : α → Option β} {a : α}
    (ha : a ∈ xs) (hother : ∀ b ∈ xs, b ≠ a → f b = none) :
    xs.findSome? f = f a := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.findSome?_cons]
    by_cases hxa : x = a
    · subst hxa
      cases hfx : f x with
      | some v => rfl
      | none =>
        dsimp only
        by_cases hmem : x ∈ xs
        · exact (ih hmem (fun b hb hne => hother b (List.mem_cons_of_mem _ hb) hne)).trans hfx
        · have hall : ∀ b ∈ xs, f b = none := fun b hb =>
            hother b (List.mem_cons_of_mem _ hb) (fun heq => hmem (heq ▸ hb))
          have hnone : xs.findSome? f = none := by
            rw [List.findSome?_eq_none_iff]; exact hall
          exact hnone
    · rw [hother x (List.mem_cons_self ..) hxa]
      have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      exact ih ha' (fun b hb hne => hother b (List.mem_cons_of_mem _ hb) hne)

private theorem detMulti_eq_detReal_of_not_other {p : Params} (hv : p.Valid) {U : Nat}
    {keys : Fin U → UserKey} (hlen : ∀ i : Fin U, (keys i).seed.length = 16)
    {signeds : Fin U → List (Bytes × Vector UInt8 32)}
    (hsig : ∀ i : Fin U, SignedInUserDomain p (keys i) (signeds i))
    {uStar : Fin U} {x : Bytes} (hnot : inOtherDomain p uStar keys x = false) :
    detMulti p keys signeds x =
      detReal p (keys uStar).seed (keys uStar).skSeed (keys uStar).Y_pub (keys uStar).Y_sec
        (keys uStar).wctr (signeds uStar) x := by
  unfold detMulti
  refine findSome?_eq_unique (List.mem_finRange uStar) fun i _ hne => ?_
  cases h : detReal p (keys i).seed (keys i).skSeed (keys i).Y_pub (keys i).Y_sec (keys i).wctr (signeds i) x with
  | none => rfl
  | some v =>
    have hin := detReal_some_inUserDomain hv (hlen i) (hsig i) h
    have hot := inUserDomain_of_ne_inOtherDomain (uStar := uStar) hne hin
    rw [hnot] at hot; cases hot

private theorem detMulti_eq_detOther_of_other {p : Params} (hv : p.Valid) {U : Nat}
    {keys : Fin U → UserKey} (hnc : NoKeyCollision keys) (hlen : ∀ i : Fin U, (keys i).seed.length = 16)
    {signeds : Fin U → List (Bytes × Vector UInt8 32)}
    (hsig : ∀ i : Fin U, SignedInUserDomain p (keys i) (signeds i))
    {uStar : Fin U} {x : Bytes} (hot : inOtherDomain p uStar keys x = true) :
    detMulti p keys signeds x = detOther p uStar keys signeds x := by
  unfold detMulti detOther
  have hnone_star : detReal p (keys uStar).seed (keys uStar).skSeed (keys uStar).Y_pub
      (keys uStar).Y_sec (keys uStar).wctr (signeds uStar) x = none := by
    cases h : detReal p (keys uStar).seed (keys uStar).skSeed (keys uStar).Y_pub
        (keys uStar).Y_sec (keys uStar).wctr (signeds uStar) x with
    | none => rfl
    | some v =>
      have hin := detReal_some_inUserDomain hv (hlen uStar) (hsig uStar) h
      have hno := inUserDomain_not_inOtherDomain hnc hlen hin
      rw [hot] at hno; cases hno
  have hcongr : ∀ xs : List (Fin U),
      xs.findSome? (fun i => detReal p (keys i).seed (keys i).skSeed (keys i).Y_pub (keys i).Y_sec (keys i).wctr (signeds i) x) =
      xs.findSome? (fun i => if i == uStar then none else detReal p (keys i).seed (keys i).skSeed (keys i).Y_pub (keys i).Y_sec (keys i).wctr (signeds i) x) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.findSome?_cons]
      by_cases hi : i = uStar
      · subst hi; simp [hnone_star, ih]
      · simp [hi, ih]
  exact hcongr (List.finRange U)

private theorem detOther_congr_update {p : Params} {U : Nat} {uStar : Fin U}
    {keys1 keys2 : Fin U → UserKey} (hk : ∀ v, v ≠ uStar → keys1 v = keys2 v)
    {s1 s2 : Fin U → List (Bytes × Vector UInt8 32)} (hs : ∀ v, v ≠ uStar → s1 v = s2 v)
    (x : Bytes) :
    detOther p uStar keys1 s1 x = detOther p uStar keys2 s2 x := by
  unfold detOther
  have hcongr : ∀ xs : List (Fin U),
      xs.findSome? (fun i => if i == uStar then none else detReal p (keys1 i).seed (keys1 i).skSeed (keys1 i).Y_pub (keys1 i).Y_sec (keys1 i).wctr (s1 i) x) =
      xs.findSome? (fun i => if i == uStar then none else detReal p (keys2 i).seed (keys2 i).skSeed (keys2 i).Y_pub (keys2 i).Y_sec (keys2 i).wctr (s2 i) x) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.findSome?_cons]
      by_cases hi : i = uStar
      · subst hi; simp only [beq_self_eq_true, ↓reduceIte, ih]
      · simp only [beq_false_of_ne hi, Bool.false_eq_true, ↓reduceIte, hk i hi, hs i hi, ih]
  exact hcongr (List.finRange U)

private theorem inOtherDomain_congr {p : Params} {U : Nat} {uStar : Fin U}
    {keys1 keys2 : Fin U → UserKey} (hk : ∀ v, v ≠ uStar → keys1 v = keys2 v) (x : Bytes) :
    inOtherDomain p uStar keys1 x = inOtherDomain p uStar keys2 x := by
  unfold inOtherDomain
  have hcongr : ∀ xs : List (Fin U),
      xs.any (fun v => (v != uStar) && inUserDomain p (keys1 v) x) =
      xs.any (fun v => (v != uStar) && inUserDomain p (keys2 v) x) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.any_cons]
      by_cases hi : i = uStar
      · subst hi; simp [ih]
      · have hne : (i != uStar) = true := bne_iff_ne.mpr hi
        rw [hne, Bool.true_and, Bool.true_and, hk i hi, ih]
  exact hcongr (List.finRange U)

/-! ## Section 3: Multi-user adversary and shared-oracle games -/

/-- An adaptive multi-user SUF-CMA adversary against `U` keys, making at most `Q`
queries to the shared lazy oracle and at most `qs i` signing queries to user `i : Fin U`. -/
inductive MultiAdv (U : Nat) : Nat → (Fin U → Nat) → Type where
  | output {Q : Nat} {qs : Fin U → Nat} (u : Fin U) (ctx msg sig : Bytes) : MultiAdv U Q qs
  | hashQuery {Q : Nat} {qs : Fin U → Nat} (x : Bytes) (k : Vector UInt8 32 → MultiAdv U Q qs) :
      MultiAdv U (Q + 1) qs
  | signQuery {Q : Nat} {qs : Fin U → Nat} (i : Fin U) (ctx msg : Bytes) (hi : 0 < qs i)
      (k : Option SigParts → MultiAdv U Q (fun j => if j = i then qs j - 1 else qs j)) :
      MultiAdv U Q qs

/-- State produced at the end of a multi-user adversary's interaction. -/
structure MultiGameState (U : Nat) where
  targetUser : Fin U
  ctx : Bytes
  msg : Bytes
  sig : Bytes
  entries : Fin U → List SignedEntry
  caches : Fin U → List (Bytes × Bytes × Option SigParts)
  signeds : Fin U → List (Bytes × Vector UInt8 32)
  tbl : List (Bytes × Vector UInt8 32)

/-- Run a multi-user adversary against `U` keys with the combined oracle `(detMulti, tbl)`, with
real bounded message-counter searches `0 .. maxMsgCtr - 1` and per-user message caches. -/
def runAdvMulti (p : Params) {U : Nat} (keys : Fin U → UserKey) (maxMsgCtr : Nat) :
    ∀ {Q : Nat} {qs : Fin U → Nat}, MultiAdv U Q qs →
      (Fin U → List SignedEntry) →
      (Fin U → List (Bytes × Bytes × Option SigParts)) →
      (Fin U → List (Bytes × Vector UInt8 32)) →
      List (Bytes × Vector UInt8 32) →
      Dist (MultiGameState U)
  | _, _, .output u ctx msg sig, entries, caches, signeds, tbl =>
    .pure ⟨u, ctx, msg, sig, entries, caches, signeds, tbl⟩
  | _, _, .hashQuery x k, entries, caches, signeds, tbl =>
    match totalLookup (detMulti p keys signeds) tbl x with
    | some v => runAdvMulti p keys maxMsgCtr (k v) entries caches signeds tbl
    | none =>
      .bind unifDigestVec fun v =>
      runAdvMulti p keys maxMsgCtr (k v) entries caches signeds ((x, v) :: tbl)
  | _, _, .signQuery i ctx msg _ k, entries, caches, signeds, tbl =>
    if ctx.length ≤ 255 then
      match lookupCache (caches i) ctx msg with
      | some res => runAdvMulti p keys maxMsgCtr (k res) entries caches signeds tbl
      | none =>
        .bind unifSecret fun r =>
        .bind (searchMsgCtr p (boundSeedY (keys i).Y_pub) (pkRootY p (keys i).Y_pub) r ctx msg
            (fun s_i => detMulti p keys (fun j => if j = i then s_i else signeds j))
            tbl 0 maxMsgCtr (signeds i)) fun res =>
        let signeds' := fun j => if j = i then res.2 else signeds j
        match res.1 with
        | some (ctr, v) =>
          let parts := signY p (keys i).Y_pub (keys i).Y_sec (keys i).wctr r ctr v.toList
          let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
          let entries' := fun j => if j = i then entry :: entries i else entries j
          let caches' := fun j => if j = i then (ctx, msg, some parts) :: caches i else caches j
          runAdvMulti p keys maxMsgCtr (k (some parts)) entries' caches' signeds' tbl
        | none =>
          let caches' := fun j => if j = i then (ctx, msg, none) :: caches i else caches j
          runAdvMulti p keys maxMsgCtr (k none) entries caches' signeds' tbl
    else
      runAdvMulti p keys maxMsgCtr (k none) entries caches signeds tbl

/-- Multi-user SUF-CMA experiment for `U` keys with independently sampled key tables and a shared
lazy oracle.
Returns `false` if any user's WOTS+C counter search fails; otherwise the adversary wins if
`BSlhDsa128.verify` accepts its output `(ctx*, msg*, sig*)` under the chosen target key `u*` on
the shared oracle and user `u*` never signed `(ctx*, msg*, sig*)`. -/
def sufCmaGameMultiUser (p : Params) (U maxWotsCtr maxMsgCtr Q : Nat) (qs : Fin U → Nat)
    (M : (Fin U → Bytes) → MultiAdv U Q qs) : Dist Bool :=
  .bind (sampleUserKeys p maxWotsCtr U) fun
    | none => .pure false
    | some keys =>
      .bind (runAdvMulti p keys maxMsgCtr (M (fun i => (keys i).pk p))
          (fun _ => []) (fun _ => []) (fun i => (keys i).rejWots) []) fun st =>
      let u := st.targetUser
      .bind (finishVerify p (keys u).seed (pkRootY p (keys u).Y_pub)
          (detMulti p keys st.signeds) st.ctx st.msg st.sig st.tbl) fun vr =>
      .pure (vr.ok && isFreshForgery (st.entries u) st.ctx st.msg st.sig)

/-- Stronger multi-user SUF-CMA game that automatically awards a win (`true`) whenever any two of
the `U` users collide on `PK.seed` or `PK.seed′` (`¬ NoKeyCollision keys`). This game dominates
`sufCmaGameMultiUser`; correspondence to ordinary shared-oracle key generation is not established
here. -/
def sufCmaGameMultiUserOrCollision (p : Params) (U maxWotsCtr maxMsgCtr Q : Nat) (qs : Fin U → Nat)
    (M : (Fin U → Bytes) → MultiAdv U Q qs) : Dist Bool :=
  .bind (sampleUserKeys p maxWotsCtr U) fun
    | none => .pure false
    | some keys =>
      if noKeyCollisionBool keys then
        .bind (runAdvMulti p keys maxMsgCtr (M (fun i => (keys i).pk p))
            (fun _ => []) (fun _ => []) (fun i => (keys i).rejWots) []) fun st =>
        let u := st.targetUser
        .bind (finishVerify p (keys u).seed (pkRootY p (keys u).Y_pub)
            (detMulti p keys st.signeds) st.ctx st.msg st.sig st.tbl) fun vr =>
        .pure (vr.ok && isFreshForgery (st.entries u) st.ctx st.msg st.sig)
      else
        .pure true

theorem sufCmaGameMultiUser_le_orCollision (p : Params) (U maxWotsCtr maxMsgCtr Q : Nat)
    (qs : Fin U → Nat) (M : (Fin U → Bytes) → MultiAdv U Q qs) :
    prob (sufCmaGameMultiUser p U maxWotsCtr maxMsgCtr Q qs M) (· = true) ≤
      prob (sufCmaGameMultiUserOrCollision p U maxWotsCtr maxMsgCtr Q qs M) (· = true) := by
  unfold sufCmaGameMultiUser sufCmaGameMultiUserOrCollision
  rw [prob_bind, prob_bind]
  refine expect_le (sampleUserKeys p maxWotsCtr U) fun opt => ?_
  cases opt with
  | none => exact le_refl _
  | some keys =>
    dsimp only
    cases hnc : noKeyCollisionBool keys with
    | true => rw [ite_eq_left rfl]; exact le_refl _
    | false =>
      rw [ite_eq_right (by decide), prob_pure, ite_eq_left rfl]
      exact prob_le_one _ _

/-! ## Section 4: Zero-extra-query tape reduction to single-user `sufCmaGameUniformPub` -/

/-- Sample `n` i.i.d. draws from `d`. -/
def sampleList {α : Type} : Nat → Dist α → Dist (List α)
  | 0, _ => .pure []
  | n + 1, d =>
    .bind d fun x =>
    .bind (sampleList n d) fun xs =>
    .pure (x :: xs)

/-- One signing-query random coin package `(r, msgTape)` for simulating a non-target user locally. -/
def sampleSignCoin (maxMsgCtr : Nat) : Dist (Bytes × List (Vector UInt8 32)) :=
  .bind unifSecret fun r =>
  .bind (sampleList maxMsgCtr unifDigestVec) fun mt =>
  .pure (r, mt)

/-- Pure version of `searchMsgCtr` consuming one `Vector UInt8 32` per counter step from a fixed
length-`rem` tape (unused entries on cache hits or early termination are simply discarded). -/
def searchMsgCtrTape (p : Params) (seed' root r ctx msg : Bytes)
    (detLookup : List (Bytes × Vector UInt8 32) → Bytes → Option (Vector UInt8 32))
    (tbl : List (Bytes × Vector UInt8 32)) :
    Nat → Nat → List (Bytes × Vector UInt8 32) → List (Vector UInt8 32) →
    Option (Bytes × Vector UInt8 32) × List (Bytes × Vector UInt8 32)
  | _, 0, signed, _ => (none, signed)
  | c, rem + 1, signed, tape =>
    let ctr := be c 4
    let u := msgInput seed' root r ctx msg ctr
    match tape with
    | [] => (none, signed)
    | v :: rest =>
      match totalLookup (detLookup signed) tbl u with
      | some w =>
        if zeroOK p w.toList then
          (some (ctr, w), signed)
        else
          searchMsgCtrTape p seed' root r ctx msg detLookup tbl (c + 1) rem signed rest
      | none =>
        let signed' := (u, v) :: signed
        if zeroOK p v.toList then
          (some (ctr, v), signed')
        else
          searchMsgCtrTape p seed' root r ctx msg detLookup tbl (c + 1) rem signed' rest

private theorem searchMsgCtr_eq_tape (p : Params) (seed' root r ctx msg : Bytes)
    (detLookup : List (Bytes × Vector UInt8 32) → Bytes → Option (Vector UInt8 32))
    (tbl : List (Bytes × Vector UInt8 32)) :
    ∀ (rem c : Nat) (signed : List (Bytes × Vector UInt8 32))
      (F : Option (Bytes × Vector UInt8 32) × List (Bytes × Vector UInt8 32) → NNQ),
      expect (searchMsgCtr p seed' root r ctx msg detLookup tbl c rem signed) F =
      expect (sampleList rem unifDigestVec) fun tape =>
        F (searchMsgCtrTape p seed' root r ctx msg detLookup tbl c rem signed tape)
  | 0, c, signed, F => by simp [searchMsgCtr, searchMsgCtrTape, sampleList, expect_pure]
  | rem + 1, c, signed, F => by
    rw [searchMsgCtr, sampleList, expect_bind]
    dsimp only
    cases hlu : totalLookup (detLookup signed) tbl (msgInput seed' root r ctx msg (be c 4)) with
    | some w =>
      dsimp only
      cases hz : zeroOK p w.toList with
      | true =>
        rw [ite_eq_left rfl, expect_pure]
        have h1 : ∀ v : Vector UInt8 32,
            expect (.bind (sampleList rem unifDigestVec) fun xs => .pure (v :: xs))
              (fun tape => F (searchMsgCtrTape p seed' root r ctx msg detLookup tbl c (rem + 1) signed tape)) =
            F (some (be c 4, w), signed) := fun v => by
          rw [expect_bind]
          calc expect (sampleList rem unifDigestVec) _
              = expect (sampleList rem unifDigestVec) (fun _ => F (some (be c 4, w), signed)) :=
                expect_congr _ fun rest => by
                  rw [expect_pure]; simp only [searchMsgCtrTape, hlu, hz, ↓reduceIte]
            _ = F (some (be c 4, w), signed) := expect_const _ _
        rw [expect_congr unifDigestVec h1, expect_const]
      | false =>
        rw [ite_eq_right (by decide)]
        rw [searchMsgCtr_eq_tape p seed' root r ctx msg detLookup tbl rem (c + 1) signed F]
        rw [← expect_const unifDigestVec (expect (sampleList rem unifDigestVec) _)]
        refine expect_congr unifDigestVec fun v => ?_
        rw [expect_bind]
        refine expect_congr (sampleList rem unifDigestVec) fun rest => ?_
        rw [expect_pure]; simp only [searchMsgCtrTape, hlu, hz, Bool.false_eq_true, ↓reduceIte]
    | none =>
      dsimp only
      rw [expect_bind]
      refine expect_congr unifDigestVec fun v => ?_
      rw [expect_bind]
      cases hz : zeroOK p v.toList with
      | true =>
        rw [ite_eq_left rfl, expect_pure]
        calc F (some (be c 4, v), (msgInput seed' root r ctx msg (be c 4), v) :: signed)
            = expect (sampleList rem unifDigestVec) (fun _ =>
                F (some (be c 4, v), (msgInput seed' root r ctx msg (be c 4), v) :: signed)) :=
              (expect_const _ _).symm
          _ = _ := expect_congr _ fun rest => by
              rw [expect_pure]; simp only [searchMsgCtrTape, hlu, hz, ↓reduceIte]
      | false =>
        rw [ite_eq_right (by decide)]
        rw [searchMsgCtr_eq_tape p seed' root r ctx msg detLookup tbl rem (c + 1)
          ((msgInput seed' root r ctx msg (be c 4), v) :: signed) F]
        refine expect_congr (sampleList rem unifDigestVec) fun rest => ?_
        rw [expect_pure]; simp only [searchMsgCtrTape, hlu, hz, Bool.false_eq_true, ↓reduceIte]

/-- Weaken the hash-query budget of a single-user `Adv` by 1 without changing execution. -/
def Adv.weakenQ : ∀ {Q q : Nat}, Adv Q q → Adv (Q + 1) q
  | _, _, .output ctx msg sig => .output ctx msg sig
  | _, _, .hashQuery u k => .hashQuery u fun v => (k v).weakenQ
  | _, _, .signQuery ctx msg k => .signQuery ctx msg fun opt => (k opt).weakenQ

private theorem runAdvRealMsgCtr_weakenQ (p : Params) (seed skSeed : Bytes)
    (Y_pub Y_sec : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes) (maxCtr : Nat) :
    ∀ {Q q : Nat} (A : Adv Q q) (entries : List SignedEntry)
      (cache : List (Bytes × Bytes × Option SigParts))
      (signed tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes),
      runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr A.weakenQ entries cache signed tbl advQs =
      runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr A entries cache signed tbl advQs
  | _, _, .output .., _, _, _, _, _ => rfl
  | _, _, .hashQuery u k, entries, cache, signed, tbl, advQs => by
    unfold Adv.weakenQ runAdvRealMsgCtr
    cases totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl u with
    | some v => exact runAdvRealMsgCtr_weakenQ p seed skSeed Y_pub Y_sec wctr maxCtr (k v) ..
    | none =>
      exact congrArg (Dist.bind unifDigestVec) (funext fun v =>
        runAdvRealMsgCtr_weakenQ p seed skSeed Y_pub Y_sec wctr maxCtr (k v) ..)
  | _, _, .signQuery ctx msg k, entries, cache, signed, tbl, advQs => by
    unfold Adv.weakenQ runAdvRealMsgCtr
    split
    · cases lookupCache cache ctx msg with
      | some res => exact runAdvRealMsgCtr_weakenQ p seed skSeed Y_pub Y_sec wctr maxCtr (k res) ..
      | none =>
        refine congrArg (Dist.bind unifSecret) (funext fun r =>
          congrArg (Dist.bind _) (funext fun res => ?_))
        cases res.1 with
        | none => exact runAdvRealMsgCtr_weakenQ p seed skSeed Y_pub Y_sec wctr maxCtr (k none) ..
        | some _ => exact runAdvRealMsgCtr_weakenQ p seed skSeed Y_pub Y_sec wctr maxCtr (k _) ..
    · exact runAdvRealMsgCtr_weakenQ p seed skSeed Y_pub Y_sec wctr maxCtr (k none) ..

/-- Sum of signing query budgets across all non-target users `v ≠ uStar`. -/
def otherSignCap {U : Nat} (uStar : Fin U) (qs : Fin U → Nat) : Nat :=
  (List.finRange U).foldl (fun acc v => if v == uStar then acc else acc + qs v) 0

private theorem otherSignCap_dec {U : Nat} {uStar i : Fin U} (hne : i ≠ uStar)
    {qs : Fin U → Nat} (hi : 0 < qs i) :
    otherSignCap uStar (fun j => if j = i then qs j - 1 else qs j) + 1 = otherSignCap uStar qs := by
  unfold otherSignCap
  have hgen : ∀ (xs : List (Fin U)) (acc : Nat),
      xs.Nodup → i ∈ xs →
      xs.foldl (fun a v => if v == uStar then a else a + (if v = i then qs v - 1 else qs v)) acc + 1 =
      xs.foldl (fun a v => if v == uStar then a else a + qs v) acc := by
    intro xs
    induction xs with
    | nil => intro _ _ h; simp at h
    | cons x xs ih =>
      intro acc hnd hmem
      simp only [List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      by_cases hxi : x = i
      · subst hxi
        have hne' : (x == uStar) = false := beq_false_of_ne hne
        simp only [hne', Bool.false_eq_true, ↓reduceIte]
        have hnot : x ∉ xs := hnd.1
        have hshift : ∀ (ys : List (Fin U)) (a1 a2 : Nat), x ∉ ys →
            a1 + 1 = a2 →
            ys.foldl (fun a v => if v == uStar then a else a + (if v = x then qs v - 1 else qs v)) a1 + 1 =
            ys.foldl (fun a v => if v == uStar then a else a + qs v) a2 := by
          intro ys
          induction ys with
          | nil => intro a1 a2 _ h; exact h
          | cons y ys ihy =>
            intro a1 a2 hny ha
            simp only [List.mem_cons, not_or] at hny
            simp only [List.foldl_cons, ite_eq_right (Ne.symm hny.1)]
            by_cases hy : y = uStar
            · subst hy; simp only [beq_self_eq_true, ↓reduceIte]; exact ihy a1 a2 hny.2 ha
            · simp only [beq_false_of_ne hy, Bool.false_eq_true, ↓reduceIte]
              exact ihy (a1 + qs y) (a2 + qs y) hny.2 (by omega)
        exact hshift xs (acc + (qs x - 1)) (acc + qs x) hnot (by omega)
      · have hmem' : i ∈ xs := (List.mem_cons.mp hmem).resolve_left (Ne.symm hxi)
        simp only [ite_eq_right hxi]
        exact ih _ hnd.2 hmem'
  exact hgen (List.finRange U) 0 (List.nodup_finRange U) (List.mem_finRange i)

private theorem otherSignCap_eq_of_update_star {U : Nat} {uStar : Fin U} {qs : Fin U → Nat} :
    otherSignCap uStar (fun j => if j = uStar then qs j - 1 else qs j) = otherSignCap uStar qs := by
  unfold otherSignCap
  have hgen : ∀ (xs : List (Fin U)) (acc : Nat),
      xs.foldl (fun a v => if v == uStar then a else a + (if v = uStar then qs v - 1 else qs v)) acc =
      xs.foldl (fun a v => if v == uStar then a else a + qs v) acc := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      by_cases hx : x = uStar
      · subst hx; simp only [beq_self_eq_true, ↓reduceIte]; exact ih acc
      · simp only [beq_false_of_ne hx, Bool.false_eq_true, ↓reduceIte, ite_eq_right hx]; exact ih _
  exact hgen (List.finRange U) 0

/-- Compile a multi-user adversary `M : MultiAdv U Q qs` into a deterministic single-user
`Adv Q qStar` (`qStar = qs uStar`) for target user `uStar`, simulating all `v ≠ uStar` locally
using pre-sampled fixed-length tapes `(hTape, signTape)` and making zero extra queries to the
single-user challenger. -/
def compileAdv (p : Params) {U : Nat} (uStar : Fin U) (otherKeys : Fin U → UserKey)
    (maxMsgCtr : Nat) :
    ∀ {Q qStar : Nat} {qs : Fin U → Nat}, MultiAdv U Q qs → qs uStar = qStar →
      (Fin U → List (Bytes × Bytes × Option SigParts)) →
      (Fin U → List (Bytes × Vector UInt8 32)) →
      List (Bytes × Vector UInt8 32) →
      List (Vector UInt8 32) →
      List (Bytes × List (Vector UInt8 32)) →
      Adv Q qStar
  | _, _, _, .output u ctx msg sig, _, _, _, _, _, _ =>
    if u = uStar then .output ctx msg sig else .output [] [] []
  | _, _, _, .hashQuery x k, hqs, cachesO, signedsO, tblOther, hTape, signTape =>
    match hTape with
    | [] => .output [] [] []
    | vFresh :: restH =>
      if inOtherDomain p uStar otherKeys x then
        match totalLookup (detOther p uStar otherKeys signedsO) tblOther x with
        | some v =>
          (compileAdv p uStar otherKeys maxMsgCtr (k v) hqs cachesO signedsO tblOther restH signTape).weakenQ
        | none =>
          (compileAdv p uStar otherKeys maxMsgCtr (k vFresh) hqs cachesO signedsO
            ((x, vFresh) :: tblOther) restH signTape).weakenQ
      else
        .hashQuery x fun v =>
          compileAdv p uStar otherKeys maxMsgCtr (k v) hqs cachesO signedsO tblOther restH signTape
  | _, qStar, qs, .signQuery i ctx msg hi k, hqs, cachesO, signedsO, tblOther, hTape, signTape =>
    if heq : i = uStar then
      match qStar, hqs with
      | 0, hqs0 => False.elim (by subst heq; omega)
      | q' + 1, hqs' =>
        .signQuery ctx msg fun opt =>
          compileAdv p uStar otherKeys maxMsgCtr (k opt)
            (by subst heq; simp only [↓reduceIte, hqs', Nat.add_sub_cancel])
            cachesO signedsO tblOther hTape signTape
    else
      have hqs' : (fun j => if j = i then qs j - 1 else qs j) uStar = qStar := by
        simp [Ne.symm heq, hqs]
      match signTape with
      | [] => .output [] [] []
      | (r, msgTape) :: restS =>
        if ctx.length ≤ 255 then
          match lookupCache (cachesO i) ctx msg with
          | some res =>
            compileAdv p uStar otherKeys maxMsgCtr (k res) hqs' cachesO signedsO tblOther hTape restS
          | none =>
            let out := searchMsgCtrTape p (boundSeedY (otherKeys i).Y_pub) (pkRootY p (otherKeys i).Y_pub)
              r ctx msg
              (fun s_i => detOther p uStar otherKeys (fun j => if j = i then s_i else signedsO j))
              tblOther 0 maxMsgCtr (signedsO i) msgTape
            let signedsO' := fun j => if j = i then out.2 else signedsO j
            match out.1 with
            | some (ctr, v) =>
              let parts := signY p (otherKeys i).Y_pub (otherKeys i).Y_sec (otherKeys i).wctr r ctr v.toList
              let cachesO' := fun j => if j = i then (ctx, msg, some parts) :: cachesO i else cachesO j
              compileAdv p uStar otherKeys maxMsgCtr (k (some parts)) hqs' cachesO' signedsO' tblOther hTape restS
            | none =>
              let cachesO' := fun j => if j = i then (ctx, msg, none) :: cachesO i else cachesO j
              compileAdv p uStar otherKeys maxMsgCtr (k none) hqs' cachesO' signedsO' tblOther hTape restS
        else
          compileAdv p uStar otherKeys maxMsgCtr (k none) hqs' cachesO signedsO tblOther hTape restS

private theorem compileAdv_hashQuery (p : Params) {U : Nat} (uStar : Fin U)
    (otherKeys : Fin U → UserKey) (maxMsgCtr : Nat) {Q qStar : Nat} {qs : Fin U → Nat}
    (x : Bytes) (k : Vector UInt8 32 → MultiAdv U Q qs) (hqs : qs uStar = qStar)
    (cachesO : Fin U → List (Bytes × Bytes × Option SigParts))
    (signedsO : Fin U → List (Bytes × Vector UInt8 32))
    (tblOther : List (Bytes × Vector UInt8 32))
    (vFresh : Vector UInt8 32) (restH : List (Vector UInt8 32))
    (signTape : List (Bytes × List (Vector UInt8 32))) :
    compileAdv p uStar otherKeys maxMsgCtr (.hashQuery x k) hqs cachesO signedsO tblOther (vFresh :: restH) signTape =
      if inOtherDomain p uStar otherKeys x then
        match totalLookup (detOther p uStar otherKeys signedsO) tblOther x with
        | some v =>
          (compileAdv p uStar otherKeys maxMsgCtr (k v) hqs cachesO signedsO tblOther restH signTape).weakenQ
        | none =>
          (compileAdv p uStar otherKeys maxMsgCtr (k vFresh) hqs cachesO signedsO
            ((x, vFresh) :: tblOther) restH signTape).weakenQ
      else
        .hashQuery x fun v =>
          compileAdv p uStar otherKeys maxMsgCtr (k v) hqs cachesO signedsO tblOther restH signTape := by
  conv => lhs; unfold compileAdv

private theorem compileAdv_signQuery_eq (p : Params) {U : Nat} (uStar : Fin U)
    (otherKeys : Fin U → UserKey) (maxMsgCtr : Nat) {Q q' : Nat} {qs : Fin U → Nat}
    (ctx msg : Bytes) (hi : 0 < qs uStar)
    (k : Option SigParts → MultiAdv U Q (fun j => if j = uStar then qs j - 1 else qs j))
    (hqs : qs uStar = q' + 1)
    (cachesO : Fin U → List (Bytes × Bytes × Option SigParts))
    (signedsO : Fin U → List (Bytes × Vector UInt8 32))
    (tblOther : List (Bytes × Vector UInt8 32))
    (hTape : List (Vector UInt8 32))
    (signTape : List (Bytes × List (Vector UInt8 32))) :
    compileAdv p uStar otherKeys maxMsgCtr (.signQuery uStar ctx msg hi k) hqs cachesO signedsO tblOther hTape signTape =
      .signQuery ctx msg fun opt =>
        compileAdv p uStar otherKeys maxMsgCtr (k opt)
          (by simp only [↓reduceIte, hqs, Nat.add_sub_cancel])
          cachesO signedsO tblOther hTape signTape := by
  simp [compileAdv]

private theorem compileAdv_signQuery_ne (p : Params) {U : Nat} (uStar : Fin U)
    (otherKeys : Fin U → UserKey) (maxMsgCtr : Nat) {Q qStar : Nat} {qs : Fin U → Nat}
    {i : Fin U} (hiu : i ≠ uStar) (ctx msg : Bytes) (hi : 0 < qs i)
    (k : Option SigParts → MultiAdv U Q (fun j => if j = i then qs j - 1 else qs j))
    (hqs : qs uStar = qStar)
    (cachesO : Fin U → List (Bytes × Bytes × Option SigParts))
    (signedsO : Fin U → List (Bytes × Vector UInt8 32))
    (tblOther : List (Bytes × Vector UInt8 32))
    (hTape : List (Vector UInt8 32))
    (r : Bytes) (msgTape : List (Vector UInt8 32))
    (restS : List (Bytes × List (Vector UInt8 32))) :
    compileAdv p uStar otherKeys maxMsgCtr (.signQuery i ctx msg hi k) hqs cachesO signedsO tblOther hTape ((r, msgTape) :: restS) =
      let hqs' : (fun j => if j = i then qs j - 1 else qs j) uStar = qStar := by simp [Ne.symm hiu, hqs]
      if ctx.length ≤ 255 then
        match lookupCache (cachesO i) ctx msg with
        | some res =>
          compileAdv p uStar otherKeys maxMsgCtr (k res) hqs' cachesO signedsO tblOther hTape restS
        | none =>
          let out := searchMsgCtrTape p (boundSeedY (otherKeys i).Y_pub) (pkRootY p (otherKeys i).Y_pub)
            r ctx msg
            (fun s_i => detOther p uStar otherKeys (fun j => if j = i then s_i else signedsO j))
            tblOther 0 maxMsgCtr (signedsO i) msgTape
          let signedsO' := fun j => if j = i then out.2 else signedsO j
          match out.1 with
          | some (ctr, v) =>
            let parts := signY p (otherKeys i).Y_pub (otherKeys i).Y_sec (otherKeys i).wctr r ctr v.toList
            let cachesO' := fun j => if j = i then (ctx, msg, some parts) :: cachesO i else cachesO j
            compileAdv p uStar otherKeys maxMsgCtr (k (some parts)) hqs' cachesO' signedsO' tblOther hTape restS
          | none =>
            let cachesO' := fun j => if j = i then (ctx, msg, none) :: cachesO i else cachesO j
            compileAdv p uStar otherKeys maxMsgCtr (k none) hqs' cachesO' signedsO' tblOther hTape restS
      else
        compileAdv p uStar otherKeys maxMsgCtr (k none) hqs' cachesO signedsO tblOther hTape restS := by
  conv => lhs; unfold compileAdv
  rw [dite_eq_right hiu]

/-- `searchMsgCtr` preserves `SignedInUserDomain` with probability 1. -/
private theorem searchMsgCtr_preserves_inUserDomain {p : Params} {k : UserKey} {root r ctx msg : Bytes}
    {detLookup : List (Bytes × Vector UInt8 32) → Bytes → Option (Vector UInt8 32)}
    {tbl : List (Bytes × Vector UInt8 32)} :
    ∀ (rem c : Nat) (signed : List (Bytes × Vector UInt8 32)),
      SignedInUserDomain p k signed →
      prob (searchMsgCtr p (boundSeedY k.Y_pub) root r ctx msg detLookup tbl c rem signed)
        (fun res => SignedInUserDomain p k res.2) = 1
  | 0, _, _, hsig => by simp [searchMsgCtr, prob_pure, hsig]
  | rem + 1, c, signed, hsig => by
    unfold searchMsgCtr
    dsimp only
    cases totalLookup (detLookup signed) tbl (msgInput (boundSeedY k.Y_pub) root r ctx msg (be c 4)) with
    | some v =>
      dsimp only
      cases zeroOK p v.toList with
      | true => rw [ite_eq_left rfl, prob_pure, ite_eq_left hsig]
      | false =>
        rw [ite_eq_right (by decide)]
        exact searchMsgCtr_preserves_inUserDomain rem (c + 1) signed hsig
    | none =>
      dsimp only
      rw [prob_bind, ← expect_const unifDigestVec 1]
      refine expect_congr unifDigestVec fun v => ?_
      have hsig' : SignedInUserDomain p k ((msgInput (boundSeedY k.Y_pub) root r ctx msg (be c 4), v) :: signed) := by
        intro kv hkv
        rcases List.mem_cons.mp hkv with rfl | hrest
        · exact tweakInput_inUserDomain p k (fun h => by cases h) _
        · exact hsig kv hrest
      cases zeroOK p v.toList with
      | true => rw [ite_eq_left rfl, prob_pure, ite_eq_left hsig']
      | false =>
        rw [ite_eq_right (by decide)]
        exact searchMsgCtr_preserves_inUserDomain rem (c + 1) _ hsig'

private theorem searchMsgCtr_congr_det {p : Params} {seed' root r ctx msg : Bytes}
    {det1 det2 : List (Bytes × Vector UInt8 32) → Bytes → Option (Vector UInt8 32)}
    {tbl1 tbl2 : List (Bytes × Vector UInt8 32)} :
    ∀ (rem c : Nat) (signed : List (Bytes × Vector UInt8 32))
      (P : List (Bytes × Vector UInt8 32) → Prop),
      P signed →
      (∀ s c', P s →
        totalLookup (det1 s) tbl1 (msgInput seed' root r ctx msg (be c' 4)) =
        totalLookup (det2 s) tbl2 (msgInput seed' root r ctx msg (be c' 4))) →
      (∀ s c' v, P s → P ((msgInput seed' root r ctx msg (be c' 4), v) :: s)) →
      searchMsgCtr p seed' root r ctx msg det1 tbl1 c rem signed =
      searchMsgCtr p seed' root r ctx msg det2 tbl2 c rem signed
  | 0, _, _, _, _, _, _ => rfl
  | rem + 1, c, signed, P, hP, heq, hstep => by
    unfold searchMsgCtr
    dsimp only
    rw [heq signed c hP]
    cases totalLookup (det2 signed) tbl2 (msgInput seed' root r ctx msg (be c 4)) with
    | some v =>
      dsimp only
      cases zeroOK p v.toList with
      | true => rfl
      | false =>
        rw [ite_eq_right (by decide), ite_eq_right (by decide)]
        exact searchMsgCtr_congr_det rem (c + 1) signed P hP heq hstep
    | none =>
      dsimp only
      refine congrArg (Dist.bind unifDigestVec) (funext fun v => ?_)
      cases zeroOK p v.toList with
      | true => rfl
      | false =>
        rw [ite_eq_right (by decide), ite_eq_right (by decide)]
        exact searchMsgCtr_congr_det rem (c + 1) _ P (hstep signed c v hP) heq hstep

/-- Exact agreement of `verifyT` between the shared multi-user oracle `(detMulti, tbl)` and
user `uStar`'s isolated oracle `(detReal uStar, tblTarget)` under `NoKeyCollision`. -/
private theorem verifyT_eq_multi {p : Params} (hv : p.Valid) {U : Nat} {keys : Fin U → UserKey}
    (hnc : NoKeyCollision keys) (hlen : ∀ i : Fin U, (keys i).seed.length = 16)
    {signeds : Fin U → List (Bytes × Vector UInt8 32)}
    (hsig : ∀ i : Fin U, SignedInUserDomain p (keys i) (signeds i))
    {uStar : Fin U} {ctx msg sig : Bytes} {tbl tblTarget : List (Bytes × Vector UInt8 32)}
    (htbl : ∀ x, inOtherDomain p uStar keys x = false → lookupAssoc tbl x = lookupAssoc tblTarget x) :
    let k := keys uStar
    @verifyT (tmpHashModel (detMulti p keys signeds) tbl) p (k.pk p) ctx msg sig =
    @verifyT (tmpHashModel (detReal p k.seed k.skSeed k.Y_pub k.Y_sec k.wctr (signeds uStar)) tblTarget)
      p (k.pk p) ctx msg sig := by
  intro k
  have hbind_not : inOtherDomain p uStar keys (bindInput p k.seed) = false :=
    inUserDomain_not_inOtherDomain hnc hlen (bindInput_inUserDomain p k)
  have hbind_det : detMulti p keys signeds (bindInput p k.seed) = some (k.Y_pub .params) := by
    rw [detMulti_eq_detReal_of_not_other hv hlen hsig hbind_not]
    exact detReal_bindInput hv (hlen uStar) (signeds uStar)
  have hbound : @boundSeed (tmpHashModel (detMulti p keys signeds) tbl) p ((k.pk p).take 16) =
      boundSeedY k.Y_pub := by
    unfold UserKey.pk
    rw [List.take_left' (hlen uStar)]
    unfold boundSeed boundSeedT th hash
    change ((totalLookup (detMulti p keys signeds) tbl (bindInput p k.seed)).getD defaultVec32).toList.take 16 =
      boundSeedY k.Y_pub
    unfold totalLookup
    rw [hbind_det]; rfl
  refine (verifyT_deterministicTrace p (k.pk p) ctx msg sig).eq_of_agree fun u hu => ?_
  have hnot : inOtherDomain p uStar keys u = false := by
    rcases @verifyT_log_mem (tmpHashModel (detMulti p keys signeds) tbl) p (k.pk p) ctx msg sig u hu with
      rfl | ⟨a, payload, hne, rfl⟩
    · unfold UserKey.pk; rw [List.take_left' (hlen uStar)]; exact hbind_not
    · rw [hbound]
      exact inUserDomain_not_inOtherDomain hnc hlen (tweakInput_inUserDomain p k hne payload)
  change (totalLookup (detMulti p keys signeds) tbl u).getD defaultVec32 =
    (totalLookup (detReal p k.seed k.skSeed k.Y_pub k.Y_sec k.wctr (signeds uStar)) tblTarget u).getD defaultVec32
  unfold totalLookup
  rw [detMulti_eq_detReal_of_not_other hv hlen hsig hnot, htbl u hnot]

/-- Exact equivalence of `evalVerify`'s acceptance outcome between `(detMulti, tbl)` and
`(detReal uStar, tblTarget)` under `NoKeyCollision`. -/
private theorem evalVerify_ok_eq_multi {p : Params} (hv : p.Valid) {U : Nat} {keys : Fin U → UserKey}
    (hnc : NoKeyCollision keys) (hlen : ∀ i : Fin U, (keys i).seed.length = 16)
    {signeds : Fin U → List (Bytes × Vector UInt8 32)}
    (hsig : ∀ i : Fin U, SignedInUserDomain p (keys i) (signeds i))
    {uStar : Fin U} {ctx msg sig : Bytes} :
    ∀ (fuel : Nat) (tbl tblTarget : List (Bytes × Vector UInt8 32)) (F : Bool → NNQ),
      (∀ x, inOtherDomain p uStar keys x = false → lookupAssoc tbl x = lookupAssoc tblTarget x) →
      expect (evalVerify p ((keys uStar).pk p) ctx msg sig (detMulti p keys signeds) fuel tbl) (fun r => F r.1) =
      expect (evalVerify p ((keys uStar).pk p) ctx msg sig
          (detReal p (keys uStar).seed (keys uStar).skSeed (keys uStar).Y_pub (keys uStar).Y_sec
            (keys uStar).wctr (signeds uStar)) fuel tblTarget) (fun r => F r.1)
  | 0, tbl, tblTarget, F, htbl => by
    simp only [evalVerify, expect_pure]
    rw [verifyT_eq_multi hv hnc hlen hsig htbl]
  | fuel + 1, tbl, tblTarget, F, htbl => by
    let k := keys uStar
    simp only [evalVerify]
    have hvt := verifyT_eq_multi hv hnc hlen hsig htbl (ctx := ctx) (msg := msg) (sig := sig)
    have hbind_not : inOtherDomain p uStar keys (bindInput p k.seed) = false :=
      inUserDomain_not_inOtherDomain hnc hlen (bindInput_inUserDomain p k)
    have hbind_det : detMulti p keys signeds (bindInput p k.seed) = some (k.Y_pub .params) := by
      rw [detMulti_eq_detReal_of_not_other hv hlen hsig hbind_not]
      exact detReal_bindInput hv (hlen uStar) (signeds uStar)
    have hbound : @boundSeed (tmpHashModel (detMulti p keys signeds) tbl) p ((k.pk p).take 16) =
        boundSeedY k.Y_pub := by
      unfold UserKey.pk
      rw [List.take_left' (hlen uStar)]
      unfold boundSeed boundSeedT th hash
      change ((totalLookup (detMulti p keys signeds) tbl (bindInput p k.seed)).getD defaultVec32).toList.take 16 =
        boundSeedY k.Y_pub
      unfold totalLookup
      rw [hbind_det]; rfl
    have hlog_not : ∀ u ∈ (@verifyT (tmpHashModel (detMulti p keys signeds) tbl) p (k.pk p) ctx msg sig).log,
        inOtherDomain p uStar keys u = false := fun u hu => by
      rcases @verifyT_log_mem (tmpHashModel (detMulti p keys signeds) tbl) p (k.pk p) ctx msg sig u hu with
        rfl | ⟨a, payload, hne, rfl⟩
      · unfold UserKey.pk; rw [List.take_left' (hlen uStar)]; exact hbind_not
      · rw [hbound]
        exact inUserDomain_not_inOtherDomain hnc hlen (tweakInput_inUserDomain p k hne payload)
    have hfind :
        (@verifyT (tmpHashModel (detMulti p keys signeds) tbl) p (k.pk p) ctx msg sig).log.find?
          (fun u => (totalLookup (detMulti p keys signeds) tbl u).isNone) =
        (@verifyT (tmpHashModel (detReal p k.seed k.skSeed k.Y_pub k.Y_sec k.wctr (signeds uStar)) tblTarget)
          p (k.pk p) ctx msg sig).log.find?
          (fun u => (totalLookup (detReal p k.seed k.skSeed k.Y_pub k.Y_sec k.wctr (signeds uStar)) tblTarget u).isNone) := by
      rw [← hvt]
      have hcongr : ∀ (xs : List Bytes) (P Q : Bytes → Bool), (∀ x ∈ xs, P x = Q x) → xs.find? P = xs.find? Q := by
        intro xs P Q h
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.find?_cons, h x (List.mem_cons_self ..)]
          cases Q x with
          | false => exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
          | true => rfl
      refine hcongr _ _ _ fun u hu => ?_
      have hnot := hlog_not u hu
      unfold totalLookup
      rw [detMulti_eq_detReal_of_not_other hv hlen hsig hnot, htbl u hnot]
    dsimp only [k] at hfind hvt
    rw [hfind]
    cases hf : (@verifyT (tmpHashModel (detReal p (keys uStar).seed (keys uStar).skSeed (keys uStar).Y_pub
        (keys uStar).Y_sec (keys uStar).wctr (signeds uStar)) tblTarget) p ((keys uStar).pk p) ctx msg sig).log.find?
        (fun u => (totalLookup (detReal p (keys uStar).seed (keys uStar).skSeed (keys uStar).Y_pub
          (keys uStar).Y_sec (keys uStar).wctr (signeds uStar)) tblTarget u).isNone) with
    | none => simp [expect_pure, hvt]
    | some u =>
      rw [expect_bind, expect_bind]
      refine expect_congr unifDigestVec fun v => ?_
      refine evalVerify_ok_eq_multi hv hnc hlen hsig fuel ((u, v) :: tbl) ((u, v) :: tblTarget) F ?_
      intro x hx
      by_cases hux : u = x
      · subst hux; simp [lookupAssoc_cons_eq]
      · rw [lookupAssoc_cons_ne hux, lookupAssoc_cons_ne hux, htbl x hx]

/-- Exact equivalence of `finishVerify`'s acceptance boolean between `(detMulti, tbl)` and
`(detReal uStar, tblTarget)` under `NoKeyCollision`. -/
private theorem finishVerify_ok_eq_multi {p : Params} (hv : p.Valid) {U : Nat} {keys : Fin U → UserKey}
    (hnc : NoKeyCollision keys) (hlen : ∀ i : Fin U, (keys i).seed.length = 16)
    {signeds : Fin U → List (Bytes × Vector UInt8 32)}
    (hsig : ∀ i : Fin U, SignedInUserDomain p (keys i) (signeds i))
    {uStar : Fin U} {ctx msg sig : Bytes} {tbl tblTarget : List (Bytes × Vector UInt8 32)}
    (htbl : ∀ x, inOtherDomain p uStar keys x = false → lookupAssoc tbl x = lookupAssoc tblTarget x)
    (F : Bool → NNQ) :
    let k := keys uStar
    expect (finishVerify p k.seed (pkRootY p k.Y_pub) (detMulti p keys signeds) ctx msg sig tbl)
      (fun vr => F vr.ok) =
    expect (finishVerify p k.seed (pkRootY p k.Y_pub)
        (detReal p k.seed k.skSeed k.Y_pub k.Y_sec k.wctr (signeds uStar)) ctx msg sig tblTarget)
      (fun vr => F vr.ok) := by
  intro k
  unfold finishVerify
  by_cases hvg : verifyGuard p (k.seed ++ pkRootY p k.Y_pub) ctx sig = true
  · simp only [hvg, ↓reduceIte]
    have hbind_not : inOtherDomain p uStar keys (bindInput p k.seed) = false :=
      inUserDomain_not_inOtherDomain hnc hlen (bindInput_inUserDomain p k)
    have hbind_eq : totalLookup (detMulti p keys signeds) tbl (bindInput p k.seed) =
        totalLookup (detReal p k.seed k.skSeed k.Y_pub k.Y_sec k.wctr (signeds uStar)) tblTarget (bindInput p k.seed) := by
      unfold totalLookup
      rw [detMulti_eq_detReal_of_not_other hv hlen hsig hbind_not, htbl _ hbind_not]
    have hbind_val : totalLookup (detReal p k.seed k.skSeed k.Y_pub k.Y_sec k.wctr (signeds uStar)) tblTarget (bindInput p k.seed) =
        some (k.Y_pub .params) := by
      unfold totalLookup; rw [detReal_bindInput hv (hlen uStar)]
    have hseed'_eq : ((totalLookup (detMulti p keys signeds) tbl (bindInput p k.seed)).getD defaultVec32).toList.take 16 =
        boundSeedY k.Y_pub := by
      rw [hbind_eq, hbind_val]; rfl
    have hseed'_eq2 : ((totalLookup (detReal p k.seed k.skSeed k.Y_pub k.Y_sec k.wctr (signeds uStar)) tblTarget (bindInput p k.seed)).getD defaultVec32).toList.take 16 =
        boundSeedY k.Y_pub := by
      rw [hbind_val]; rfl
    have hu0_not : inOtherDomain p uStar keys (msgInput (boundSeedY k.Y_pub) (pkRootY p k.Y_pub)
        (parse p sig).r ctx msg (parse p sig).ctr) = false :=
      inUserDomain_not_inOtherDomain hnc hlen (tweakInput_inUserDomain p k (fun h => by cases h) _)
    rw [hseed'_eq, hseed'_eq2]
    have hu0_eq : totalLookup (detMulti p keys signeds) tbl
          (msgInput (boundSeedY k.Y_pub) (pkRootY p k.Y_pub) (parse p sig).r ctx msg (parse p sig).ctr) =
        totalLookup (detReal p k.seed k.skSeed k.Y_pub k.Y_sec k.wctr (signeds uStar)) tblTarget
          (msgInput (boundSeedY k.Y_pub) (pkRootY p k.Y_pub) (parse p sig).r ctx msg (parse p sig).ctr) := by
      unfold totalLookup
      rw [detMulti_eq_detReal_of_not_other hv hlen hsig hu0_not, htbl _ hu0_not]
    rw [hu0_eq]
    cases totalLookup (detReal p k.seed k.skSeed k.Y_pub k.Y_sec k.wctr (signeds uStar)) tblTarget
        (msgInput (boundSeedY k.Y_pub) (pkRootY p k.Y_pub) (parse p sig).r ctx msg (parse p sig).ctr) with
    | some _ =>
      simp only [expect_bind, expect_pure]
      exact evalVerify_ok_eq_multi hv hnc hlen hsig (p.hashCalls - 2) tbl tblTarget F htbl
    | none =>
      simp only [expect_bind, expect_pure]
      refine expect_congr unifDigestVec fun v0 => ?_
      refine evalVerify_ok_eq_multi hv hnc hlen hsig (p.hashCalls - 2) _ _ F fun x hx => ?_
      by_cases heq : msgInput (boundSeedY k.Y_pub) (pkRootY p k.Y_pub) (parse p sig).r ctx msg (parse p sig).ctr = x
      · subst heq; simp [lookupAssoc_cons_eq]
      · rw [lookupAssoc_cons_ne heq, lookupAssoc_cons_ne heq, htbl x hx]
  · simp [hvg, expect_pure]

/-- Core distributional equality of the zero-extra-query reduction: under `NoKeyCollision`,
the probability that `runAdvMulti` wins on target user `uStar` equals the expected probability
that the single-user game `runAdvRealMsgCtr` + `finishVerify` wins with `compileAdv`, averaged over
the fixed-length local tapes `(hTape, signTape)`. -/
private theorem multi_winOnUser_eq_compiled {p : Params} (hv : p.Valid) {U : Nat}
    {uStar : Fin U} {keys otherKeys : Fin U → UserKey}
    (hother : ∀ v, v ≠ uStar → keys v = otherKeys v)
    (hnc : NoKeyCollision keys) (hlen : ∀ i : Fin U, (keys i).seed.length = 16)
    (maxMsgCtr : Nat) :
    ∀ {Q qStar : Nat} {qs : Fin U → Nat} (M : MultiAdv U Q qs) (hqs : qs uStar = qStar)
      (entries : Fin U → List SignedEntry)
      (caches cachesO : Fin U → List (Bytes × Bytes × Option SigParts))
      (signeds signedsO : Fin U → List (Bytes × Vector UInt8 32))
      (tbl tblTarget tblOther : List (Bytes × Vector UInt8 32))
      (advQs : List Bytes),
      (∀ v, v ≠ uStar → caches v = cachesO v) →
      (∀ v, v ≠ uStar → signeds v = signedsO v) →
      (∀ i : Fin U, SignedInUserDomain p (keys i) (signeds i)) →
      (∀ x, inOtherDomain p uStar keys x = false → lookupAssoc tbl x = lookupAssoc tblTarget x) →
      (∀ x, inOtherDomain p uStar keys x = true → lookupAssoc tbl x = lookupAssoc tblOther x) →
      prob (.bind (runAdvMulti p keys maxMsgCtr M entries caches signeds tbl) fun st =>
            let u := st.targetUser
            .bind (finishVerify p (keys u).seed (pkRootY p (keys u).Y_pub)
                (detMulti p keys st.signeds) st.ctx st.msg st.sig st.tbl) fun vr =>
            .pure (st.targetUser == uStar && vr.ok && isFreshForgery (st.entries u) st.ctx st.msg st.sig))
          (· = true) =
      expect (sampleList Q unifDigestVec) fun hTape =>
      expect (sampleList (otherSignCap uStar qs) (sampleSignCoin maxMsgCtr)) fun signTape =>
        let k := keys uStar
        prob (.bind (runAdvRealMsgCtr p k.seed k.skSeed k.Y_pub k.Y_sec k.wctr maxMsgCtr
              (compileAdv p uStar otherKeys maxMsgCtr M hqs cachesO signedsO tblOther hTape signTape)
              (entries uStar) (caches uStar) (signeds uStar) tblTarget advQs) fun st =>
            .bind (finishVerify p k.seed (pkRootY p k.Y_pub)
                (detReal p k.seed k.skSeed k.Y_pub k.Y_sec k.wctr st.signed)
                st.ctx st.msg st.sig st.tbl) fun vr =>
            .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig))
          (· = true)
  | Q, _, qs, .output u ctx msg sig, _, entries, caches, cachesO, signeds, signedsO, tbl, tblTarget, tblOther, advQs,
      _, _, hsig, htblT, _ => by
    simp only [runAdvMulti, compileAdv]
    by_cases hu : u = uStar
    · subst hu
      simp only [↓reduceIte, runAdvRealMsgCtr, beq_self_eq_true, Bool.true_and,
        prob_bind, expect_pure]
      rw [expect_const, expect_const]
      have hfv := finishVerify_ok_eq_multi hv hnc hlen hsig htblT (ctx := ctx) (msg := msg) (sig := sig)
        (fun ok => @ite NNQ ((ok && isFreshForgery (entries u) ctx msg sig) = true) (Classical.propDecidable _) 1 0)
      dsimp only at hfv
      calc expect (finishVerify p (keys u).seed (pkRootY p (keys u).Y_pub) (detMulti p keys signeds) ctx msg sig tbl)
            (fun vr => prob (.pure (vr.ok && isFreshForgery (entries u) ctx msg sig)) (· = true))
          = expect (finishVerify p (keys u).seed (pkRootY p (keys u).Y_pub) (detMulti p keys signeds) ctx msg sig tbl)
            (fun vr => @ite NNQ ((vr.ok && isFreshForgery (entries u) ctx msg sig) = true) (Classical.propDecidable _) 1 0) :=
            expect_congr _ fun _ => rfl
        _ = expect (finishVerify p (keys u).seed (pkRootY p (keys u).Y_pub)
              (detReal p (keys u).seed (keys u).skSeed (keys u).Y_pub (keys u).Y_sec (keys u).wctr (signeds u))
              ctx msg sig tblTarget)
            (fun vr => @ite NNQ ((vr.ok && isFreshForgery (entries u) ctx msg sig) = true) (Classical.propDecidable _) 1 0) := hfv
        _ = _ := expect_congr _ fun _ => rfl
    · simp only [hu, ↓reduceIte, beq_false_of_ne hu, Bool.false_and,
        runAdvRealMsgCtr, prob_bind, expect_pure]
      have hL0 : expect (finishVerify p (keys u).seed (pkRootY p (keys u).Y_pub)
          (detMulti p keys signeds) ctx msg sig tbl)
          (fun _ => prob (.pure false) (· = true)) = 0 := by
        rw [expect_congr _ (fun _ => by rw [prob_pure, ite_eq_right (by decide)]), expect_zero]
      have hsigLen_pos : 0 < p.sigLen := by
        have hEq := Params.sigLen_eq ((Params.valid_iff p).mpr hv); omega
      have hvg_false : verifyGuard p ((keys uStar).seed ++ pkRootY p (keys uStar).Y_pub) [] [] = false := by
        unfold verifyGuard
        have hbeq : (([] : Bytes).length == p.sigLen) = false := beq_false_of_ne (by simp; omega)
        rw [hbeq, Bool.and_false]
      rw [hL0]
      symm
      rw [← expect_zero (sampleList Q unifDigestVec)]
      refine expect_congr _ fun _ => ?_
      rw [← expect_zero (sampleList (otherSignCap uStar qs) (sampleSignCoin maxMsgCtr))]
      refine expect_congr _ fun _ => ?_
      simp only [finishVerify, hvg_false, Bool.false_eq_true, ↓reduceIte, expect_pure, prob_pure]
      exact ite_eq_right (by simp)
  | Q + 1, qStar, qs, .hashQuery x k, hqs, entries, caches, cachesO, signeds, signedsO, tbl, tblTarget, tblOther, advQs,
      hcO, hsO, hsig, htblT, htblO => by
    have hinO_eq : inOtherDomain p uStar otherKeys x = inOtherDomain p uStar keys x :=
      inOtherDomain_congr (fun v hv' => (hother v hv').symm) x
    have hdetO_eq : detOther p uStar otherKeys signedsO x = detOther p uStar keys signeds x :=
      detOther_congr_update (fun v hv' => (hother v hv').symm) (fun v hv' => (hsO v hv').symm) x
    unfold runAdvMulti
    rw [sampleList, expect_bind]
    cases hot : inOtherDomain p uStar keys x with
    | true =>
      have hlu_eq : totalLookup (detMulti p keys signeds) tbl x =
          totalLookup (detOther p uStar keys signeds) tblOther x := by
        unfold totalLookup
        rw [detMulti_eq_detOther_of_other hv hnc hlen hsig hot, htblO x hot]
      have hlu_other : totalLookup (detOther p uStar otherKeys signedsO) tblOther x =
          totalLookup (detOther p uStar keys signeds) tblOther x := by
        unfold totalLookup; rw [hdetO_eq]
      rw [hlu_eq]
      cases hlu : totalLookup (detOther p uStar keys signeds) tblOther x with
      | some v =>
        have hih := multi_winOnUser_eq_compiled hv hother hnc hlen maxMsgCtr (k v) hqs
          entries caches cachesO signeds signedsO tbl tblTarget tblOther advQs hcO hsO hsig htblT htblO
        rw [hih, ← expect_const unifDigestVec (expect (sampleList Q unifDigestVec) _)]
        refine expect_congr unifDigestVec fun vFresh => ?_
        rw [expect_bind]
        refine expect_congr (sampleList Q unifDigestVec) fun restH => ?_
        rw [expect_pure]
        refine expect_congr (sampleList (otherSignCap uStar qs) (sampleSignCoin maxMsgCtr)) fun signTape => ?_
        rw [compileAdv_hashQuery, hinO_eq, hot, ite_eq_left rfl, hlu_other, hlu]
        dsimp only
        rw [runAdvRealMsgCtr_weakenQ]
      | none =>
        rw [prob_bind]
        refine expect_congr unifDigestVec fun vFresh => ?_
        rw [expect_bind]
        have htblT' : ∀ y, inOtherDomain p uStar keys y = false →
            lookupAssoc ((x, vFresh) :: tbl) y = lookupAssoc tblTarget y := fun y hy => by
          have hne : x ≠ y := fun heq => by rw [heq, hy] at hot; cases hot
          rw [lookupAssoc_cons_ne hne, htblT y hy]
        have htblO' : ∀ y, inOtherDomain p uStar keys y = true →
            lookupAssoc ((x, vFresh) :: tbl) y = lookupAssoc ((x, vFresh) :: tblOther) y := fun y hy => by
          by_cases hxy : x = y
          · subst hxy; simp [lookupAssoc_cons_eq]
          · rw [lookupAssoc_cons_ne hxy, lookupAssoc_cons_ne hxy, htblO y hy]
        have hih := multi_winOnUser_eq_compiled hv hother hnc hlen maxMsgCtr (k vFresh) hqs
          entries caches cachesO signeds signedsO ((x, vFresh) :: tbl) tblTarget ((x, vFresh) :: tblOther) advQs
          hcO hsO hsig htblT' htblO'
        rw [← prob_bind, hih]
        refine expect_congr (sampleList Q unifDigestVec) fun restH => ?_
        rw [expect_pure]
        refine expect_congr (sampleList (otherSignCap uStar qs) (sampleSignCoin maxMsgCtr)) fun signTape => ?_
        rw [compileAdv_hashQuery, hinO_eq, hot, ite_eq_left rfl, hlu_other, hlu]
        dsimp only
        rw [runAdvRealMsgCtr_weakenQ]
    | false =>
      have hlu_eq : totalLookup (detMulti p keys signeds) tbl x =
          totalLookup (detReal p (keys uStar).seed (keys uStar).skSeed (keys uStar).Y_pub
            (keys uStar).Y_sec (keys uStar).wctr (signeds uStar)) tblTarget x := by
        unfold totalLookup
        rw [detMulti_eq_detReal_of_not_other hv hlen hsig hot, htblT x hot]
      rw [hlu_eq]
      cases hlu : totalLookup (detReal p (keys uStar).seed (keys uStar).skSeed (keys uStar).Y_pub
          (keys uStar).Y_sec (keys uStar).wctr (signeds uStar)) tblTarget x with
      | some v =>
        have hih := multi_winOnUser_eq_compiled hv hother hnc hlen maxMsgCtr (k v) hqs
          entries caches cachesO signeds signedsO tbl tblTarget tblOther (x :: advQs) hcO hsO hsig htblT htblO
        rw [hih, ← expect_const unifDigestVec (expect (sampleList Q unifDigestVec) _)]
        refine expect_congr unifDigestVec fun vFresh => ?_
        rw [expect_bind]
        refine expect_congr (sampleList Q unifDigestVec) fun restH => ?_
        rw [expect_pure]
        refine expect_congr (sampleList (otherSignCap uStar qs) (sampleSignCoin maxMsgCtr)) fun signTape => ?_
        rw [compileAdv_hashQuery, hinO_eq, hot, ite_eq_right (by decide)]
        simp only [runAdvRealMsgCtr, hlu]
      | none =>
        rw [prob_bind]
        have hstep : ∀ v : Vector UInt8 32,
            prob (.bind (runAdvMulti p keys maxMsgCtr (k v) entries caches signeds ((x, v) :: tbl)) fun st =>
                let u := st.targetUser
                .bind (finishVerify p (keys u).seed (pkRootY p (keys u).Y_pub)
                    (detMulti p keys st.signeds) st.ctx st.msg st.sig st.tbl) fun vr =>
                .pure (st.targetUser == uStar && vr.ok && isFreshForgery (st.entries u) st.ctx st.msg st.sig))
              (· = true) =
            expect (sampleList Q unifDigestVec) fun restH =>
            expect (sampleList (otherSignCap uStar qs) (sampleSignCoin maxMsgCtr)) fun signTape =>
              let ks := keys uStar
              prob (.bind (runAdvRealMsgCtr p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr maxMsgCtr
                    (compileAdv p uStar otherKeys maxMsgCtr (k v) hqs cachesO signedsO tblOther restH signTape)
                    (entries uStar) (caches uStar) (signeds uStar) ((x, v) :: tblTarget) (x :: advQs)) fun st =>
                  .bind (finishVerify p ks.seed (pkRootY p ks.Y_pub)
                      (detReal p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr st.signed)
                      st.ctx st.msg st.sig st.tbl) fun vr =>
                  .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig))
                (· = true) := fun v => by
          have htblT' : ∀ y, inOtherDomain p uStar keys y = false →
              lookupAssoc ((x, v) :: tbl) y = lookupAssoc ((x, v) :: tblTarget) y := fun y hy => by
            by_cases hxy : x = y
            · subst hxy; simp [lookupAssoc_cons_eq]
            · rw [lookupAssoc_cons_ne hxy, lookupAssoc_cons_ne hxy, htblT y hy]
          have htblO' : ∀ y, inOtherDomain p uStar keys y = true →
              lookupAssoc ((x, v) :: tbl) y = lookupAssoc tblOther y := fun y hy => by
            have hne : x ≠ y := fun heq => by rw [heq, hy] at hot; cases hot
            rw [lookupAssoc_cons_ne hne, htblO y hy]
          exact multi_winOnUser_eq_compiled hv hother hnc hlen maxMsgCtr (k v) hqs
            entries caches cachesO signeds signedsO ((x, v) :: tbl) ((x, v) :: tblTarget) tblOther (x :: advQs)
            hcO hsO hsig htblT' htblO'
        have hL : expect unifDigestVec (fun v =>
              prob (.bind (runAdvMulti p keys maxMsgCtr (k v) entries caches signeds ((x, v) :: tbl)) fun st =>
                let u := st.targetUser
                .bind (finishVerify p (keys u).seed (pkRootY p (keys u).Y_pub)
                    (detMulti p keys st.signeds) st.ctx st.msg st.sig st.tbl) fun vr =>
                .pure (st.targetUser == uStar && vr.ok && isFreshForgery (st.entries u) st.ctx st.msg st.sig))
              (· = true)) =
            expect (sampleList Q unifDigestVec) fun restH =>
            expect (sampleList (otherSignCap uStar qs) (sampleSignCoin maxMsgCtr)) fun signTape =>
            expect unifDigestVec fun v =>
              let ks := keys uStar
              prob (.bind (runAdvRealMsgCtr p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr maxMsgCtr
                    (compileAdv p uStar otherKeys maxMsgCtr (k v) hqs cachesO signedsO tblOther restH signTape)
                    (entries uStar) (caches uStar) (signeds uStar) ((x, v) :: tblTarget) (x :: advQs)) fun st =>
                  .bind (finishVerify p ks.seed (pkRootY p ks.Y_pub)
                      (detReal p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr st.signed)
                      st.ctx st.msg st.sig st.tbl) fun vr =>
                  .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig))
                (· = true) := by
          rw [expect_congr unifDigestVec hstep, expect_swap]
          refine expect_congr _ fun restH => expect_swap ..
        have hL' : expect unifDigestVec (fun v =>
              expect (runAdvMulti p keys maxMsgCtr (k v) entries caches signeds ((x, v) :: tbl)) fun st =>
                prob (.bind (finishVerify p (keys st.targetUser).seed (pkRootY p (keys st.targetUser).Y_pub)
                    (detMulti p keys st.signeds) st.ctx st.msg st.sig st.tbl) fun vr =>
                  .pure (st.targetUser == uStar && vr.ok && isFreshForgery (st.entries st.targetUser) st.ctx st.msg st.sig))
                (· = true)) =
            expect (sampleList Q unifDigestVec) fun restH =>
            expect (sampleList (otherSignCap uStar qs) (sampleSignCoin maxMsgCtr)) fun signTape =>
            expect unifDigestVec fun v =>
              let ks := keys uStar
              prob (.bind (runAdvRealMsgCtr p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr maxMsgCtr
                    (compileAdv p uStar otherKeys maxMsgCtr (k v) hqs cachesO signedsO tblOther restH signTape)
                    (entries uStar) (caches uStar) (signeds uStar) ((x, v) :: tblTarget) (x :: advQs)) fun st =>
                  .bind (finishVerify p ks.seed (pkRootY p ks.Y_pub)
                      (detReal p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr st.signed)
                      st.ctx st.msg st.sig st.tbl) fun vr =>
                  .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig))
                (· = true) := by
          rw [← hL]
          exact expect_congr unifDigestVec fun v => (prob_bind ..).symm
        change expect unifDigestVec _ = _
        rw [hL', ← expect_const unifDigestVec (expect (sampleList Q unifDigestVec) _)]
        refine expect_congr unifDigestVec fun vFresh => ?_
        rw [expect_bind]
        refine expect_congr (sampleList Q unifDigestVec) fun restH => ?_
        rw [expect_pure]
        refine expect_congr (sampleList (otherSignCap uStar qs) (sampleSignCoin maxMsgCtr)) fun signTape => ?_
        rw [compileAdv_hashQuery, hinO_eq, hot, ite_eq_right (by decide)]
        simp only [runAdvRealMsgCtr, hlu, prob_bind, expect_bind]
  | Q, qStar, qs, .signQuery i ctx msg hi k, hqs, entries, caches, cachesO, signeds, signedsO, tbl, tblTarget, tblOther, advQs,
      hcO, hsO, hsig, htblT, htblO => by
    by_cases hiu : i = uStar
    · subst hiu
      cases qStar with
      | zero => omega
      | succ q' =>
        have hqs' : (fun j => if j = i then qs j - 1 else qs j) i = q' := by simp [hqs]
        have hcap_eq := otherSignCap_eq_of_update_star (uStar := i) (qs := qs)
        unfold runAdvMulti
        by_cases hctx : ctx.length ≤ 255
        · simp only [hctx, ↓reduceIte]
          cases hlc : lookupCache (caches i) ctx msg with
          | some res =>
            have hih := multi_winOnUser_eq_compiled hv hother hnc hlen maxMsgCtr (k res) hqs'
              entries caches cachesO signeds signedsO tbl tblTarget tblOther advQs hcO hsO hsig htblT htblO
            rw [hih, hcap_eq]
            refine expect_congr _ fun hTape => expect_congr _ fun signTape => ?_
            rw [compileAdv_signQuery_eq]
            simp only [runAdvRealMsgCtr, hctx, ↓reduceIte, hlc]
          | none =>
            have hsearch_eq : ∀ r : Bytes,
                searchMsgCtr p (boundSeedY (keys i).Y_pub) (pkRootY p (keys i).Y_pub) r ctx msg
                  (fun s_i => detMulti p keys (fun j => if j = i then s_i else signeds j))
                  tbl 0 maxMsgCtr (signeds i) =
                searchMsgCtr p (boundSeedY (keys i).Y_pub) (pkRootY p (keys i).Y_pub) r ctx msg
                  (detReal p (keys i).seed (keys i).skSeed (keys i).Y_pub (keys i).Y_sec (keys i).wctr)
                  tblTarget 0 maxMsgCtr (signeds i) := fun r => by
              refine searchMsgCtr_congr_det maxMsgCtr 0 (signeds i)
                (SignedInUserDomain p (keys i)) (hsig i) ?_ ?_
              · intro s c' hs_in
                have hnot : inOtherDomain p i keys (msgInput (boundSeedY (keys i).Y_pub) (pkRootY p (keys i).Y_pub) r ctx msg (be c' 4)) = false :=
                  inUserDomain_not_inOtherDomain hnc hlen (tweakInput_inUserDomain p (keys i) (fun h => by cases h) _)
                have hsig_upd : ∀ j : Fin U, SignedInUserDomain p (keys j) (if j = i then s else signeds j) := fun j => by
                  by_cases hj : j = i
                  · subst hj; simpa using hs_in
                  · simpa [hj] using hsig j
                unfold totalLookup
                rw [detMulti_eq_detReal_of_not_other hv hlen hsig_upd hnot, htblT _ hnot]
                simp
              · intro s c' v hs_in kv hkv
                rcases List.mem_cons.mp hkv with rfl | hrest
                · exact tweakInput_inUserDomain p (keys i) (fun h => by cases h) _
                · exact hs_in kv hrest
            rw [prob_bind]
            have hstepR : ∀ r : Bytes,
                prob (.bind (.bind (searchMsgCtr p (boundSeedY (keys i).Y_pub) (pkRootY p (keys i).Y_pub) r ctx msg
                      (fun s_i => detMulti p keys (fun j => if j = i then s_i else signeds j))
                      tbl 0 maxMsgCtr (signeds i)) fun res =>
                    let signeds' := fun j => if j = i then res.2 else signeds j
                    match res.1 with
                    | some (ctr, v) =>
                      let parts := signY p (keys i).Y_pub (keys i).Y_sec (keys i).wctr r ctr v.toList
                      let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
                      let entries' := fun j => if j = i then entry :: entries i else entries j
                      let caches' := fun j => if j = i then (ctx, msg, some parts) :: caches i else caches j
                      runAdvMulti p keys maxMsgCtr (k (some parts)) entries' caches' signeds' tbl
                    | none =>
                      let caches' := fun j => if j = i then (ctx, msg, none) :: caches i else caches j
                      runAdvMulti p keys maxMsgCtr (k none) entries caches' signeds' tbl) fun st =>
                    let u := st.targetUser
                    .bind (finishVerify p (keys u).seed (pkRootY p (keys u).Y_pub)
                        (detMulti p keys st.signeds) st.ctx st.msg st.sig st.tbl) fun vr =>
                    .pure (st.targetUser == i && vr.ok && isFreshForgery (st.entries u) st.ctx st.msg st.sig)) (· = true) =
                expect (sampleList Q unifDigestVec) fun hTape =>
                expect (sampleList (otherSignCap i qs) (sampleSignCoin maxMsgCtr)) fun signTape =>
                expect (searchMsgCtr p (boundSeedY (keys i).Y_pub) (pkRootY p (keys i).Y_pub) r ctx msg
                    (detReal p (keys i).seed (keys i).skSeed (keys i).Y_pub (keys i).Y_sec (keys i).wctr)
                    tblTarget 0 maxMsgCtr (signeds i)) fun res =>
                  match res.1 with
                  | some (ctr, v) =>
                    let ks := keys i
                    let parts := signY p ks.Y_pub ks.Y_sec ks.wctr r ctr v.toList
                    let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
                    prob (.bind (runAdvRealMsgCtr p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr maxMsgCtr
                          (compileAdv p i otherKeys maxMsgCtr (k (some parts)) hqs' cachesO signedsO tblOther hTape signTape)
                          (entry :: entries i) ((ctx, msg, some parts) :: caches i) res.2 tblTarget advQs) fun st =>
                        .bind (finishVerify p ks.seed (pkRootY p ks.Y_pub)
                            (detReal p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr st.signed)
                            st.ctx st.msg st.sig st.tbl) fun vr =>
                        .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true)
                  | none =>
                    let ks := keys i
                    prob (.bind (runAdvRealMsgCtr p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr maxMsgCtr
                          (compileAdv p i otherKeys maxMsgCtr (k none) hqs' cachesO signedsO tblOther hTape signTape)
                          (entries i) ((ctx, msg, none) :: caches i) res.2 tblTarget advQs) fun st =>
                        .bind (finishVerify p ks.seed (pkRootY p ks.Y_pub)
                            (detReal p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr st.signed)
                            st.ctx st.msg st.sig st.tbl) fun vr =>
                        .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) := fun r => by
              rw [hsearch_eq r, prob_bind]
              have hsup := searchMsgCtr_preserves_inUserDomain (p := p) (k := keys i) (root := pkRootY p (keys i).Y_pub)
                (r := r) (ctx := ctx) (msg := msg)
                (detLookup := detReal p (keys i).seed (keys i).skSeed (keys i).Y_pub (keys i).Y_sec (keys i).wctr)
                (tbl := tblTarget) maxMsgCtr 0 (signeds i) (hsig i)
              have hinner := expect_congr_of_prob_one hsup (h1 := fun res =>
                  expect (match res.1 with
                    | some (ctr, v) =>
                      let parts := signY p (keys i).Y_pub (keys i).Y_sec (keys i).wctr r ctr v.toList
                      let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
                      runAdvMulti p keys maxMsgCtr (k (some parts))
                        (fun j => if j = i then entry :: entries i else entries j)
                        (fun j => if j = i then (ctx, msg, some parts) :: caches i else caches j)
                        (fun j => if j = i then res.2 else signeds j) tbl
                    | none =>
                      runAdvMulti p keys maxMsgCtr (k none) entries
                        (fun j => if j = i then (ctx, msg, none) :: caches i else caches j)
                        (fun j => if j = i then res.2 else signeds j) tbl) fun st =>
                    prob (.bind (finishVerify p (keys st.targetUser).seed (pkRootY p (keys st.targetUser).Y_pub)
                        (detMulti p keys st.signeds) st.ctx st.msg st.sig st.tbl) fun vr =>
                      .pure (st.targetUser == i && vr.ok && isFreshForgery (st.entries st.targetUser) st.ctx st.msg st.sig))
                    (· = true))
                (h2 := fun res =>
                  expect (sampleList Q unifDigestVec) fun hTape =>
                  expect (sampleList (otherSignCap i qs) (sampleSignCoin maxMsgCtr)) fun signTape =>
                    match res.1 with
                    | some (ctr, v) =>
                      let ks := keys i
                      let parts := signY p ks.Y_pub ks.Y_sec ks.wctr r ctr v.toList
                      let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
                      prob (.bind (runAdvRealMsgCtr p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr maxMsgCtr
                            (compileAdv p i otherKeys maxMsgCtr (k (some parts)) hqs' cachesO signedsO tblOther hTape signTape)
                            (entry :: entries i) ((ctx, msg, some parts) :: caches i) res.2 tblTarget advQs) fun st =>
                          .bind (finishVerify p ks.seed (pkRootY p ks.Y_pub)
                              (detReal p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr st.signed)
                              st.ctx st.msg st.sig st.tbl) fun vr =>
                          .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true)
                    | none =>
                      let ks := keys i
                      prob (.bind (runAdvRealMsgCtr p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr maxMsgCtr
                            (compileAdv p i otherKeys maxMsgCtr (k none) hqs' cachesO signedsO tblOther hTape signTape)
                            (entries i) ((ctx, msg, none) :: caches i) res.2 tblTarget advQs) fun st =>
                          .bind (finishVerify p ks.seed (pkRootY p ks.Y_pub)
                              (detReal p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr st.signed)
                              st.ctx st.msg st.sig st.tbl) fun vr =>
                          .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true))
                fun res hres => by
                  have hsig' : ∀ j : Fin U, SignedInUserDomain p (keys j) (if j = i then res.2 else signeds j) := fun j => by
                    by_cases hj : j = i
                    · subst hj; simpa using hres
                    · simpa [hj] using hsig j
                  have hsO' : ∀ v, v ≠ i → (if v = i then res.2 else signeds v) = signedsO v :=
                    fun v hv' => by simp [hv', hsO v hv']
                  cases h1 : res.1 with
                  | none =>
                    have hcO' : ∀ v, v ≠ i → (if v = i then (ctx, msg, none) :: caches i else caches v) = cachesO v :=
                      fun v hv' => by simp [hv', hcO v hv']
                    have hih := multi_winOnUser_eq_compiled hv hother hnc hlen maxMsgCtr (k none) hqs'
                      entries (fun j => if j = i then (ctx, msg, none) :: caches i else caches j) cachesO
                      (fun j => if j = i then res.2 else signeds j) signedsO tbl tblTarget tblOther advQs
                      hcO' hsO' hsig' htblT htblO
                    rw [hcap_eq] at hih
                    simpa [prob_bind, h1] using hih
                  | some p' =>
                    rcases p' with ⟨ctr, v⟩
                    let parts := signY p (keys i).Y_pub (keys i).Y_sec (keys i).wctr r ctr v.toList
                    let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
                    have hcO' : ∀ v, v ≠ i → (if v = i then (ctx, msg, some parts) :: caches i else caches v) = cachesO v :=
                      fun v hv' => by simp [hv', hcO v hv']
                    have hih := multi_winOnUser_eq_compiled hv hother hnc hlen maxMsgCtr (k (some parts)) hqs'
                      (fun j => if j = i then entry :: entries i else entries j)
                      (fun j => if j = i then (ctx, msg, some parts) :: caches i else caches j) cachesO
                      (fun j => if j = i then res.2 else signeds j) signedsO tbl tblTarget tblOther advQs
                      hcO' hsO' hsig' htblT htblO
                    rw [hcap_eq] at hih
                    simpa [prob_bind, h1, parts, entry] using hih
              calc _ = expect (searchMsgCtr p (boundSeedY (keys i).Y_pub) (pkRootY p (keys i).Y_pub) r ctx msg
                        (detReal p (keys i).seed (keys i).skSeed (keys i).Y_pub (keys i).Y_sec (keys i).wctr)
                        tblTarget 0 maxMsgCtr (signeds i)) _ := hinner
                _ = expect (sampleList Q unifDigestVec) fun hTape =>
                    expect (searchMsgCtr p (boundSeedY (keys i).Y_pub) (pkRootY p (keys i).Y_pub) r ctx msg
                        (detReal p (keys i).seed (keys i).skSeed (keys i).Y_pub (keys i).Y_sec (keys i).wctr)
                        tblTarget 0 maxMsgCtr (signeds i)) fun res =>
                    expect (sampleList (otherSignCap i qs) (sampleSignCoin maxMsgCtr)) _ := expect_swap ..
                _ = _ := expect_congr _ fun hTape => expect_swap ..
            have hL : expect unifSecret (fun r =>
                  expect (.bind (searchMsgCtr p (boundSeedY (keys i).Y_pub) (pkRootY p (keys i).Y_pub) r ctx msg
                      (fun s_i => detMulti p keys (fun j => if j = i then s_i else signeds j))
                      tbl 0 maxMsgCtr (signeds i)) fun res =>
                    let signeds' := fun j => if j = i then res.2 else signeds j
                    match res.1 with
                    | some (ctr, v) =>
                      let parts := signY p (keys i).Y_pub (keys i).Y_sec (keys i).wctr r ctr v.toList
                      let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
                      runAdvMulti p keys maxMsgCtr (k (some parts))
                        (fun j => if j = i then entry :: entries i else entries j)
                        (fun j => if j = i then (ctx, msg, some parts) :: caches i else caches j) signeds' tbl
                    | none =>
                      runAdvMulti p keys maxMsgCtr (k none) entries
                        (fun j => if j = i then (ctx, msg, none) :: caches i else caches j) signeds' tbl)
                    (fun st => prob (.bind (finishVerify p (keys st.targetUser).seed (pkRootY p (keys st.targetUser).Y_pub)
                        (detMulti p keys st.signeds) st.ctx st.msg st.sig st.tbl) fun vr =>
                      .pure (st.targetUser == i && vr.ok && isFreshForgery (st.entries st.targetUser) st.ctx st.msg st.sig))
                    (· = true))) =
                expect (sampleList Q unifDigestVec) fun hTape =>
                expect (sampleList (otherSignCap i qs) (sampleSignCoin maxMsgCtr)) fun signTape =>
                expect unifSecret fun r =>
                expect (searchMsgCtr p (boundSeedY (keys i).Y_pub) (pkRootY p (keys i).Y_pub) r ctx msg
                    (detReal p (keys i).seed (keys i).skSeed (keys i).Y_pub (keys i).Y_sec (keys i).wctr)
                    tblTarget 0 maxMsgCtr (signeds i)) fun res =>
                  match res.1 with
                  | some (ctr, v) =>
                    let ks := keys i
                    let parts := signY p ks.Y_pub ks.Y_sec ks.wctr r ctr v.toList
                    let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
                    prob (.bind (runAdvRealMsgCtr p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr maxMsgCtr
                          (compileAdv p i otherKeys maxMsgCtr (k (some parts)) hqs' cachesO signedsO tblOther hTape signTape)
                          (entry :: entries i) ((ctx, msg, some parts) :: caches i) res.2 tblTarget advQs) fun st =>
                        .bind (finishVerify p ks.seed (pkRootY p ks.Y_pub)
                            (detReal p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr st.signed)
                            st.ctx st.msg st.sig st.tbl) fun vr =>
                        .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true)
                  | none =>
                    let ks := keys i
                    prob (.bind (runAdvRealMsgCtr p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr maxMsgCtr
                          (compileAdv p i otherKeys maxMsgCtr (k none) hqs' cachesO signedsO tblOther hTape signTape)
                          (entries i) ((ctx, msg, none) :: caches i) res.2 tblTarget advQs) fun st =>
                        .bind (finishVerify p ks.seed (pkRootY p ks.Y_pub)
                            (detReal p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr st.signed)
                            st.ctx st.msg st.sig st.tbl) fun vr =>
                        .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) := by
              have hcon : expect unifSecret (fun r => _) =
                  expect unifSecret (fun r =>
                    expect (sampleList Q unifDigestVec) fun hTape =>
                    expect (sampleList (otherSignCap i qs) (sampleSignCoin maxMsgCtr)) fun signTape => _) :=
                expect_congr unifSecret fun r => (prob_bind ..).symm.trans (hstepR r)
              rw [hcon, expect_swap]
              exact expect_congr _ fun hTape => expect_swap ..
            change expect unifSecret _ = _
            rw [hL]
            refine expect_congr _ fun hTape => expect_congr _ fun signTape => ?_
            rw [compileAdv_signQuery_eq]
            simp only [runAdvRealMsgCtr, hctx, ↓reduceIte, hlc, prob_bind, expect_bind]
            refine expect_congr unifSecret fun r => expect_congr _ fun res => ?_
            cases res.1 <;> simp
        · simp only [hctx, ↓reduceIte]
          have hih := multi_winOnUser_eq_compiled hv hother hnc hlen maxMsgCtr (k none) hqs'
            entries caches cachesO signeds signedsO tbl tblTarget tblOther advQs hcO hsO hsig htblT htblO
          rw [hih, hcap_eq]
          refine expect_congr _ fun hTape => expect_congr _ fun signTape => ?_
          rw [compileAdv_signQuery_eq]
          simp only [runAdvRealMsgCtr, hctx, ↓reduceIte]
    · -- Non-target user `i ≠ uStar`: simulated 100% locally via `signTape`!
      have hqs' : (fun j => if j = i then qs j - 1 else qs j) uStar = qStar := by
        simp [Ne.symm hiu, hqs]
      have hcap_dec := otherSignCap_dec hiu hi
      have hki : keys i = otherKeys i := hother i hiu
      have hci : caches i = cachesO i := hcO i hiu
      have hsi : signeds i = signedsO i := hsO i hiu
      rw [← hcap_dec, sampleList]
      unfold runAdvMulti
      by_cases hctx : ctx.length ≤ 255
      · simp only [hctx, ↓reduceIte]
        cases hlc : lookupCache (caches i) ctx msg with
        | some res =>
          have hih := multi_winOnUser_eq_compiled hv hother hnc hlen maxMsgCtr (k res) hqs'
            entries caches cachesO signeds signedsO tbl tblTarget tblOther advQs hcO hsO hsig htblT htblO
          rw [hih]
          refine expect_congr (sampleList Q unifDigestVec) fun hTape => ?_
          rw [expect_bind, ← expect_const (sampleSignCoin maxMsgCtr) (expect (sampleList _ _) _)]
          refine expect_congr (sampleSignCoin maxMsgCtr) fun coin => ?_
          rcases coin with ⟨r, msgTape⟩
          rw [expect_bind]
          refine expect_congr _ fun restS => ?_
          rw [expect_pure, compileAdv_signQuery_ne p uStar otherKeys maxMsgCtr hiu]
          simp only [hctx, ↓reduceIte, ← hci, hlc]
        | none =>
          have hsearch_eq : ∀ r : Bytes,
              searchMsgCtr p (boundSeedY (keys i).Y_pub) (pkRootY p (keys i).Y_pub) r ctx msg
                (fun s_i => detMulti p keys (fun j => if j = i then s_i else signeds j))
                tbl 0 maxMsgCtr (signeds i) =
              searchMsgCtr p (boundSeedY (otherKeys i).Y_pub) (pkRootY p (otherKeys i).Y_pub) r ctx msg
                (fun s_i => detOther p uStar otherKeys (fun j => if j = i then s_i else signedsO j))
                tblOther 0 maxMsgCtr (signedsO i) := fun r => by
            rw [← hki, ← hsi]
            refine searchMsgCtr_congr_det maxMsgCtr 0 (signeds i)
              (SignedInUserDomain p (keys i)) (hsig i) ?_ ?_
            · intro s c' hs_in
              have hot : inOtherDomain p uStar keys (msgInput (boundSeedY (keys i).Y_pub) (pkRootY p (keys i).Y_pub) r ctx msg (be c' 4)) = true :=
                inUserDomain_of_ne_inOtherDomain hiu (tweakInput_inUserDomain p (keys i) (fun h => by cases h) _)
              have hsig_upd : ∀ j : Fin U, SignedInUserDomain p (keys j) (if j = i then s else signeds j) := fun j => by
                by_cases hj : j = i
                · subst hj; simpa using hs_in
                · simpa [hj] using hsig j
              unfold totalLookup
              rw [detMulti_eq_detOther_of_other hv hnc hlen hsig_upd hot, htblO _ hot]
              congr 1
              refine detOther_congr_update hother (fun v hv' => ?_) _
              by_cases hvi : v = i
              · subst hvi; simp
              · simp [hvi, hsO v hv']
            · intro s c' v hs_in kv hkv
              rcases List.mem_cons.mp hkv with rfl | hrest
              · exact tweakInput_inUserDomain p (keys i) (fun h => by cases h) _
              · exact hs_in kv hrest
          rw [prob_bind]
          have hstepR : ∀ r : Bytes,
              prob (.bind (.bind (searchMsgCtr p (boundSeedY (keys i).Y_pub) (pkRootY p (keys i).Y_pub) r ctx msg
                    (fun s_i => detMulti p keys (fun j => if j = i then s_i else signeds j))
                    tbl 0 maxMsgCtr (signeds i)) fun res =>
                  let signeds' := fun j => if j = i then res.2 else signeds j
                  match res.1 with
                  | some (ctr, v) =>
                    let parts := signY p (keys i).Y_pub (keys i).Y_sec (keys i).wctr r ctr v.toList
                    let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
                    runAdvMulti p keys maxMsgCtr (k (some parts))
                      (fun j => if j = i then entry :: entries i else entries j)
                      (fun j => if j = i then (ctx, msg, some parts) :: caches i else caches j) signeds' tbl
                  | none =>
                    runAdvMulti p keys maxMsgCtr (k none) entries
                      (fun j => if j = i then (ctx, msg, none) :: caches i else caches j) signeds' tbl) fun st =>
                  let u := st.targetUser
                  .bind (finishVerify p (keys u).seed (pkRootY p (keys u).Y_pub)
                      (detMulti p keys st.signeds) st.ctx st.msg st.sig st.tbl) fun vr =>
                  .pure (st.targetUser == uStar && vr.ok && isFreshForgery (st.entries u) st.ctx st.msg st.sig)) (· = true) =
              expect (sampleList maxMsgCtr unifDigestVec) fun msgTape =>
              expect (sampleList Q unifDigestVec) fun hTape =>
              expect (sampleList (otherSignCap uStar (fun j => if j = i then qs j - 1 else qs j)) (sampleSignCoin maxMsgCtr)) fun restS =>
                let ks := keys uStar
                let out := searchMsgCtrTape p (boundSeedY (otherKeys i).Y_pub) (pkRootY p (otherKeys i).Y_pub)
                  r ctx msg
                  (fun s_i => detOther p uStar otherKeys (fun j => if j = i then s_i else signedsO j))
                  tblOther 0 maxMsgCtr (signedsO i) msgTape
                let signedsO' := fun j => if j = i then out.2 else signedsO j
                let A := match out.1 with
                  | some (ctr, v) =>
                    let parts := signY p (otherKeys i).Y_pub (otherKeys i).Y_sec (otherKeys i).wctr r ctr v.toList
                    let cachesO' := fun j => if j = i then (ctx, msg, some parts) :: cachesO i else cachesO j
                    compileAdv p uStar otherKeys maxMsgCtr (k (some parts)) hqs' cachesO' signedsO' tblOther hTape restS
                  | none =>
                    let cachesO' := fun j => if j = i then (ctx, msg, none) :: cachesO i else cachesO j
                    compileAdv p uStar otherKeys maxMsgCtr (k none) hqs' cachesO' signedsO' tblOther hTape restS
                prob (.bind (runAdvRealMsgCtr p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr maxMsgCtr
                      A (entries uStar) (caches uStar) (signeds uStar) tblTarget advQs) fun st =>
                    .bind (finishVerify p ks.seed (pkRootY p ks.Y_pub)
                        (detReal p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr st.signed)
                        st.ctx st.msg st.sig st.tbl) fun vr =>
                    .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) := fun r => by
            rw [hsearch_eq r, prob_bind]
            have hsup := searchMsgCtr_preserves_inUserDomain (p := p) (k := keys i) (root := pkRootY p (keys i).Y_pub)
              (r := r) (ctx := ctx) (msg := msg)
              (detLookup := fun s_i => detOther p uStar otherKeys (fun j => if j = i then s_i else signedsO j))
              (tbl := tblOther) maxMsgCtr 0 (signedsO i) (by rw [← hsi]; exact hsig i)
            rw [← hki]
            have hinner := expect_congr_of_prob_one hsup (h1 := fun res =>
                expect (match res.1 with
                  | some (ctr, v) =>
                    let parts := signY p (keys i).Y_pub (keys i).Y_sec (keys i).wctr r ctr v.toList
                    let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
                    runAdvMulti p keys maxMsgCtr (k (some parts))
                      (fun j => if j = i then entry :: entries i else entries j)
                      (fun j => if j = i then (ctx, msg, some parts) :: caches i else caches j)
                      (fun j => if j = i then res.2 else signeds j) tbl
                  | none =>
                    runAdvMulti p keys maxMsgCtr (k none) entries
                      (fun j => if j = i then (ctx, msg, none) :: caches i else caches j)
                      (fun j => if j = i then res.2 else signeds j) tbl) fun st =>
                  prob (.bind (finishVerify p (keys st.targetUser).seed (pkRootY p (keys st.targetUser).Y_pub)
                      (detMulti p keys st.signeds) st.ctx st.msg st.sig st.tbl) fun vr =>
                    .pure (st.targetUser == uStar && vr.ok && isFreshForgery (st.entries st.targetUser) st.ctx st.msg st.sig))
                  (· = true))
              (h2 := fun res =>
                expect (sampleList Q unifDigestVec) fun hTape =>
                expect (sampleList (otherSignCap uStar (fun j => if j = i then qs j - 1 else qs j)) (sampleSignCoin maxMsgCtr)) fun restS =>
                  let ks := keys uStar
                  let signedsO' := fun j => if j = i then res.2 else signedsO j
                  let A := match res.1 with
                    | some (ctr, v) =>
                      let parts := signY p (keys i).Y_pub (keys i).Y_sec (keys i).wctr r ctr v.toList
                      let cachesO' := fun j => if j = i then (ctx, msg, some parts) :: cachesO i else cachesO j
                      compileAdv p uStar otherKeys maxMsgCtr (k (some parts)) hqs' cachesO' signedsO' tblOther hTape restS
                    | none =>
                      let cachesO' := fun j => if j = i then (ctx, msg, none) :: cachesO i else cachesO j
                      compileAdv p uStar otherKeys maxMsgCtr (k none) hqs' cachesO' signedsO' tblOther hTape restS
                  prob (.bind (runAdvRealMsgCtr p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr maxMsgCtr
                        A (entries uStar) (caches uStar) (signeds uStar) tblTarget advQs) fun st =>
                      .bind (finishVerify p ks.seed (pkRootY p ks.Y_pub)
                          (detReal p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr st.signed)
                          st.ctx st.msg st.sig st.tbl) fun vr =>
                      .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true))
              fun res hres => by
                have hsig' : ∀ j : Fin U, SignedInUserDomain p (keys j) (if j = i then res.2 else signeds j) := fun j => by
                  by_cases hj : j = i
                  · subst hj; simpa using hres
                  · simpa [hj] using hsig j
                have hsO' : ∀ v, v ≠ uStar → (if v = i then res.2 else signeds v) = (if v = i then res.2 else signedsO v) :=
                  fun v hv' => by by_cases hvi : v = i <;> simp [hvi, hsO v hv']
                cases h1 : res.1 with
                | none =>
                  have hcO' : ∀ v, v ≠ uStar →
                      (if v = i then (ctx, msg, none) :: caches i else caches v) =
                      (if v = i then (ctx, msg, none) :: cachesO i else cachesO v) :=
                    fun v hv' => by by_cases hvi : v = i <;> simp [hvi, hci, hcO v hv']
                  have hih := multi_winOnUser_eq_compiled hv hother hnc hlen maxMsgCtr (k none) hqs'
                    entries
                    (fun j => if j = i then (ctx, msg, none) :: caches i else caches j)
                    (fun j => if j = i then (ctx, msg, none) :: cachesO i else cachesO j)
                    (fun j => if j = i then res.2 else signeds j)
                    (fun j => if j = i then res.2 else signedsO j)
                    tbl tblTarget tblOther advQs hcO' hsO' hsig' htblT htblO
                  simpa [prob_bind, h1, Ne.symm hiu] using hih
                | some p' =>
                  rcases p' with ⟨ctr, v⟩
                  let parts := signY p (keys i).Y_pub (keys i).Y_sec (keys i).wctr r ctr v.toList
                  let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
                  have hcO' : ∀ v, v ≠ uStar →
                      (if v = i then (ctx, msg, some parts) :: caches i else caches v) =
                      (if v = i then (ctx, msg, some parts) :: cachesO i else cachesO v) :=
                    fun v hv' => by by_cases hvi : v = i <;> simp [hvi, hci, hcO v hv']
                  have hih := multi_winOnUser_eq_compiled hv hother hnc hlen maxMsgCtr (k (some parts)) hqs'
                    (fun j => if j = i then entry :: entries i else entries j)
                    (fun j => if j = i then (ctx, msg, some parts) :: caches i else caches j)
                    (fun j => if j = i then (ctx, msg, some parts) :: cachesO i else cachesO j)
                    (fun j => if j = i then res.2 else signeds j)
                    (fun j => if j = i then res.2 else signedsO j)
                    tbl tblTarget tblOther advQs hcO' hsO' hsig' htblT htblO
                  simpa [prob_bind, h1, parts, entry, Ne.symm hiu] using hih
            have h1_eq : expect (searchMsgCtr p (boundSeedY (keys i).Y_pub) (pkRootY p (keys i).Y_pub) r ctx msg
                  (fun s_i => detOther p uStar otherKeys (fun j => if j = i then s_i else signedsO j))
                  tblOther 0 maxMsgCtr (signedsO i))
                  (fun res => expect (match res.1 with
                    | some (ctr, v) =>
                      let parts := signY p (keys i).Y_pub (keys i).Y_sec (keys i).wctr r ctr v.toList
                      let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
                      runAdvMulti p keys maxMsgCtr (k (some parts))
                        (fun j => if j = i then entry :: entries i else entries j)
                        (fun j => if j = i then (ctx, msg, some parts) :: caches i else caches j)
                        (fun j => if j = i then res.2 else signeds j) tbl
                    | none =>
                      runAdvMulti p keys maxMsgCtr (k none) entries
                        (fun j => if j = i then (ctx, msg, none) :: caches i else caches j)
                        (fun j => if j = i then res.2 else signeds j) tbl) fun st =>
                    prob (.bind (finishVerify p (keys st.targetUser).seed (pkRootY p (keys st.targetUser).Y_pub)
                        (detMulti p keys st.signeds) st.ctx st.msg st.sig st.tbl) fun vr =>
                      .pure (st.targetUser == uStar && vr.ok && isFreshForgery (st.entries st.targetUser) st.ctx st.msg st.sig))
                    (· = true)) = _ := hinner
            rw [expect_bind]
            have hstep_congr : expect (searchMsgCtr p (boundSeedY (keys i).Y_pub) (pkRootY p (keys i).Y_pub) r ctx msg
                  (fun s_i => detOther p uStar otherKeys (fun j => if j = i then s_i else signedsO j))
                  tblOther 0 maxMsgCtr (signedsO i))
                  (fun res => expect (match res.1 with
                    | some (ctr, v) =>
                      let parts := signY p (keys i).Y_pub (keys i).Y_sec (keys i).wctr r ctr v.toList
                      let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
                      runAdvMulti p keys maxMsgCtr (k (some parts))
                        (fun j => if j = i then entry :: entries i else entries j)
                        (fun j => if j = i then (ctx, msg, some parts) :: caches i else caches j)
                        (fun j => if j = i then res.2 else signeds j) tbl
                    | none =>
                      runAdvMulti p keys maxMsgCtr (k none) entries
                        (fun j => if j = i then (ctx, msg, none) :: caches i else caches j)
                        (fun j => if j = i then res.2 else signeds j) tbl) fun st =>
                    prob (.bind (finishVerify p (keys st.targetUser).seed (pkRootY p (keys st.targetUser).Y_pub)
                        (detMulti p keys st.signeds) st.ctx st.msg st.sig st.tbl) fun vr =>
                      .pure (st.targetUser == uStar && vr.ok && isFreshForgery (st.entries st.targetUser) st.ctx st.msg st.sig))
                    (· = true)) =
                expect (sampleList maxMsgCtr unifDigestVec) _ :=
              hinner.trans (searchMsgCtr_eq_tape p (boundSeedY (keys i).Y_pub) (pkRootY p (keys i).Y_pub) r ctx msg
                (fun s_i => detOther p uStar otherKeys (fun j => if j = i then s_i else signedsO j))
                tblOther maxMsgCtr 0 (signedsO i) _)
            exact hstep_congr
          have hL : expect unifSecret (fun r =>
                expect (.bind (searchMsgCtr p (boundSeedY (keys i).Y_pub) (pkRootY p (keys i).Y_pub) r ctx msg
                    (fun s_i => detMulti p keys (fun j => if j = i then s_i else signeds j))
                    tbl 0 maxMsgCtr (signeds i)) fun res =>
                  let signeds' := fun j => if j = i then res.2 else signeds j
                  match res.1 with
                  | some (ctr, v) =>
                    let parts := signY p (keys i).Y_pub (keys i).Y_sec (keys i).wctr r ctr v.toList
                    let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
                    runAdvMulti p keys maxMsgCtr (k (some parts))
                      (fun j => if j = i then entry :: entries i else entries j)
                      (fun j => if j = i then (ctx, msg, some parts) :: caches i else caches j) signeds' tbl
                  | none =>
                    runAdvMulti p keys maxMsgCtr (k none) entries
                      (fun j => if j = i then (ctx, msg, none) :: caches i else caches j) signeds' tbl) fun st =>
                  prob (.bind (finishVerify p (keys st.targetUser).seed (pkRootY p (keys st.targetUser).Y_pub)
                      (detMulti p keys st.signeds) st.ctx st.msg st.sig st.tbl) fun vr =>
                    .pure (st.targetUser == uStar && vr.ok && isFreshForgery (st.entries st.targetUser) st.ctx st.msg st.sig))
                  (· = true)) =
              expect (sampleList Q unifDigestVec) fun hTape =>
              expect (sampleSignCoin maxMsgCtr) fun coin =>
              expect (sampleList (otherSignCap uStar (fun j => if j = i then qs j - 1 else qs j)) (sampleSignCoin maxMsgCtr)) fun restS =>
                let ks := keys uStar
                let out := searchMsgCtrTape p (boundSeedY (otherKeys i).Y_pub) (pkRootY p (otherKeys i).Y_pub)
                  coin.1 ctx msg
                  (fun s_i => detOther p uStar otherKeys (fun j => if j = i then s_i else signedsO j))
                  tblOther 0 maxMsgCtr (signedsO i) coin.2
                let signedsO' := fun j => if j = i then out.2 else signedsO j
                let A := match out.1 with
                  | some (ctr, v) =>
                    let parts := signY p (otherKeys i).Y_pub (otherKeys i).Y_sec (otherKeys i).wctr coin.1 ctr v.toList
                    let cachesO' := fun j => if j = i then (ctx, msg, some parts) :: cachesO i else cachesO j
                    compileAdv p uStar otherKeys maxMsgCtr (k (some parts)) hqs' cachesO' signedsO' tblOther hTape restS
                  | none =>
                    let cachesO' := fun j => if j = i then (ctx, msg, none) :: cachesO i else cachesO j
                    compileAdv p uStar otherKeys maxMsgCtr (k none) hqs' cachesO' signedsO' tblOther hTape restS
                prob (.bind (runAdvRealMsgCtr p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr maxMsgCtr
                      A (entries uStar) (caches uStar) (signeds uStar) tblTarget advQs) fun st =>
                    .bind (finishVerify p ks.seed (pkRootY p ks.Y_pub)
                        (detReal p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr st.signed)
                        st.ctx st.msg st.sig st.tbl) fun vr =>
                    .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) := by
            have h1 : expect unifSecret (fun r => _) =
                expect unifSecret fun r =>
                expect (sampleList maxMsgCtr unifDigestVec) fun msgTape =>
                expect (sampleList Q unifDigestVec) fun hTape => _ :=
              expect_congr unifSecret fun r => (prob_bind ..).symm.trans (hstepR r)
            rw [h1]
            have h2 : (expect unifSecret fun r => expect (sampleList maxMsgCtr unifDigestVec) fun msgTape =>
                expect (sampleList Q unifDigestVec) fun hTape =>
                expect (sampleList (otherSignCap uStar (fun j => if j = i then qs j - 1 else qs j)) (sampleSignCoin maxMsgCtr)) fun restS =>
                  let ks := keys uStar
                  let out := searchMsgCtrTape p (boundSeedY (otherKeys i).Y_pub) (pkRootY p (otherKeys i).Y_pub)
                    r ctx msg
                    (fun s_i => detOther p uStar otherKeys (fun j => if j = i then s_i else signedsO j))
                    tblOther 0 maxMsgCtr (signedsO i) msgTape
                  let signedsO' := fun j => if j = i then out.2 else signedsO j
                  let A := match out.1 with
                    | some (ctr, v) =>
                      let parts := signY p (otherKeys i).Y_pub (otherKeys i).Y_sec (otherKeys i).wctr r ctr v.toList
                      let cachesO' := fun j => if j = i then (ctx, msg, some parts) :: cachesO i else cachesO j
                      compileAdv p uStar otherKeys maxMsgCtr (k (some parts)) hqs' cachesO' signedsO' tblOther hTape restS
                    | none =>
                      let cachesO' := fun j => if j = i then (ctx, msg, none) :: cachesO i else cachesO j
                      compileAdv p uStar otherKeys maxMsgCtr (k none) hqs' cachesO' signedsO' tblOther hTape restS
                  prob (.bind (runAdvRealMsgCtr p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr maxMsgCtr
                        A (entries uStar) (caches uStar) (signeds uStar) tblTarget advQs) fun st =>
                      .bind (finishVerify p ks.seed (pkRootY p ks.Y_pub)
                          (detReal p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr st.signed)
                          st.ctx st.msg st.sig st.tbl) fun vr =>
                      .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true)) =
                expect (sampleSignCoin maxMsgCtr) fun coin =>
                expect (sampleList Q unifDigestVec) fun hTape =>
                expect (sampleList (otherSignCap uStar (fun j => if j = i then qs j - 1 else qs j))
                  (sampleSignCoin maxMsgCtr)) fun restS =>
                  let ks := keys uStar
                  let out := searchMsgCtrTape p (boundSeedY (otherKeys i).Y_pub) (pkRootY p (otherKeys i).Y_pub)
                    coin.1 ctx msg (fun s_i => detOther p uStar otherKeys (fun j => if j = i then s_i else signedsO j))
                    tblOther 0 maxMsgCtr (signedsO i) coin.2
                  let signedsO' := fun j => if j = i then out.2 else signedsO j
                  let A := match out.1 with
                    | some (ctr, v) =>
                      let parts := signY p (otherKeys i).Y_pub (otherKeys i).Y_sec (otherKeys i).wctr coin.1 ctr v.toList
                      let cachesO' := fun j => if j = i then (ctx, msg, some parts) :: cachesO i else cachesO j
                      compileAdv p uStar otherKeys maxMsgCtr (k (some parts)) hqs' cachesO' signedsO' tblOther hTape restS
                    | none =>
                      let cachesO' := fun j => if j = i then (ctx, msg, none) :: cachesO i else cachesO j
                      compileAdv p uStar otherKeys maxMsgCtr (k none) hqs' cachesO' signedsO' tblOther hTape restS
                  prob (.bind (runAdvRealMsgCtr p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr maxMsgCtr
                        A (entries uStar) (caches uStar) (signeds uStar) tblTarget advQs) fun st =>
                      .bind (finishVerify p ks.seed (pkRootY p ks.Y_pub)
                          (detReal p ks.seed ks.skSeed ks.Y_pub ks.Y_sec ks.wctr st.signed)
                          st.ctx st.msg st.sig st.tbl) fun vr =>
                      .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) := by
              unfold sampleSignCoin
              simp only [expect_bind, expect_pure]
            rw [h2, expect_swap]
          change expect unifSecret _ = _
          rw [hL]
          refine expect_congr (sampleList Q unifDigestVec) fun hTape => ?_
          rw [expect_bind]
          refine expect_congr (sampleSignCoin maxMsgCtr) fun coin => ?_
          rcases coin with ⟨r, msgTape⟩
          rw [expect_bind]
          refine expect_congr _ fun restS => ?_
          rw [expect_pure, compileAdv_signQuery_ne p uStar otherKeys maxMsgCtr hiu]
          simp only [hctx, ↓reduceIte, ← hci, hlc]
      · simp only [hctx, ↓reduceIte]
        have hih := multi_winOnUser_eq_compiled hv hother hnc hlen maxMsgCtr (k none) hqs'
          entries caches cachesO signeds signedsO tbl tblTarget tblOther advQs hcO hsO hsig htblT htblO
        rw [hih]
        refine expect_congr (sampleList Q unifDigestVec) fun hTape => ?_
        rw [expect_bind, ← expect_const (sampleSignCoin maxMsgCtr) (expect (sampleList _ _) _)]
        refine expect_congr (sampleSignCoin maxMsgCtr) fun coin => ?_
        rcases coin with ⟨r, msgTape⟩
        rw [expect_bind]
        refine expect_congr _ fun restS => ?_
        rw [expect_pure, compileAdv_signQuery_ne p uStar otherKeys maxMsgCtr hiu]
        simp only [hctx, ↓reduceIte]

/-! ## Section 5: Multi-user security bounds and concrete `B_SLH_DSA_128` theorems -/

/-- Per-user reduction bound: the joint event of `NoKeyCollision` and winning on a fixed target
user `uStar : Fin U` in `sufCmaGameMultiUser` has probability at most the single-user uniform-oracle
bound for `(Q, qs uStar)`, with zero extra queries. -/
theorem prob_multi_winOnUser_le {p : Params} (hv : p.Valid) {U : Nat} (uStar : Fin U)
    {maxWotsCtr maxMsgCtr : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (Q : Nat) (qs : Fin U → Nat) (M : (Fin U → Bytes) → MultiAdv U Q qs) :
    prob (.bind (sampleUserKeys p maxWotsCtr U) fun
            | none => .pure false
            | some keys =>
              if noKeyCollisionBool keys then
                .bind (runAdvMulti p keys maxMsgCtr (M (fun i => (keys i).pk p))
                    (fun _ => []) (fun _ => []) (fun i => (keys i).rejWots) []) fun st =>
                let u := st.targetUser
                .bind (finishVerify p (keys u).seed (pkRootY p (keys u).Y_pub)
                    (detMulti p keys st.signeds) st.ctx st.msg st.sig st.tbl) fun vr =>
                .pure (st.targetUser == uStar && vr.ok && isFreshForgery (st.entries u) st.ctx st.msg st.sig)
              else
                .pure false) (· = true) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat (Q + 1) * epsBin (qs uStar) p.h p.a p.k p.z := by
  let B := ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat (Q + 1) * epsBin (qs uStar) p.h p.a p.k p.z
  change _ ≤ B
  rw [prob_bind]
  rw [expect_sampleUserKeys_split p maxWotsCtr U uStar _ (by simp [prob_pure])]
  have hvEx := prob_sampleUserKeysExcept_valid hv hmaxW U uStar
  rw [← expect_const (sampleUserKeysExcept p maxWotsCtr U uStar) B]
  refine expect_le_of_prob_one_any hvEx fun optIns hve => ?_
  cases optIns with
  | none => exact zero_le B
  | some ins =>
    -- Fix a dummy UserKey to extract the non-target keys `otherKeys` independent of `kStar`:
    let dummyK : UserKey := ⟨[], fun _ => defaultVec32, fun _ _ _ => [], [], [], fun _ => defaultVec32⟩
    let otherKeys : Fin U → UserKey := ins dummyK
    have hother_eq : ∀ kStar (v : Fin U), v ≠ uStar → ins kStar v = otherKeys v :=
      fun kStar v hv' => hve.2.1 kStar dummyK v hv'
    -- Unfold `sampleUserKey` for target user `uStar`:
    dsimp only
    unfold sampleUserKey
    rw [expect_bind, ← expect_const unifSecret B]
    refine expect_le_of_prob_one_any prob_unifSecret_length fun seedStar hseedStar => ?_
    -- Build the single-user adversary family `(hTape, signTape) ↦ (pkStar ↦ Adv Q (qs uStar))`:
    let pksWith : Bytes → Fin U → Bytes := fun pkStar v =>
      if v = uStar then pkStar else (otherKeys v).pk p
    let Aof : List (Vector UInt8 32) → List (Bytes × List (Vector UInt8 32)) → Bytes → Adv Q (qs uStar) :=
      fun hTape signTape pkStar =>
        compileAdv p uStar otherKeys maxMsgCtr (M (pksWith pkStar)) rfl
          (fun _ => []) (fun i => (otherKeys i).rejWots) [] hTape signTape
    have hbound_one : ∀ hTape signTape,
        prob (sufCmaGameUniformPub p seedStar maxWotsCtr maxMsgCtr Q (qs uStar) (Aof hTape signTape))
          (· = true) ≤ B := fun hTape signTape =>
      rom_suf_cma_security_uniform_pub hv hseedStar hmaxW hmaxM Q (qs uStar) (Aof hTape signTape)
    have havg : expect (sampleList Q unifDigestVec) (fun hTape =>
        expect (sampleList (otherSignCap uStar qs) (sampleSignCoin maxMsgCtr)) fun signTape =>
          prob (sufCmaGameUniformPub p seedStar maxWotsCtr maxMsgCtr Q (qs uStar) (Aof hTape signTape))
            (· = true)) ≤ B := by
      rw [← expect_const (sampleList Q unifDigestVec) B]
      refine expect_le _ fun hTape => ?_
      rw [← expect_const (sampleList (otherSignCap uStar qs) (sampleSignCoin maxMsgCtr)) B]
      exact expect_le _ fun signTape => hbound_one hTape signTape
    refine le_trans ?_ havg
    -- Push `sampleList` expectations inside `sufCmaGameUniformPub`:
    have hpush : expect (sampleList Q unifDigestVec) (fun hTape =>
          expect (sampleList (otherSignCap uStar qs) (sampleSignCoin maxMsgCtr)) fun signTape =>
            prob (sufCmaGameUniformPub p seedStar maxWotsCtr maxMsgCtr Q (qs uStar) (Aof hTape signTape))
              (· = true)) =
        expect (samplePubWithWotsCtr p maxWotsCtr) fun
          | none => 0
          | some (Y_pub, wctr, rejWots) =>
            expect unifSecret fun skSeed =>
            expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
            expect (sampleList Q unifDigestVec) fun hTape =>
            expect (sampleList (otherSignCap uStar qs) (sampleSignCoin maxMsgCtr)) fun signTape =>
              prob (.bind (runAdvRealMsgCtr p seedStar skSeed Y_pub Y_sec wctr maxMsgCtr
                    (Aof hTape signTape (seedStar ++ pkRootY p Y_pub)) [] [] rejWots [] []) fun st =>
                  .bind (finishVerify p seedStar (pkRootY p Y_pub)
                      (detReal p seedStar skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
                  .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) := by
      unfold sufCmaGameUniformPub sufCmaGameRealMsgCtrWithRej
      dsimp only
      refine Eq.trans (expect_congr (sampleList Q unifDigestVec) fun hTape =>
        expect_congr (sampleList (otherSignCap uStar qs) (sampleSignCoin maxMsgCtr)) fun signTape =>
          prob_bind ..) ?_
      rw [expect_congr (sampleList Q unifDigestVec) (fun _ => expect_swap ..), expect_swap]
      refine expect_congr (samplePubWithWotsCtr p maxWotsCtr) fun opt => ?_
      cases opt with
      | none => simp [prob_pure, expect_zero]
      | some triple =>
        rcases triple with ⟨Y_pub, wctr, rejWots⟩
        dsimp only
        have hstep1 : (expect (sampleList Q unifDigestVec) fun hTape =>
            expect (sampleList (otherSignCap uStar qs) (sampleSignCoin maxMsgCtr)) fun signTape =>
              prob (.bind unifSecret fun skSeed =>
                .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
                .bind (runAdvRealMsgCtr p seedStar skSeed Y_pub Y_sec wctr maxMsgCtr
                  (Aof hTape signTape (seedStar ++ pkRootY p Y_pub)) [] [] rejWots [] []) fun st =>
                .bind (finishVerify p seedStar (pkRootY p Y_pub)
                  (detReal p seedStar skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
                .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true)) =
            expect unifSecret fun skSeed =>
            expect (sampleList Q unifDigestVec) fun hTape =>
            expect (sampleList (otherSignCap uStar qs) (sampleSignCoin maxMsgCtr)) fun signTape =>
              expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
                prob (.bind (runAdvRealMsgCtr p seedStar skSeed Y_pub Y_sec wctr maxMsgCtr
                  (Aof hTape signTape (seedStar ++ pkRootY p Y_pub)) [] [] rejWots [] []) fun st =>
                .bind (finishVerify p seedStar (pkRootY p Y_pub)
                  (detReal p seedStar skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
                .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) := by
          have hprob : ∀ hTape signTape,
              prob (.bind unifSecret fun skSeed =>
                .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
                .bind (runAdvRealMsgCtr p seedStar skSeed Y_pub Y_sec wctr maxMsgCtr
                  (Aof hTape signTape (seedStar ++ pkRootY p Y_pub)) [] [] rejWots [] []) fun st =>
                .bind (finishVerify p seedStar (pkRootY p Y_pub)
                  (detReal p seedStar skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
                .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) =
              expect unifSecret fun skSeed => expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
                prob (.bind (runAdvRealMsgCtr p seedStar skSeed Y_pub Y_sec wctr maxMsgCtr
                  (Aof hTape signTape (seedStar ++ pkRootY p Y_pub)) [] [] rejWots [] []) fun st =>
                .bind (finishVerify p seedStar (pkRootY p Y_pub)
                  (detReal p seedStar skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
                .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) := fun _ _ => by
            rw [prob_bind]; exact expect_congr _ fun _ => prob_bind ..
          simp only [hprob]
          rw [expect_congr (sampleList Q unifDigestVec) (fun _ => expect_swap ..), expect_swap]
        rw [hstep1]
        refine expect_congr unifSecret fun skSeed => ?_
        rw [expect_congr (sampleList Q unifDigestVec) (fun _ => expect_swap ..), expect_swap]
    rw [hpush, expect_bind]
    have hpubV := prob_samplePubWithWotsCtr_valid hv hmaxW
    refine expect_le_of_prob_one_any hpubV fun optPub hpubOk => ?_
    cases optPub with
    | none => dsimp only; rw [expect_pure]; exact le_refl 0
    | some triple =>
      rcases triple with ⟨Y_pub, wctr, rejWots⟩
      simp only [expect_bind, expect_pure]
      refine expect_le unifSecret fun skSeed => ?_
      refine expect_le (sampleMap (secDomainAdrs p)) fun Y_sec => ?_
      let kStar : UserKey := ⟨seedStar, Y_pub, wctr, rejWots, skSeed, Y_sec⟩
      let keys : Fin U → UserKey := ins kStar
      cases hncb : noKeyCollisionBool keys with
      | true =>
        have hnc : NoKeyCollision keys := (noKeyCollisionBool_eq_true_iff keys).mp hncb
        simp only [↓reduceIte]
        have hlen : ∀ i : Fin U, (keys i).seed.length = 16 := fun i => by
          by_cases hi : i = uStar
          · subst hi; change (ins kStar i).seed.length = 16; rw [hve.1 kStar]; exact hseedStar
          · exact (hve.2.2 kStar i hi).1
        have hsig0 : ∀ i : Fin U, SignedInUserDomain p (keys i) (keys i).rejWots := fun i => by
          by_cases hi : i = uStar
          · subst hi; change SignedInUserDomain p (ins kStar i) (ins kStar i).rejWots
            rw [hve.1 kStar]; exact validRejWots_signedInUserDomain hpubOk.2
          · exact validRejWots_signedInUserDomain (hve.2.2 kStar i hi).2.2
        have hpk_eq : (fun i => (keys i).pk p) = pksWith (seedStar ++ pkRootY p Y_pub) := by
          funext i
          by_cases hi : i = uStar
          · subst hi; simp [pksWith, keys, hve.1 kStar, UserKey.pk, kStar]
          · simp [pksWith, hi, keys, hother_eq kStar i hi]
        have hred := multi_winOnUser_eq_compiled hv (hother_eq kStar) hnc hlen maxMsgCtr
          (M (pksWith (seedStar ++ pkRootY p Y_pub))) rfl
          (fun _ => []) (fun _ => []) (fun _ => [])
          (fun i => (keys i).rejWots) (fun i => (otherKeys i).rejWots)
          [] [] [] []
          (fun _ _ => rfl)
          (fun v hv' => by simp [keys, hother_eq kStar v hv'])
          hsig0 (fun _ _ => rfl) (fun _ _ => rfl)
        rw [hpk_eq, hred]
        have hkStar_eq : ins kStar uStar = kStar := hve.1 kStar
        dsimp only [keys, Aof]
        rw [hkStar_eq]
        exact le_refl _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, prob_pure]
        exact zero_le _

/-- Union bound over all `U` users in `Fin U`. -/
private theorem prob_exists_fin_le {α : Type} {U : Nat} (d : Dist α) (E : Fin U → α → Prop) :
    prob d (fun a => ∃ u : Fin U, E u a) ≤
      (List.finRange U).foldl (fun acc u => acc + prob d (E u)) 0 := by
  have hgen : ∀ (xs : List (Fin U)) (acc : NNQ),
      acc + prob d (fun a => ∃ u ∈ xs, E u a) ≤
      xs.foldl (fun s u => s + prob d (E u)) acc := by
    intro xs
    induction xs with
    | nil =>
      intro acc
      have h0' : prob d (fun a => ∃ u ∈ ([] : List (Fin U)), E u a) = 0 := by
        unfold prob
        refine (expect_congr d fun a => ?_).trans (expect_zero d)
        exact ite_eq_right (fun (h : ∃ u ∈ ([] : List (Fin U)), E u a) => by rcases h with ⟨_, hu, _⟩; cases hu)
      rw [h0', add_zero]; exact le_refl _
    | cons x xs ih =>
      intro acc
      rw [List.foldl_cons]
      have hsub : prob d (fun a => ∃ u ∈ x :: xs, E u a) ≤
          prob d (E x) + prob d (fun a => ∃ u ∈ xs, E u a) := by
        refine le_trans (prob_mono d fun a ha => ?_) (prob_or_le d (E x) (fun a => ∃ u ∈ xs, E u a))
        obtain ⟨u, hu, hEu⟩ := ha
        rcases List.mem_cons.mp hu with rfl | hrest
        · exact Or.inl hEu
        · exact Or.inr ⟨u, hrest, hEu⟩
      calc acc + prob d (fun a => ∃ u ∈ x :: xs, E u a)
          ≤ acc + (prob d (E x) + prob d (fun a => ∃ u ∈ xs, E u a)) := add_le_add (le_refl acc) hsub
        _ = (acc + prob d (E x)) + prob d (fun a => ∃ u ∈ xs, E u a) := (add_assoc ..).symm
        _ ≤ xs.foldl (fun s u => s + prob d (E u)) (acc + prob d (E x)) := ih (acc + prob d (E x))
  have h1 : prob d (fun a => ∃ u : Fin U, E u a) ≤
      prob d (fun a => ∃ u ∈ List.finRange U, E u a) :=
    prob_mono d fun a ⟨u, hu⟩ => ⟨u, List.mem_finRange u, hu⟩
  have h2 := hgen (List.finRange U) 0
  rw [zero_add] at h2
  exact le_trans h1 h2

private theorem foldl_add_le_mul {α : Type} (xs : List α) (f : α → NNQ) (B : NNQ)
    (hB : ∀ x ∈ xs, f x ≤ B) :
    xs.foldl (fun acc x => acc + f x) 0 ≤ ofNat xs.length * B := by
  have hgen : ∀ (ys : List α) (acc : NNQ),
      (∀ x ∈ ys, f x ≤ B) →
      ys.foldl (fun s x => s + f x) acc ≤ acc + ofNat ys.length * B := by
    intro ys
    induction ys with
    | nil =>
      intro acc _
      have hz : ofNat 0 = 0 := rfl
      simp only [List.foldl_nil, List.length_nil, hz, zero_mul, add_zero]
      exact le_refl _
    | cons y ys ih =>
      intro acc h
      rw [List.foldl_cons]
      refine le_trans (ih (acc + f y) (fun x hx => h x (List.mem_cons_of_mem _ hx))) ?_
      have hstep : acc + f y + ofNat ys.length * B ≤ acc + (B + ofNat ys.length * B) := by
        rw [add_assoc]
        exact add_le_add (le_refl acc) (add_le_add (h y (List.mem_cons_self ..)) (le_refl _))
      refine le_trans hstep ?_
      have hsucc : ofNat (ys.length + 1) * B = B + ofNat ys.length * B := by
        have h1 : ofNat (ys.length + 1) = 1 + ofNat ys.length := by
          change ofFrac (ys.length + 1) 1 _ = ofFrac 1 1 _ + ofFrac ys.length 1 _
          rw [add_ofFrac_same, Nat.add_comm]
        rw [h1, right_distrib, one_mul]
      simp only [List.length_cons, hsucc]
      exact le_refl _
  have h0 := hgen xs 0 hB
  rwa [zero_add] at h0

/-- **General multi-user SUF-CMA bound (including key collisions)**: for every valid `p`, the
`U`-key experiment with independently sampled key tables, search limits `maxWotsCtr, maxMsgCtr ≤ 2^32`, per-key
signing caps `∀ u, qs u ≤ q`, and adaptive adversary `M : (Fin U → Bytes) → MultiAdv U Q qs`:

  `Pr[win ∨ keyCollision] ≤ U * ((3Q + 2·hashCalls) / 2^128 + (Q + 1)·epsBin q ...) + U*(U − 1) / 2^128`. -/
theorem rom_suf_cma_security_multi_user_or_collision {p : Params} (hv : p.Valid)
    (U : Nat) {maxWotsCtr maxMsgCtr : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (Q q : Nat) (qs : Fin U → Nat) (hqs : ∀ u : Fin U, qs u ≤ q)
    (M : (Fin U → Bytes) → MultiAdv U Q qs) :
    prob (sufCmaGameMultiUserOrCollision p U maxWotsCtr maxMsgCtr Q qs M) (· = true) ≤
      ofNat U * (ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
        ofNat (Q + 1) * epsBin q p.h p.a p.k p.z) +
      ofFrac (U * (U - 1)) (2 ^ 128) (Nat.two_pow_pos 128) := by
  let B := ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z
  -- Split into `win ∧ NoKeyCollision` plus `¬ NoKeyCollision`:
  let winNoCol : Dist (Option (Fin U)) :=
    .bind (sampleUserKeys p maxWotsCtr U) fun
      | none => .pure none
      | some keys =>
        if noKeyCollisionBool keys then
          .bind (runAdvMulti p keys maxMsgCtr (M (fun i => (keys i).pk p))
              (fun _ => []) (fun _ => []) (fun i => (keys i).rejWots) []) fun st =>
          let u := st.targetUser
          .bind (finishVerify p (keys u).seed (pkRootY p (keys u).Y_pub)
              (detMulti p keys st.signeds) st.ctx st.msg st.sig st.tbl) fun vr =>
          .pure (if vr.ok && isFreshForgery (st.entries u) st.ctx st.msg st.sig then some u else none)
        else
          .pure none
  have hsplit : prob (sufCmaGameMultiUserOrCollision p U maxWotsCtr maxMsgCtr Q qs M) (· = true) ≤
      prob winNoCol (fun opt => ∃ u : Fin U, opt = some u) +
      prob (sampleUserKeys p maxWotsCtr U) (fun | none => False | some keys => ¬ NoKeyCollision keys) := by
    unfold sufCmaGameMultiUserOrCollision winNoCol
    rw [prob_bind, prob_bind]
    unfold prob
    rw [← expect_add]
    refine expect_le (sampleUserKeys p maxWotsCtr U) fun opt => ?_
    cases opt with
    | none => simp [expect_pure]; exact le_refl 0
    | some keys =>
      dsimp only
      cases hncb : noKeyCollisionBool keys with
      | true =>
        have hnc : NoKeyCollision keys := (noKeyCollisionBool_eq_true_iff keys).mp hncb
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (fun hn : ¬ NoKeyCollision keys => hn hnc), add_zero, expect_bind, expect_bind]
        refine expect_le _ fun st => ?_
        rw [expect_bind, expect_bind]
        refine expect_le _ fun vr => ?_
        rw [expect_pure, expect_pure]
        cases vr.ok && isFreshForgery (st.entries st.targetUser) st.ctx st.msg st.sig with
        | true =>
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left ⟨st.targetUser, rfl⟩]; exact le_refl 1
        | false =>
          rw [ite_eq_right (by decide)]; exact zero_le _
      | false =>
        have hnc : ¬ NoKeyCollision keys := (noKeyCollisionBool_eq_false_iff keys).mp hncb
        rw [ite_eq_right (by decide), ite_eq_right (by decide), expect_pure, expect_pure]
        have h1 : @ite NNQ (true = true) (Classical.propDecidable _) 1 0 = 1 := ite_eq_left rfl
        have h2 : @ite NNQ (¬ NoKeyCollision keys) (Classical.propDecidable _) 1 0 = 1 := ite_eq_left hnc
        rw [h1, h2]
        have := add_le_add (zero_le (@ite NNQ (∃ u : Fin U, none = some u) (Classical.propDecidable _) 1 0)) (le_refl (1 : NNQ))
        rwa [zero_add] at this
  have hEach : ∀ uStar : Fin U, prob winNoCol (fun opt => opt = some uStar) ≤ B := fun uStar => by
    have hEq : prob winNoCol (fun opt => opt = some uStar) =
        prob (.bind (sampleUserKeys p maxWotsCtr U) fun
            | none => .pure false
            | some keys =>
              if noKeyCollisionBool keys then
                .bind (runAdvMulti p keys maxMsgCtr (M (fun i => (keys i).pk p))
                    (fun _ => []) (fun _ => []) (fun i => (keys i).rejWots) []) fun st =>
                let u := st.targetUser
                .bind (finishVerify p (keys u).seed (pkRootY p (keys u).Y_pub)
                    (detMulti p keys st.signeds) st.ctx st.msg st.sig st.tbl) fun vr =>
                .pure (st.targetUser == uStar && vr.ok && isFreshForgery (st.entries u) st.ctx st.msg st.sig)
              else
                .pure false) (· = true) := by
      unfold winNoCol
      rw [prob_bind, prob_bind]
      refine expect_congr (sampleUserKeys p maxWotsCtr U) fun opt => ?_
      cases opt with
      | none => simp [prob_pure]
      | some keys =>
        dsimp only
        cases hncb : noKeyCollisionBool keys with
        | true =>
          rw [ite_eq_left rfl, ite_eq_left rfl, prob_bind, prob_bind]
          refine expect_congr _ fun st => ?_
          rw [prob_bind, prob_bind]
          refine expect_congr _ fun vr => ?_
          simp only [prob_pure]
          by_cases hwin : (vr.ok && isFreshForgery (st.entries st.targetUser) st.ctx st.msg st.sig) = true
          · rw [ite_eq_left hwin, Bool.and_assoc, hwin, Bool.and_true]
            by_cases hu : st.targetUser = uStar
            · subst hu; simp
            · simp [hu, beq_false_of_ne hu]
          · have hwf : (vr.ok && isFreshForgery (st.entries st.targetUser) st.ctx st.msg st.sig) = false := by
              cases h : vr.ok && isFreshForgery (st.entries st.targetUser) st.ctx st.msg st.sig <;> simp_all
            rw [Bool.and_assoc, hwf, Bool.and_false]; simp
        | false =>
          rw [ite_eq_right (by decide), ite_eq_right (by decide), prob_pure, prob_pure]
          simp
    rw [hEq]
    refine le_trans (prob_multi_winOnUser_le hv uStar hmaxW hmaxM Q qs M) ?_
    exact add_le_add (le_refl _) (mul_le_mul_left _ (epsBin_mono (hqs uStar)))
  have hUnion : prob winNoCol (fun opt => ∃ u : Fin U, opt = some u) ≤ ofNat U * B := by
    refine le_trans (prob_exists_fin_le winNoCol (fun u opt => opt = some u)) ?_
    have hfold := foldl_add_le_mul (List.finRange U) (fun u => prob winNoCol (fun opt => opt = some u)) B
      (fun u _ => hEach u)
    rwa [List.length_finRange] at hfold
  exact le_trans hsplit (add_le_add hUnion (prob_keyCollision_le p maxWotsCtr U))

/-- **General multi-user SUF-CMA bound** for `sufCmaGameMultiUser`. -/
theorem rom_suf_cma_security_multi_user {p : Params} (hv : p.Valid)
    (U : Nat) {maxWotsCtr maxMsgCtr : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (Q q : Nat) (qs : Fin U → Nat) (hqs : ∀ u : Fin U, qs u ≤ q)
    (M : (Fin U → Bytes) → MultiAdv U Q qs) :
    prob (sufCmaGameMultiUser p U maxWotsCtr maxMsgCtr Q qs M) (· = true) ≤
      ofNat U * (ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
        ofNat (Q + 1) * epsBin q p.h p.a p.k p.z) +
      ofFrac (U * (U - 1)) (2 ^ 128) (Nat.two_pow_pos 128) :=
  le_trans (sufCmaGameMultiUser_le_orCollision p U maxWotsCtr maxMsgCtr Q qs M)
    (rom_suf_cma_security_multi_user_or_collision hv U hmaxW hmaxM Q q qs hqs M)

/-- **Concrete `B_SLH_DSA_128` multi-user SUF-CMA bound (including key collisions)**: for the
`U`-key experiment with independently sampled key tables, search limits at most `2^32`, up to `2^34` signing
queries per key (`∀ u, qs u ≤ 2^34`), and any adaptive adversary `M` making at most `Q` hash queries:

  `Pr[win ∨ keyCollision] ≤ U * (13Q + 3441) / 2^130 + U*(U − 1) / 2^128`. -/
theorem B_SLH_DSA_128_suf_cma_multi_user_or_collision_tight (U : Nat)
    {maxWotsCtr maxMsgCtr : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (Q : Nat) (qs : Fin U → Nat) (hqs : ∀ u : Fin U, qs u ≤ 2 ^ 34)
    (M : (Fin U → Bytes) → MultiAdv U Q qs) :
    prob (sufCmaGameMultiUserOrCollision B_SLH_DSA_128 U maxWotsCtr maxMsgCtr Q qs M) (· = true) ≤
      ofNat U * ofFrac (13 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) +
      ofFrac (U * (U - 1)) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hv : B_SLH_DSA_128.Valid := (Params.valid_iff B_SLH_DSA_128).mp (by decide)
  have h1 := rom_suf_cma_security_multi_user_or_collision hv U hmaxW hmaxM Q (2 ^ 34) qs hqs M
  refine le_trans h1 (add_le_add (mul_le_mul_left (ofNat U) ?_) (le_refl _))
  have heps : epsBin (2 ^ 34) B_SLH_DSA_128.h B_SLH_DSA_128.a B_SLH_DSA_128.k B_SLH_DSA_128.z ≤
      ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) :=
    B_SLH_DSA_128_fors_cap (Nat.le_refl (2 ^ 34))
  have h2 := add_le_add (le_refl (ofFrac (3 * Q + 2 * B_SLH_DSA_128.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128)))
    (mul_le_mul_left (ofNat (Q + 1)) heps)
  refine le_trans h2 ?_
  have hhc : B_SLH_DSA_128.hashCalls = 430 := by decide
  rw [hhc]
  have hleft : ofFrac (3 * Q + 2 * 430) (2 ^ 128) (Nat.two_pow_pos 128) =
      ofFrac (12 * Q + 3440) (2 ^ 130) (Nat.two_pow_pos 130) := by
    rw [NNQ.eq_iff]
    have hpow : (2 : Nat) ^ 130 = 4 * 2 ^ 128 := by
      have h130 : (130 : Nat) = 2 + 128 := rfl
      have h22 : (2 : Nat) ^ 2 = 4 := rfl
      rw [h130, Nat.pow_add, h22]
    have h4 : (3 * Q + 2 * 430) * 4 = 12 * Q + 3440 := by
      rw [Nat.add_mul, Nat.mul_right_comm]
    rw [hpow, ← Nat.mul_assoc, h4]
  have hmul : ofNat (Q + 1) * ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) =
      ofFrac (Q + 1) (2 ^ 130) (Nat.two_pow_pos 130) := by
    change ofFrac (Q + 1) 1 _ * ofFrac 1 (2 ^ 130) _ = _
    rw [mul_ofFrac, NNQ.eq_iff]; simp
  rw [hleft, hmul, add_ofFrac_same, NNQ.le_iff]
  exact Nat.mul_le_mul_right _ (by omega)

/-- **Concrete `B_SLH_DSA_128` multi-user SUF-CMA bound** for `sufCmaGameMultiUser`:
`Pr[win] ≤ U * (13Q + 3441) / 2^130 + U*(U − 1) / 2^128`. -/
theorem B_SLH_DSA_128_suf_cma_multi_user_tight (U : Nat)
    {maxWotsCtr maxMsgCtr : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (Q : Nat) (qs : Fin U → Nat) (hqs : ∀ u : Fin U, qs u ≤ 2 ^ 34)
    (M : (Fin U → Bytes) → MultiAdv U Q qs) :
    prob (sufCmaGameMultiUser B_SLH_DSA_128 U maxWotsCtr maxMsgCtr Q qs M) (· = true) ≤
      ofNat U * ofFrac (13 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) +
      ofFrac (U * (U - 1)) (2 ^ 128) (Nat.two_pow_pos 128) :=
  le_trans (sufCmaGameMultiUser_le_orCollision B_SLH_DSA_128 U maxWotsCtr maxMsgCtr Q qs M)
    (B_SLH_DSA_128_suf_cma_multi_user_or_collision_tight U hmaxW hmaxM Q qs hqs M)

/-- Probability that any of `U` `B_SLH_DSA_128` users exhausts `maxWotsCtr = 2^32` during key
generation is at most `U / 2^16348`. -/
theorem B_SLH_DSA_128_multi_user_keygen_fail_le (U : Nat) :
    prob (sampleUserKeys B_SLH_DSA_128 (2 ^ 32) U) (·.isNone = true) ≤
      ofNat U * ofFrac 1 (2 ^ 16348) (Nat.two_pow_pos 16348) :=
  le_trans (prob_sampleUserKeys_none_le B_SLH_DSA_128 (2 ^ 32) U)
    (mul_le_mul_left (ofNat U) B_SLH_DSA_128_wots_search_fail_le)

/-! ## Section 6: Non-vacuity and `U = 1` exact equivalence -/

/-- Lift a single-user `Adv Q q` into a `U = 1` multi-user adversary `MultiAdv 1 Q (fun _ => q)`. -/
def liftSingleAdv : ∀ {Q q : Nat}, Adv Q q → MultiAdv 1 Q (fun _ => q)
  | _, _, .output ctx msg sig => .output 0 ctx msg sig
  | _, _, .hashQuery u k => .hashQuery u fun v => liftSingleAdv (k v)
  | _, q + 1, .signQuery ctx msg k =>
    .signQuery 0 ctx msg (Nat.zero_lt_succ q) fun opt =>
      cast (by congr 1; funext j; have hj : j = 0 := Fin.ext (by omega); subst hj; simp) (liftSingleAdv (k opt))

private theorem detMulti_one_eq (p : Params) (keys : Fin 1 → UserKey)
    (signeds : Fin 1 → List (Bytes × Vector UInt8 32)) (x : Bytes) :
    detMulti p keys signeds x =
      detReal p (keys 0).seed (keys 0).skSeed (keys 0).Y_pub (keys 0).Y_sec (keys 0).wctr (signeds 0) x := by
  unfold detMulti
  have hfr : List.finRange 1 = [(0 : Fin 1)] := rfl
  rw [hfr]; simp

private theorem runAdvMulti_liftSingle (p : Params) (keys : Fin 1 → UserKey) (maxMsgCtr : Nat) :
    ∀ {Q q : Nat} (A : Adv Q q)
      (entries : Fin 1 → List SignedEntry)
      (caches : Fin 1 → List (Bytes × Bytes × Option SigParts))
      (signeds : Fin 1 → List (Bytes × Vector UInt8 32))
      (tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes)
      (F : Bytes → Bytes → Bytes → List SignedEntry → List (Bytes × Vector UInt8 32) → List (Bytes × Vector UInt8 32) → NNQ),
      expect (runAdvMulti p keys maxMsgCtr (liftSingleAdv A) entries caches signeds tbl)
        (fun st => F st.ctx st.msg st.sig (st.entries 0) (st.signeds 0) st.tbl) =
      expect (runAdvRealMsgCtr p (keys 0).seed (keys 0).skSeed (keys 0).Y_pub (keys 0).Y_sec
          (keys 0).wctr maxMsgCtr A (entries 0) (caches 0) (signeds 0) tbl advQs)
        (fun st => F st.ctx st.msg st.sig st.entries st.signed st.tbl)
  | _, _, .output .., _, _, _, _, _, _ => rfl
  | _, _, .hashQuery x k, entries, caches, signeds, tbl, advQs, F => by
    unfold liftSingleAdv runAdvMulti runAdvRealMsgCtr
    have hdet : detMulti p keys signeds =
        detReal p (keys 0).seed (keys 0).skSeed (keys 0).Y_pub (keys 0).Y_sec (keys 0).wctr (signeds 0) :=
      funext (detMulti_one_eq p keys signeds)
    rw [hdet]
    cases totalLookup (detReal p (keys 0).seed (keys 0).skSeed (keys 0).Y_pub (keys 0).Y_sec (keys 0).wctr (signeds 0)) tbl x with
    | some v => exact runAdvMulti_liftSingle p keys maxMsgCtr (k v) entries caches signeds tbl (x :: advQs) F
    | none =>
      rw [expect_bind, expect_bind]
      exact expect_congr unifDigestVec fun v =>
        runAdvMulti_liftSingle p keys maxMsgCtr (k v) entries caches signeds ((x, v) :: tbl) (x :: advQs) F
  | Q, q + 1, .signQuery ctx msg k, entries, caches, signeds, tbl, advQs, F => by
    unfold liftSingleAdv runAdvMulti runAdvRealMsgCtr
    have hcast : ∀ (opt : Option SigParts)
        (hp : MultiAdv 1 Q (fun _ => q) = MultiAdv 1 Q (fun j => if j = (0 : Fin 1) then (q + 1) - 1 else q + 1))
        (e : Fin 1 → List SignedEntry)
        (c : Fin 1 → List (Bytes × Bytes × Option SigParts))
        (s : Fin 1 → List (Bytes × Vector UInt8 32)) (t : List (Bytes × Vector UInt8 32)),
        expect (runAdvMulti p keys maxMsgCtr (cast hp (liftSingleAdv (k opt))) e c s t)
          (fun st => F st.ctx st.msg st.sig (st.entries 0) (st.signeds 0) st.tbl) =
        expect (runAdvRealMsgCtr p (keys 0).seed (keys 0).skSeed (keys 0).Y_pub (keys 0).Y_sec
            (keys 0).wctr maxMsgCtr (k opt) (e 0) (c 0) (s 0) t advQs)
          (fun st => F st.ctx st.msg st.sig st.entries st.signed st.tbl) := by
      intro opt hp e c s t
      have hfn : (fun _ : Fin 1 => q) = (fun j => if j = 0 then (q + 1) - 1 else q + 1) := by
        funext j; have hj : j = 0 := Fin.ext (by omega); subst hj; simp
      have hgen : ∀ (qs' : Fin 1 → Nat) (heq : (fun _ => q) = qs')
          (hp' : MultiAdv 1 Q (fun _ => q) = MultiAdv 1 Q qs'),
          expect (runAdvMulti p keys maxMsgCtr (cast hp' (liftSingleAdv (k opt))) e c s t)
            (fun st => F st.ctx st.msg st.sig (st.entries 0) (st.signeds 0) st.tbl) =
          expect (runAdvRealMsgCtr p (keys 0).seed (keys 0).skSeed (keys 0).Y_pub (keys 0).Y_sec
              (keys 0).wctr maxMsgCtr (k opt) (e 0) (c 0) (s 0) t advQs)
            (fun st => F st.ctx st.msg st.sig st.entries st.signed st.tbl) := by
        intro qs' heq hp'; subst heq
        exact runAdvMulti_liftSingle p keys maxMsgCtr (k opt) e c s t advQs F
      exact hgen _ hfn hp
    by_cases hctx : ctx.length ≤ 255
    · simp only [hctx, ↓reduceIte]
      cases lookupCache (caches 0) ctx msg with
      | some res => exact hcast res _ entries caches signeds tbl
      | none =>
        rw [expect_bind, expect_bind]
        refine expect_congr unifSecret fun r => ?_
        have hdet_eq : (fun s_0 => detMulti p keys (fun j => if j = 0 then s_0 else signeds j)) =
            detReal p (keys 0).seed (keys 0).skSeed (keys 0).Y_pub (keys 0).Y_sec (keys 0).wctr := by
          funext s_0 x; rw [detMulti_one_eq]; simp
        rw [hdet_eq, expect_bind, expect_bind]
        refine expect_congr _ fun res => ?_
        cases res.1 with
        | none =>
          exact hcast none _ entries
            (fun j => if j = 0 then (ctx, msg, none) :: caches 0 else caches j)
            (fun j => if j = 0 then res.2 else signeds j) tbl
        | some p' =>
          rcases p' with ⟨ctr, v⟩
          let parts := signY p (keys 0).Y_pub (keys 0).Y_sec (keys 0).wctr r ctr v.toList
          let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
          exact hcast (some parts) _
            (fun j => if j = 0 then entry :: entries 0 else entries j)
            (fun j => if j = 0 then (ctx, msg, some parts) :: caches 0 else caches j)
            (fun j => if j = 0 then res.2 else signeds j) tbl
    · simp only [hctx, ↓reduceIte]
      exact hcast none _ entries caches signeds tbl

/-- At `U = 1`, `sufCmaGameMultiUser` has the exact same win probability as `sufCmaGameUniformPub`
averaged over a uniform 16-byte `PK.seed ← unifSecret`. -/
theorem sufCmaGameMultiUser_one_eq (p : Params) (maxWotsCtr maxMsgCtr Q q : Nat)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGameMultiUser p 1 maxWotsCtr maxMsgCtr Q (fun _ => q)
        (fun pks => liftSingleAdv (A (pks 0)))) (· = true) =
      expect unifSecret fun seed =>
        prob (sufCmaGameUniformPub p seed maxWotsCtr maxMsgCtr Q q A) (· = true) := by
  unfold sufCmaGameMultiUser sampleUserKeys sampleUserKey sufCmaGameUniformPub sufCmaGameRealMsgCtrWithRej
  simp only [prob_bind, expect_bind]
  refine expect_congr unifSecret fun seed => ?_
  refine expect_congr (samplePubWithWotsCtr p maxWotsCtr) fun opt => ?_
  cases opt with
  | none => simp [prob_pure, expect_pure]
  | some triple =>
    rcases triple with ⟨Y_pub, wctr, rejWots⟩
    simp only [expect_bind, expect_pure]
    refine expect_congr unifSecret fun skSeed => ?_
    refine expect_congr (sampleMap (secDomainAdrs p)) fun Y_sec => ?_
    let k0 : UserKey := ⟨seed, Y_pub, wctr, rejWots, skSeed, Y_sec⟩
    let keys : Fin 1 → UserKey := finCons k0 Fin.elim0
    have h0 : keys 0 = k0 := rfl
    have hpk0 : (keys 0).pk p = seed ++ pkRootY p Y_pub := rfl
    change expect (runAdvMulti p keys maxMsgCtr (liftSingleAdv (A (keys 0 |>.pk p)))
        (fun _ => []) (fun _ => []) (fun i => (keys i).rejWots) []) (fun st =>
      prob (.bind (finishVerify p (keys st.targetUser).seed (pkRootY p (keys st.targetUser).Y_pub)
          (detMulti p keys st.signeds) st.ctx st.msg st.sig st.tbl) fun vr =>
        .pure (vr.ok && isFreshForgery (st.entries st.targetUser) st.ctx st.msg st.sig)) (· = true)) = _
    have hfin0 : ∀ st : MultiGameState 1,
        prob (.bind (finishVerify p (keys st.targetUser).seed (pkRootY p (keys st.targetUser).Y_pub)
            (detMulti p keys st.signeds) st.ctx st.msg st.sig st.tbl) fun vr =>
          .pure (vr.ok && isFreshForgery (st.entries st.targetUser) st.ctx st.msg st.sig)) (· = true) =
        prob (.bind (finishVerify p seed (pkRootY p Y_pub)
            (detReal p seed skSeed Y_pub Y_sec wctr (st.signeds 0)) st.ctx st.msg st.sig st.tbl) fun vr =>
          .pure (vr.ok && isFreshForgery (st.entries 0) st.ctx st.msg st.sig)) (· = true) := fun st => by
      have hu : st.targetUser = 0 := Subsingleton.elim _ _
      rw [hu]
      have hdet : detMulti p keys st.signeds = detReal p seed skSeed Y_pub Y_sec wctr (st.signeds 0) := by
        funext x; exact detMulti_one_eq p keys st.signeds x
      rw [hdet]; rfl
    rw [expect_congr _ hfin0, hpk0]
    exact runAdvMulti_liftSingle p keys maxMsgCtr (A (seed ++ pkRootY p Y_pub))
      (fun _ => []) (fun _ => []) (fun i => (keys i).rejWots) [] []
      (fun ctx msg sig entries signed tbl =>
        prob (.bind (finishVerify p seed (pkRootY p Y_pub)
            (detReal p seed skSeed Y_pub Y_sec wctr signed) ctx msg sig tbl) fun vr =>
          .pure (vr.ok && isFreshForgery entries ctx msg sig)) (· = true))

/-- One-query replay adversary on user `u : Fin U`: requests a signature on `(ctx, msg)` from user
`u` and outputs that signature under user `u`. -/
def multiReplayAdv {U : Nat} (u : Fin U) (ctx msg : Bytes) :
    MultiAdv U 0 (fun j => if j = u then 1 else 0) :=
  .signQuery u ctx msg (by simp) fun
    | some parts => .output u ctx msg parts.bytes
    | none => .output u [] [] []

/-- Replaying a signature returned by user `u` on user `u` wins `sufCmaGameMultiUser` with
probability `0`. -/
theorem multiUser_replay_loses {p : Params} (hv : p.Valid) {U : Nat} (u : Fin U)
    (maxWotsCtr maxMsgCtr : Nat) (ctx msg : Bytes) :
    prob (sufCmaGameMultiUser p U maxWotsCtr maxMsgCtr 0 (fun j => if j = u then 1 else 0)
        (fun _ => multiReplayAdv u ctx msg)) (· = true) = 0 := by
  unfold sufCmaGameMultiUser
  rw [prob_bind, ← expect_zero (sampleUserKeys p maxWotsCtr U)]
  refine expect_congr (sampleUserKeys p maxWotsCtr U) fun opt => ?_
  cases opt with
  | none => simp [prob_pure]
  | some keys =>
    unfold multiReplayAdv runAdvMulti
    by_cases hctx : ctx.length ≤ 255
    · simp only [hctx, ↓reduceIte, lookupCache, List.find?_nil, prob_bind, expect_bind]
      rw [← expect_zero unifSecret]
      refine expect_congr unifSecret fun r => ?_
      rw [← expect_zero _]
      refine expect_congr _ fun res => ?_
      cases res.1 with
      | none =>
        simp only [runAdvMulti, expect_pure]
        have hsigLen_pos : 0 < p.sigLen := by have := Params.sigLen_eq ((Params.valid_iff p).mpr hv); omega
        have hvg : verifyGuard p ((keys u).seed ++ pkRootY p (keys u).Y_pub) [] [] = false := by
          unfold verifyGuard
          have hbeq : (([] : Bytes).length == p.sigLen) = false := beq_false_of_ne (by simp; omega)
          rw [hbeq, Bool.and_false]
        simp only [finishVerify, hvg, Bool.false_eq_true, ↓reduceIte, expect_pure, prob_pure]
        exact ite_eq_right (by simp)
      | some p' =>
        rcases p' with ⟨ctr, v⟩
        simp only [runAdvMulti, expect_pure]
        rw [← expect_zero _]
        refine expect_congr _ fun vr => ?_
        simp only [prob_pure]
        have hnot : isFreshForgery [⟨⟨ctx, msg, r, ctr⟩, signY p (keys u).Y_pub (keys u).Y_sec (keys u).wctr r ctr v.toList, v⟩]
            ctx msg (signY p (keys u).Y_pub (keys u).Y_sec (keys u).wctr r ctr v.toList).bytes = false := by
          simp [isFreshForgery]
        simp [hnot]
    · simp only [hctx, ↓reduceIte, runAdvMulti, prob_bind, expect_pure]
      have hsigLen_pos : 0 < p.sigLen := by have := Params.sigLen_eq ((Params.valid_iff p).mpr hv); omega
      have hvg : verifyGuard p ((keys u).seed ++ pkRootY p (keys u).Y_pub) [] [] = false := by
        unfold verifyGuard
        have hbeq : (([] : Bytes).length == p.sigLen) = false := beq_false_of_ne (by simp; omega)
        rw [hbeq, Bool.and_false]
      simp only [finishVerify, hvg, Bool.false_eq_true, ↓reduceIte, expect_pure, prob_pure]
      exact ite_eq_right (by simp)

/-- Polymorphic `U = 1` replay verification equality (avoids unfolding concrete parameters). -/
private theorem multiUser_one_replay_verifies_eq (p : Params) (maxWotsCtr maxMsgCtr : Nat)
    (ctx msg : Bytes) (hctx : ctx.length ≤ 255) :
    prob (.bind (sampleUserKeys p maxWotsCtr 1) fun
          | none => .pure false
          | some keys =>
            .bind (runAdvMulti p keys maxMsgCtr (multiReplayAdv (0 : Fin 1) ctx msg)
                (fun _ => []) (fun _ => []) (fun i => (keys i).rejWots) []) fun st =>
            let u := st.targetUser
            .bind (finishVerify p (keys u).seed (pkRootY p (keys u).Y_pub)
                (detMulti p keys st.signeds) st.ctx st.msg st.sig st.tbl) fun vr =>
            .pure (vr.ok && !isFreshForgery (st.entries u) st.ctx st.msg st.sig)) (· = true) =
    expect unifSecret fun seed =>
      prob (sufCmaGameUniformPubFull p seed maxWotsCtr maxMsgCtr 0 1
        (fun _ => replayAdv ctx msg))
        (fun
          | none => False
          | some (_, _, _, _, st, vr) =>
            vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) := by
  unfold sampleUserKeys sampleUserKey sufCmaGameUniformPubFull sufCmaGameRealMsgCtrWithRejFull
  simp only [prob_bind, expect_bind]
  refine expect_congr unifSecret fun seed => ?_
  refine expect_congr (samplePubWithWotsCtr p maxWotsCtr) fun opt => ?_
  cases opt with
  | none =>
    simp only [expect_pure, prob_pure]
    rw [ite_eq_right (by decide), ite_eq_right (fun h : False => h)]
  | some triple =>
    rcases triple with ⟨Y_pub, wctr, rejWots⟩
    simp only [expect_bind, expect_pure]
    refine expect_congr unifSecret fun skSeed => ?_
    refine expect_congr (sampleMap (secDomainAdrs p)) fun Y_sec => ?_
    let k0 : UserKey := ⟨seed, Y_pub, wctr, rejWots, skSeed, Y_sec⟩
    let keys : Fin 1 → UserKey := finCons k0 Fin.elim0
    have hdet : ∀ s : Fin 1 → List (Bytes × Vector UInt8 32),
        detMulti p keys s =
        detReal p seed skSeed Y_pub Y_sec wctr (s 0) := fun s => by
      funext x; exact detMulti_one_eq p keys s x
    unfold multiReplayAdv replayAdv runAdvMulti runAdvRealMsgCtr
    simp only [hctx, ↓reduceIte, lookupCache, List.find?_nil, expect_bind]
    refine expect_congr unifSecret fun r => ?_
    have hdet_fn : (fun s_0 => detMulti p keys (fun j => if j = 0 then s_0 else (keys j).rejWots)) =
        detReal p seed skSeed Y_pub Y_sec wctr := by
      funext s_0 x; rw [detMulti_one_eq]; simp [keys, k0, finCons]
    rw [hdet_fn, expect_bind]
    refine expect_congr _ fun res => ?_
    have h0 : keys 0 = k0 := rfl
    cases res.1 with
    | none =>
      simp only [runAdvMulti, runAdvRealMsgCtr, expect_pure, expect_bind]
      change expect (finishVerify p (keys 0).seed (pkRootY p (keys 0).Y_pub) (detMulti p keys (fun j => if j = 0 then res.2 else (keys j).rejWots)) [] [] [] []) _ = _
      rw [h0, hdet]
      dsimp only [k0]
      refine expect_congr _ fun vr => ?_
      by_cases h1 : vr.ok = true
      · by_cases h2 : isFreshForgery [] [] [] [] = true
        · rw [ite_eq_right (by simp [h1, h2]), ite_eq_right (by simp [h2])]
        · have h2f : isFreshForgery [] [] [] [] = false := by revert h2; cases isFreshForgery [] [] [] [] <;> simp
          rw [ite_eq_left (by simp [h1, h2f]), ite_eq_left ⟨h1, h2f⟩]
      · have h1f : vr.ok = false := by revert h1; cases vr.ok <;> simp
        rw [ite_eq_right (by simp [h1f]), ite_eq_right (fun h => h1 h.1)]
    | some p' =>
      rcases p' with ⟨ctr, v⟩
      simp only [runAdvMulti, runAdvRealMsgCtr, expect_pure, expect_bind]
      change expect (finishVerify p (keys 0).seed (pkRootY p (keys 0).Y_pub) (detMulti p keys (fun j => if j = 0 then res.2 else (keys j).rejWots)) ctx msg _ []) _ = _
      rw [h0, hdet]
      dsimp only [k0]
      refine expect_congr _ fun vr => ?_
      have hfc : finCons k0 Fin.elim0 0 = k0 := rfl
      simp only [↓reduceIte]
      change @ite NNQ ((vr.ok && !isFreshForgery [⟨⟨ctx, msg, r, ctr⟩, signY p (finCons k0 Fin.elim0 0).Y_pub (finCons k0 Fin.elim0 0).Y_sec (finCons k0 Fin.elim0 0).wctr r ctr v.toList, v⟩] ctx msg (signY p (finCons k0 Fin.elim0 0).Y_pub (finCons k0 Fin.elim0 0).Y_sec (finCons k0 Fin.elim0 0).wctr r ctr v.toList).bytes) = true) _ 1 0 = _
      rw [hfc]
      dsimp only [k0]
      let b := isFreshForgery [⟨⟨ctx, msg, r, ctr⟩, signY p Y_pub Y_sec wctr r ctr v.toList, v⟩] ctx msg (signY p Y_pub Y_sec wctr r ctr v.toList).bytes
      by_cases h1 : vr.ok = true
      · by_cases h2 : b = true
        · rw [ite_eq_right (by simp [h1, h2, b]), ite_eq_right (by simp [h2, b])]
        · have h2f : b = false := by revert h2; cases b <;> simp
          rw [ite_eq_left (by simp [h1, h2f, b]), ite_eq_left ⟨h1, h2f⟩]
      · have h1f : vr.ok = false := by revert h1; cases vr.ok <;> simp
        rw [ite_eq_right (by simp [h1f]), ite_eq_right (fun h => h1 h.1)]

/-- Non-vacuity of `sufCmaGameMultiUser`: at `U = 1`, `maxWotsCtr = maxMsgCtr = 2^32`, and
`ctx.length ≤ 255`, the 1-query replay adversary obtains a signature accepted by `BSlhDsa128.verify`
on the shared oracle with probability at least `1 − 1 / 2^8191`. -/
theorem B_SLH_DSA_128_multiUser_one_replay_verifies_ge (ctx msg : Bytes) (hctx : ctx.length ≤ 255) :
    (1 : NNQ) ≤
      prob (.bind (sampleUserKeys B_SLH_DSA_128 (2 ^ 32) 1) fun
            | none => .pure false
            | some keys =>
              .bind (runAdvMulti B_SLH_DSA_128 keys (2 ^ 32) (multiReplayAdv (0 : Fin 1) ctx msg)
                  (fun _ => []) (fun _ => []) (fun i => (keys i).rejWots) []) fun st =>
              let u := st.targetUser
              .bind (finishVerify B_SLH_DSA_128 (keys u).seed (pkRootY B_SLH_DSA_128 (keys u).Y_pub)
                  (detMulti B_SLH_DSA_128 keys st.signeds) st.ctx st.msg st.sig st.tbl) fun vr =>
              .pure (vr.ok && !isFreshForgery (st.entries u) st.ctx st.msg st.sig)) (· = true) +
      ofFrac 1 (2 ^ 8191) (Nat.two_pow_pos 8191) := by
  rw [multiUser_one_replay_verifies_eq B_SLH_DSA_128 (2 ^ 32) (2 ^ 32) ctx msg hctx,
    ← expect_const unifSecret (ofFrac 1 (2 ^ 8191) (Nat.two_pow_pos 8191)),
    ← expect_add, ← expect_const unifSecret (1 : NNQ)]
  refine expect_le_of_prob_one_any prob_unifSecret_length fun seed hseed => ?_
  exact B_SLH_DSA_128_replayAdv_uniformPub_verifies_ge hseed hctx

end Security
end BSlhDsa128
