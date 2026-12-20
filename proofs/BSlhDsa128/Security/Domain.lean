import BSlhDsa128.Security.Dist
import BSlhDsa128.Security.Extraction

/-! # ROM domain, trace determinism, random address tables, and valid signing digests

Support module for the Random Oracle Model SUF-CMA reduction (`BSlhDsa128.Security.Rom`):

- `tweakInput_inDomain_inj`: injectivity of `tweakInput seed a payload` on `Adrs.InDomain p`;
- `verifyT_log_length_le`: unconditional bound `(verifyT p pk ctx msg sig).log.length ≤ p.hashCalls`
  (accepting or rejecting);
- `DeterministicTrace` and `verifyT_deterministicTrace`: prefix and full extensionality of `BSlhDsa128.verifyT`
  across hash interpretations, justifying lazy random-oracle evaluation of `verifyT`;
- `secDomainAdrs` / `keyDomainAdrs`: duplicate-free finite enumerations of secret and key-determined
  addresses, with `sampleMap`, `sampleMap_eval_take16_le`, and `sampleMap_split`;
- `unifValidDigest` / `unifValidDigests`: uniform 32-byte digests conditioned on `zeroOK p dg = true`,
  whose pushforward onto `(leafIndex, forsIndex)` has expected hit probability `epsBin q p.h p.a p.k p.z`. -/

namespace BSlhDsa128
namespace Security

open NNQ Dist

/-! ## Address-domain injectivity and unconditional `verifyT` log bound -/

/-- For valid parameters and addresses in the domain, `tweakInput seed a payload` determines both
the address `a` and the payload `payload`. -/
theorem tweakInput_inDomain_inj {p : Params} (hv : p.Valid) {seed payload1 payload2 : Bytes}
    {a1 a2 : Adrs} (h1 : a1.InDomain p) (h2 : a2.InDomain p)
    (heq : tweakInput seed a1 payload1 = tweakInput seed a2 payload2) :
    a1 = a2 ∧ payload1 = payload2 := by
  obtain ⟨-, henc, hpl⟩ := tweakInput_inj' rfl heq
  exact ⟨Adrs.encode_injective_on_domain ((Params.valid_iff p).mpr hv) h1 h2 henc, hpl⟩

/-- The randomizer `R` starts at byte offset 28 of `msgInput seed root r ctx msg ctr`. -/
theorem slice_msgInput_r {seed root r ctx msg ctr : Bytes}
    (hs : seed.length = 16) (hr : r.length = 16) :
    slice (msgInput seed root r ctx msg ctr) 28 16 = r := by
  unfold msgInput tweakInput slice
  have hpre : (seed ++ Adrs.msgDigest.encode).length = 28 := by
    rw [List.length_append, hs, Adrs.encode_length]
  have heq : seed ++ Adrs.msgDigest.encode ++ (r ++ root ++ [0, UInt8.ofNat ctx.length] ++ ctx ++ msg ++ ctr) =
      (seed ++ Adrs.msgDigest.encode) ++ (r ++ (root ++ [0, UInt8.ofNat ctx.length] ++ ctx ++ msg ++ ctr)) := by
    simp only [List.append_assoc]
  rw [heq, List.drop_left' hpre, List.take_left' hr]

section VerifyLogLe

variable [HashModel]

private theorem wotsPkFromSig_log_length_le (p : Params) (seed : Bytes) (j g : Nat)
    (node ctr vals : Bytes) :
    (wotsPkFromSig p seed j g node ctr vals).log.length ≤ p.T + 2 := by
  unfold wotsPkFromSig
  simp only [Traced.log_bind, hash_log]
  cases hcs : digits p (hash (wotsDigestInput seed j g node ctr)).val with
  | none => simp
  | some cs =>
    simp only [Traced.log_bind, Traced.log_pure, th_log, List.length_append, List.length_cons,
      List.length_nil, chainEnds_log_length, digits_steps hcs]
    omega

private theorem layers_log_length_le (p : Params) (seed : Bytes) (idx : Nat) :
    ∀ (j s : Nat) (ts : List (Nat × Nat)) (Ls : List LayerPart) (P : Bytes),
      (layers p seed idx j s ts Ls P).log.length ≤ layersCalls p ts
  | _, _, [], _, _ => by simp [layers]
  | _, _, _ :: _, [], _ => by simp [layers]
  | j, s, (hj, qj) :: ts, L :: Ls, P => by
    unfold layers
    simp only [Traced.log_bind]
    have hw := wotsPkFromSig_log_length_le p seed j (idx / 2 ^ s) P L.ctr L.chains
    cases hpk : (wotsPkFromSig p seed j (idx / 2 ^ s) P L.ctr L.chains).val with
    | none =>
      simp only [Traced.log_pure, List.length_append, List.length_nil, Nat.add_zero]
      cases ts with
      | nil => simp only [layersCalls]; omega
      | cons u us => simp only [layersCalls]; omega
    | some pk =>
      cases ts with
      | nil =>
        simp only [Traced.log_bind, Traced.log_pure, List.length_append, climb_log_length,
          List.length_nil, layersCalls]
        omega
      | cons u us =>
        simp only [Traced.log_bind, List.length_append, climbTop_log, climb_log_length, layersCalls]
        have ih := layers_log_length_le p seed idx (j + 1) (s + hj) (u :: us) Ls
          (climbTop seed (treeAdrs j (idx / 2 ^ s / 2 ^ hj)) (sched (hj - 1) qj)
            (idx / 2 ^ s % 2 ^ hj) pk L.path).val
        omega

/-- Every verification (accepting or rejecting) evaluates the hash at most `p.hashCalls` times. -/
theorem verifyT_log_length_le (p : Params) (pk ctx msg sig : Bytes) :
    (verifyT p pk ctx msg sig).log.length ≤ p.hashCalls := by
  unfold verifyT
  split
  · rename_i hc
    have hv := (Params.valid_iff p).mp hc.1
    have hne : p.trees ≠ [] := fun e => by
      have := hv.d_pos; rw [← hv.trees_length, e] at this; simp at this
    have hE := layersCalls_eq p p.trees hne hv.trees_ok
    rw [hv.trees_length] at hE
    have hfq := hv.fq_lt
    have hcalls : p.hashCalls = 2 + p.k * (p.a - p.fq) + layersCalls p p.trees := by
      simp only [Params.hashCalls]
      have := hv.d_pos
      omega
    simp only [Traced.log_bind, boundSeedT_val, boundSeedT_log, hash_log]
    split
    · simp only [Traced.log_bind, Traced.log_pure, List.length_append, List.length_cons,
        List.length_nil, forsTops_log_length, parse, parseFors_length,
        sched_length _ _ (by omega : 2 * p.fq ≤ p.a - 1)]
      have hL := layers_log_length_le p (boundSeed p (pk.take 16))
        (leafIndex p (hash (msgInput (boundSeed p (pk.take 16)) (pk.drop 16) (sig.take 16) ctx msg (slice sig 16 4))).val)
        0 0 p.trees
        (parseLayers p p.trees (sig.drop (20 + p.k * p.forsPartLen)))
        (forsTops p (boundSeed p (pk.take 16))
          (leafIndex p (hash (msgInput (boundSeed p (pk.take 16)) (pk.drop 16) (sig.take 16) ctx msg (slice sig 16 4))).val)
          (hash (msgInput (boundSeed p (pk.take 16)) (pk.drop 16) (sig.take 16) ctx msg (slice sig 16 4))).val
          0 (parseFors (pathLen (sched p.a p.fq)) p.k (sig.drop 20))).val.flatten
      have hkf : p.k * (1 + (p.a - 1 - p.fq)) = p.k * (p.a - p.fq) := by congr 1; omega
      omega
    · simp only [Traced.log_pure, List.length_append, List.length_cons, List.length_nil]
      omega
  · simp

end VerifyLogLe

/-! ## Prefix and full extensionality of `Traced` computations and `verifyT` -/

/-- A `HashModel`-parametric `Traced` computation is prefix-deterministic: if `h1` and `h2` agree
on the first `n` hash inputs logged under `h1`, then either `h1` finished within `n` calls (in which
case both value and log agree identically) or both runs agree on the first `n + 1` logged inputs
(so the next hash input `log[n]` is identical). -/
structure DeterministicTrace {α : Type} (T : HashModel → Traced α) : Prop where
  step : ∀ (h1 h2 : HashModel) (n : Nat),
    (∀ i < n, ∀ u, (T h1).log[i]? = some u → h1.sha256 u = h2.sha256 u) →
    if (T h1).log.length ≤ n then T h1 = T h2
    else (T h1).log.take (n + 1) = (T h2).log.take (n + 1)

theorem DeterministicTrace.eq_of_agree {α : Type} {T : HashModel → Traced α}
    (hT : DeterministicTrace T) {h1 h2 : HashModel}
    (hagree : ∀ u ∈ (T h1).log, h1.sha256 u = h2.sha256 u) :
    T h1 = T h2 := by
  have h := hT.step h1 h2 (T h1).log.length fun i _ u hget =>
    hagree u (List.mem_of_getElem? hget)
  rwa [ite_eq_left (Nat.le_refl _)] at h

theorem DeterministicTrace.pure {α : Type} (a : α) :
    DeterministicTrace (fun _ : HashModel => (Pure.pure a : Traced α)) := ⟨by
  intro h1 h2 n _
  simp [Pure.pure]⟩

theorem DeterministicTrace.hash (u : Bytes) :
    DeterministicTrace (fun h : HashModel => @BSlhDsa128.hash h u) := ⟨by
  intro h1 h2 n hag
  cases n with
  | zero =>
    simp [BSlhDsa128.hash]
  | succ n =>
    simp only [BSlhDsa128.hash, List.length_cons, List.length_nil, Nat.zero_add,
      ite_eq_left (Nat.succ_le_succ (Nat.zero_le n))]
    have h0 := hag 0 (Nat.zero_lt_succ n) u rfl
    rw [h0]⟩

private theorem list_take_append_left {α : Type} (xs ys : List α) (k : Nat) (hk : k ≤ xs.length) :
    (xs ++ ys).take k = xs.take k := by
  rw [List.take_append_of_le_length hk]

theorem DeterministicTrace.bind {α β : Type} {X : HashModel → Traced α}
    {F : α → HashModel → Traced β}
    (hX : DeterministicTrace X) (hF : ∀ a, DeterministicTrace (F a)) :
    DeterministicTrace (fun h : HashModel => X h >>= fun a => F a h) := ⟨by
  intro h1 h2 n hag
  by_cases hlen : (X h1).log.length ≤ n
  · have hXag : ∀ i < (X h1).log.length, ∀ u, (X h1).log[i]? = some u → h1.sha256 u = h2.sha256 u := by
      intro i hi u hget
      refine hag i (Nat.lt_of_lt_of_le hi hlen) u ?_
      simp only [Traced.log_bind, List.getElem?_append_left hi, hget]
    have hXeq := hX.step h1 h2 (X h1).log.length hXag
    rw [ite_eq_left (Nat.le_refl _)] at hXeq
    have hFag : ∀ i < n - (X h1).log.length, ∀ u,
        (F (X h1).val h1).log[i]? = some u → h1.sha256 u = h2.sha256 u := by
      intro i hi u hget
      refine hag ((X h1).log.length + i) (by omega) u ?_
      simp only [Traced.log_bind, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, hget]
    have hFres := (hF (X h1).val).step h1 h2 (n - (X h1).log.length) hFag
    have hXv : (X h1).val = (X h2).val := congrArg Traced.val hXeq
    have hXl : (X h1).log = (X h2).log := congrArg Traced.log hXeq
    by_cases htot : (X h1 >>= fun a => F a h1).log.length ≤ n
    · have hFlen : (F (X h1).val h1).log.length ≤ n - (X h1).log.length := by
        simp only [Traced.log_bind, List.length_append] at htot; omega
      rw [ite_eq_left hFlen] at hFres
      rw [ite_eq_left htot]
      exact Traced.ext
        (by simp only [Traced.val_bind, ← hXv, hFres])
        (by simp only [Traced.log_bind, ← hXv, ← hXl, hFres])
    · have hFlen : ¬ ((F (X h1).val h1).log.length ≤ n - (X h1).log.length) := by
        simp only [Traced.log_bind, List.length_append] at htot; omega
      rw [ite_eq_right hFlen] at hFres
      rw [ite_eq_right htot]
      simp only [Traced.log_bind, ← hXv, ← hXl, List.take_append]
      rw [show n + 1 - (X h1).log.length = n - (X h1).log.length + 1 by omega, hFres]
  · have hlt : n < (X h1).log.length := by omega
    have hXag : ∀ i < n, ∀ u, (X h1).log[i]? = some u → h1.sha256 u = h2.sha256 u := by
      intro i hi u hget
      refine hag i hi u ?_
      simp only [Traced.log_bind, List.getElem?_append_left (Nat.lt_trans hi hlt), hget]
    have hXres := hX.step h1 h2 n hXag
    rw [ite_eq_right hlen] at hXres
    have htot : ¬ ((X h1 >>= fun a => F a h1).log.length ≤ n) := by
      simp only [Traced.log_bind, List.length_append]; omega
    rw [ite_eq_right htot]
    have h2len : n + 1 ≤ (X h2).log.length := by
      have hl := congrArg List.length hXres
      simp only [List.length_take] at hl
      omega
    simp only [Traced.log_bind]
    rw [list_take_append_left _ _ _ (by omega), list_take_append_left _ _ _ h2len, hXres]⟩

theorem DeterministicTrace.th (seed : Bytes) (a : Adrs) (x : Bytes) :
    DeterministicTrace (fun h : HashModel => @BSlhDsa128.th h seed a x) :=
  DeterministicTrace.bind (DeterministicTrace.hash _) fun _ => DeterministicTrace.pure _

private theorem DeterministicTrace.chain (seed : Bytes) (j g i : Nat) :
    ∀ (x : Bytes) (start s : Nat),
      DeterministicTrace (fun h : HashModel => @BSlhDsa128.chain h seed j g i x start s)
  | x, _, 0 => DeterministicTrace.pure x
  | _, start, s + 1 =>
    DeterministicTrace.bind (DeterministicTrace.th ..) fun y =>
      DeterministicTrace.chain seed j g i y (start + 1) s

private theorem DeterministicTrace.chainEnds (p : Params) (seed : Bytes) (j g : Nat) :
    ∀ (cs : List Nat) (vals : Bytes) (i : Nat),
      DeterministicTrace (fun h : HashModel => @BSlhDsa128.chainEnds h p seed j g cs vals i)
  | [], _, _ => DeterministicTrace.pure []
  | _ :: cs, vals, i =>
    DeterministicTrace.bind (DeterministicTrace.chain ..) fun e =>
    DeterministicTrace.bind (DeterministicTrace.chainEnds p seed j g cs (vals.drop 16) (i + 1)) fun es =>
    DeterministicTrace.pure (e :: es)

private theorem DeterministicTrace.wotsPkFromSig (p : Params) (seed : Bytes) (j g : Nat)
    (node ctr vals : Bytes) :
    DeterministicTrace (fun h : HashModel => @BSlhDsa128.wotsPkFromSig h p seed j g node ctr vals) := by
  unfold BSlhDsa128.wotsPkFromSig
  refine DeterministicTrace.bind (DeterministicTrace.hash _) fun dg => ?_
  cases digits p dg with
  | none => exact DeterministicTrace.pure none
  | some cs =>
    refine DeterministicTrace.bind (DeterministicTrace.chainEnds ..) fun ends => ?_
    refine DeterministicTrace.bind (DeterministicTrace.th ..) fun pk => ?_
    exact DeterministicTrace.pure (some pk)

private theorem DeterministicTrace.climb (seed : Bytes) (adrs : Nat → Nat → Adrs) :
    ∀ (bs : List Nat) (t pos : Nat) (node path : Bytes),
      DeterministicTrace (fun h : HashModel => @BSlhDsa128.climb h seed adrs bs t pos node path)
  | [], _, _, node, _ => DeterministicTrace.pure node
  | b :: bs, t, pos, _, path =>
    DeterministicTrace.bind (DeterministicTrace.th ..) fun parent =>
      DeterministicTrace.climb seed adrs bs (t + 1) (pos / 2 ^ b) parent (path.drop (16 * (2 ^ b - 1)))

private theorem DeterministicTrace.climbTop (seed : Bytes) (adrs : Nat → Nat → Adrs)
    (bs : List Nat) (pos : Nat) (node path : Bytes) :
    DeterministicTrace (fun h : HashModel => @BSlhDsa128.climbTop h seed adrs bs pos node path) :=
  DeterministicTrace.bind (DeterministicTrace.climb ..) fun _ => DeterministicTrace.pure _

private theorem DeterministicTrace.forsTops (p : Params) (seed : Bytes) (g0 : Nat) (dg : Bytes) :
    ∀ (i : Nat) (fs : List ForsPart),
      DeterministicTrace (fun h : HashModel => @BSlhDsa128.forsTops h p seed g0 dg i fs)
  | _, [] => DeterministicTrace.pure []
  | i, _ :: fs =>
    DeterministicTrace.bind (DeterministicTrace.th ..) fun _ =>
    DeterministicTrace.bind (DeterministicTrace.climbTop ..) fun top =>
    DeterministicTrace.bind (DeterministicTrace.forsTops p seed g0 dg (i + 1) fs) fun tops =>
    DeterministicTrace.pure (top :: tops)

private theorem DeterministicTrace.layers (p : Params) (seed : Bytes) (idx : Nat) :
    ∀ (j s : Nat) (ts : List (Nat × Nat)) (Ls : List LayerPart) (P : Bytes),
      DeterministicTrace (fun h : HashModel => @BSlhDsa128.layers h p seed idx j s ts Ls P)
  | _, _, [], _, _ => DeterministicTrace.pure none
  | _, _, _ :: _, [], _ => DeterministicTrace.pure none
  | j, s, (hj, qj) :: ts, L :: Ls, P => by
    unfold BSlhDsa128.layers
    refine DeterministicTrace.bind (DeterministicTrace.wotsPkFromSig ..) fun r => ?_
    cases r with
    | none => exact DeterministicTrace.pure none
    | some pk =>
      cases ts with
      | nil =>
        exact DeterministicTrace.bind (DeterministicTrace.climb ..) fun root =>
          DeterministicTrace.pure (some root)
      | cons u us =>
        exact DeterministicTrace.bind (DeterministicTrace.climbTop ..) fun next =>
          DeterministicTrace.layers p seed idx (j + 1) (s + hj) (u :: us) Ls next

/-- `BSlhDsa128.verifyT` is prefix-deterministic in its `HashModel`. -/
theorem verifyT_deterministicTrace (p : Params) (pk ctx msg sig : Bytes) :
    DeterministicTrace (fun h : HashModel => @BSlhDsa128.verifyT h p pk ctx msg sig) := by
  unfold BSlhDsa128.verifyT
  split
  · refine DeterministicTrace.bind (DeterministicTrace.th (pk.take 16) .params p.enc) fun seed => ?_
    refine DeterministicTrace.bind (DeterministicTrace.hash _) fun dg => ?_
    by_cases hz : zeroOK p dg = true
    · simp only [hz, ↓reduceIte]
      refine DeterministicTrace.bind (DeterministicTrace.forsTops ..) fun tops => ?_
      refine DeterministicTrace.bind (DeterministicTrace.layers ..) fun top => ?_
      exact DeterministicTrace.pure _
    · simp only [hz]
      exact DeterministicTrace.pure false
  · exact DeterministicTrace.pure false

/-! ## Finite enumerations of domain addresses (`secDomainAdrs`, `keyDomainAdrs`) -/

/-- Key-determined addresses: every address in `Adrs.InDomain p` except Type 6 (`msgDigest`). -/
def IsKeyDomain (p : Params) (a : Adrs) : Prop :=
  a.InDomain p ∧ a ≠ .msgDigest

/-- Secret-output addresses: `.wotsPrf` (type 7), `.forsPrf` (type 8), and `.wotsHash` (type 0)
within `Adrs.InDomain p`. -/
def IsSecDomain (p : Params) (a : Adrs) : Prop :=
  a.InDomain p ∧ match a with
    | .wotsHash _ _ _ _ | .wotsPrf _ _ _ | .forsPrf _ _ => True
    | _ => False

/-- Public-output key addresses: `.wotsPk` (type 1), `.tree` (type 2), `.forsTree` (type 3),
`.wotsDigest` (type 5), and `.params` (type 9) within `Adrs.InDomain p`. -/
def IsPubDomain (p : Params) (a : Adrs) : Prop :=
  a.InDomain p ∧ match a with
    | .wotsPk _ _ | .tree _ _ _ _ | .forsTree _ _ _ | .wotsDigest _ _ | .params => True
    | _ => False

private theorem nodup_flatMap {α β : Type} {xs : List α} {f : α → List β}
    (hxs : xs.Nodup)
    (hf : ∀ x ∈ xs, (f x).Nodup)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z, z ∈ f x → z ∈ f y → x = y) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.nodup_cons] at hxs ⊢
    rw [List.nodup_append]
    refine ⟨hf x (List.mem_cons_self ..), ih hxs.2 (fun y hy => hf y (List.mem_cons_of_mem _ hy))
      (fun a ha b hb z hza hzb =>
        hdisj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) z hza hzb), ?_⟩
    intro z hz1 w hw hzw
    subst hzw
    rw [List.mem_flatMap] at hw
    obtain ⟨y, hy, hzy⟩ := hw
    have hxy := hdisj x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy) z hz1 hzy
    subst hxy
    exact hxs.1 hy

private theorem nodup_map_inj {α β : Type} {xs : List α} {f : α → β}
    (hxs : xs.Nodup) (hinj : ∀ a b, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hxs ⊢
    refine ⟨fun hmem => ?_, ih hxs.2⟩
    rw [List.mem_map] at hmem
    obtain ⟨y, hy, hfy⟩ := hmem
    have hxy := hinj y x hfy
    subst hxy
    exact hxs.1 hy

private theorem nodup_append_disj {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hd : ∀ a, a ∈ xs → a ∉ ys) : (xs ++ ys).Nodup := by
  rw [List.nodup_append]
  exact ⟨hx, hy, fun a ha b hb hab => hd a ha (hab ▸ hb)⟩

/-- Enumeration of all in-domain `.wotsHash` addresses. -/
def wotsHashAdrs (p : Params) : List Adrs :=
  (List.range p.d).flatMap fun j =>
  (List.range (2 ^ (p.h - (p.heights.take j).sum))).flatMap fun g =>
  (List.range p.l).flatMap fun i =>
  (List.range (p.w - 1)).map fun pos =>
    .wotsHash j g i pos

/-- Enumeration of all in-domain `.wotsPrf` addresses. -/
def wotsPrfAdrs (p : Params) : List Adrs :=
  (List.range p.d).flatMap fun j =>
  (List.range (2 ^ (p.h - (p.heights.take j).sum))).flatMap fun g =>
  (List.range p.l).map fun i =>
    .wotsPrf j g i

/-- Enumeration of all in-domain `.forsPrf` addresses. -/
def forsPrfAdrs (p : Params) : List Adrs :=
  (List.range (2 ^ p.h)).flatMap fun g =>
  (List.range (p.k * 2 ^ p.a)).map fun m =>
    .forsPrf g m

/-- Enumeration of all in-domain `.wotsPk` addresses. -/
def wotsPkAdrs (p : Params) : List Adrs :=
  (List.range p.d).flatMap fun j =>
  (List.range (2 ^ (p.h - (p.heights.take j).sum))).map fun g =>
    .wotsPk j g

/-- Enumeration of all in-domain `.tree` addresses. -/
def treeDomAdrs (p : Params) : List Adrs :=
  (List.range p.d).flatMap fun j =>
  (List.range (2 ^ (p.h - (p.heights.take (j + 1)).sum))).flatMap fun t =>
  (List.range (p.heights.getD j 0 - p.quats.getD j 0)).flatMap fun k =>
  (List.range (2 ^ (p.heights.getD j 0 - shift (p.quats.getD j 0) (k + 1)))).map fun m =>
    .tree j t (k + 1) m

/-- Enumeration of all in-domain `.forsTree` addresses. -/
def forsTreeDomAdrs (p : Params) : List Adrs :=
  (List.range (2 ^ p.h)).flatMap fun g =>
  (List.range (p.a - p.fq + 1)).flatMap fun lv =>
  (List.range (p.k * 2 ^ (p.a - shift p.fq lv))).map fun m =>
    .forsTree g lv m

/-- Enumeration of all in-domain `.wotsDigest` addresses. -/
def wotsDigestDomAdrs (p : Params) : List Adrs :=
  (List.range p.d).flatMap fun j =>
  (List.range (2 ^ (p.h - (p.heights.take j).sum))).map fun g =>
    .wotsDigest j g

/-- Duplicate-free enumeration of all secret-output addresses (`type ∈ {0, 7, 8}`). -/
def secDomainAdrs (p : Params) : List Adrs :=
  wotsHashAdrs p ++ wotsPrfAdrs p ++ forsPrfAdrs p

/-- Duplicate-free enumeration of all public-output key addresses (`type ∈ {1, 2, 3, 5, 9}`). -/
def pubDomainAdrs (p : Params) : List Adrs :=
  .params :: (wotsPkAdrs p ++ treeDomAdrs p ++ forsTreeDomAdrs p ++ wotsDigestDomAdrs p)

/-- Duplicate-free enumeration of all key-determined addresses (`Adrs.InDomain p` minus `msgDigest`). -/
def keyDomainAdrs (p : Params) : List Adrs :=
  secDomainAdrs p ++ pubDomainAdrs p

private theorem mem_wotsHashAdrs (p : Params) (a : Adrs) :
    a ∈ wotsHashAdrs p ↔
      ∃ j g i pos, a = .wotsHash j g i pos ∧
        j < p.d ∧ g < 2 ^ (p.h - (p.heights.take j).sum) ∧ i < p.l ∧ pos < p.w - 1 := by
  simp only [wotsHashAdrs, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, g, hg, i, hi, pos, hpos, rfl⟩
    exact ⟨j, g, i, pos, rfl, hj, hg, hi, hpos⟩
  · rintro ⟨j, g, i, pos, rfl, hj, hg, hi, hpos⟩
    exact ⟨j, hj, g, hg, i, hi, pos, hpos, rfl⟩

private theorem mem_wotsPrfAdrs (p : Params) (a : Adrs) :
    a ∈ wotsPrfAdrs p ↔
      ∃ j g i, a = .wotsPrf j g i ∧
        j < p.d ∧ g < 2 ^ (p.h - (p.heights.take j).sum) ∧ i < p.l := by
  simp only [wotsPrfAdrs, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, g, hg, i, hi, rfl⟩; exact ⟨j, g, i, rfl, hj, hg, hi⟩
  · rintro ⟨j, g, i, rfl, hj, hg, hi⟩; exact ⟨j, hj, g, hg, i, hi, rfl⟩

private theorem mem_forsPrfAdrs (p : Params) (a : Adrs) :
    a ∈ forsPrfAdrs p ↔
      ∃ g m, a = .forsPrf g m ∧ g < 2 ^ p.h ∧ m < p.k * 2 ^ p.a := by
  simp only [forsPrfAdrs, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨g, hg, m, hm, rfl⟩; exact ⟨g, m, rfl, hg, hm⟩
  · rintro ⟨g, m, rfl, hg, hm⟩; exact ⟨g, hg, m, hm, rfl⟩

private theorem mem_wotsPkAdrs (p : Params) (a : Adrs) :
    a ∈ wotsPkAdrs p ↔
      ∃ j g, a = .wotsPk j g ∧ j < p.d ∧ g < 2 ^ (p.h - (p.heights.take j).sum) := by
  simp only [wotsPkAdrs, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, g, hg, rfl⟩; exact ⟨j, g, rfl, hj, hg⟩
  · rintro ⟨j, g, rfl, hj, hg⟩; exact ⟨j, hj, g, hg, rfl⟩

private theorem mem_treeDomAdrs (p : Params) (a : Adrs) :
    a ∈ treeDomAdrs p ↔
      ∃ j t lv m, a = .tree j t lv m ∧
        j < p.d ∧ t < 2 ^ (p.h - (p.heights.take (j + 1)).sum) ∧
        1 ≤ lv ∧ lv ≤ p.heights.getD j 0 - p.quats.getD j 0 ∧
        m < 2 ^ (p.heights.getD j 0 - shift (p.quats.getD j 0) lv) := by
  simp only [treeDomAdrs, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, t, ht, k, hk, m, hm, rfl⟩
    exact ⟨j, t, k + 1, m, rfl, hj, ht, by omega, by omega, hm⟩
  · rintro ⟨j, t, lv, m, rfl, hj, ht, h1, h2, hm⟩
    refine ⟨j, hj, t, ht, lv - 1, by omega, m, ?_, ?_⟩
    · rw [Nat.sub_add_cancel h1]; exact hm
    · rw [Nat.sub_add_cancel h1]

private theorem mem_forsTreeDomAdrs (p : Params) (a : Adrs) :
    a ∈ forsTreeDomAdrs p ↔
      ∃ g lv m, a = .forsTree g lv m ∧
        g < 2 ^ p.h ∧ lv ≤ p.a - p.fq ∧ m < p.k * 2 ^ (p.a - shift p.fq lv) := by
  simp only [forsTreeDomAdrs, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨g, hg, lv, hlv, m, hm, rfl⟩
    exact ⟨g, lv, m, rfl, hg, by omega, hm⟩
  · rintro ⟨g, lv, m, rfl, hg, hlv, hm⟩
    exact ⟨g, hg, lv, by omega, m, hm, rfl⟩

private theorem mem_wotsDigestDomAdrs (p : Params) (a : Adrs) :
    a ∈ wotsDigestDomAdrs p ↔
      ∃ j g, a = .wotsDigest j g ∧ j < p.d ∧ g < 2 ^ (p.h - (p.heights.take j).sum) := by
  simp only [wotsDigestDomAdrs, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, g, hg, rfl⟩; exact ⟨j, g, rfl, hj, hg⟩
  · rintro ⟨j, g, rfl, hj, hg⟩; exact ⟨j, hj, g, hg, rfl⟩

theorem mem_secDomainAdrs (p : Params) (a : Adrs) :
    a ∈ secDomainAdrs p ↔ IsSecDomain p a := by
  simp only [secDomainAdrs, List.mem_append, mem_wotsHashAdrs, mem_wotsPrfAdrs, mem_forsPrfAdrs,
    IsSecDomain, Adrs.InDomain]
  cases a <;> simp [and_assoc]

theorem mem_pubDomainAdrs (p : Params) (a : Adrs) :
    a ∈ pubDomainAdrs p ↔ IsPubDomain p a := by
  simp only [pubDomainAdrs, List.mem_cons, List.mem_append, mem_wotsPkAdrs, mem_treeDomAdrs,
    mem_forsTreeDomAdrs, mem_wotsDigestDomAdrs, IsPubDomain, Adrs.InDomain]
  cases a <;> simp [and_assoc]

theorem mem_keyDomainAdrs (p : Params) (a : Adrs) :
    a ∈ keyDomainAdrs p ↔ IsKeyDomain p a := by
  simp only [keyDomainAdrs, List.mem_append, mem_secDomainAdrs, mem_pubDomainAdrs,
    IsSecDomain, IsPubDomain, IsKeyDomain]
  cases a <;> simp

theorem secDomainAdrs_nodup (p : Params) : (secDomainAdrs p).Nodup := by
  have h1 : (wotsHashAdrs p).Nodup := by
    refine nodup_flatMap List.nodup_range (fun j _ =>
      nodup_flatMap List.nodup_range (fun g _ =>
        nodup_flatMap List.nodup_range (fun i _ =>
          nodup_map_inj List.nodup_range fun _ _ h => (Adrs.wotsHash.inj h).2.2.2)
          (by simp only [List.mem_map]; intro i1 _ i2 _ z ⟨_, _, hz1⟩ ⟨_, _, hz2⟩
              rw [← hz1] at hz2; exact (Adrs.wotsHash.inj hz2).2.2.1.symm))
        (by simp only [List.mem_flatMap, List.mem_map]
            intro g1 _ g2 _ z ⟨_, _, _, _, hz1⟩ ⟨_, _, _, _, hz2⟩
            rw [← hz1] at hz2; exact (Adrs.wotsHash.inj hz2).2.1.symm))
      (by simp only [List.mem_flatMap, List.mem_map]
          intro j1 _ j2 _ z ⟨_, _, _, _, _, _, hz1⟩ ⟨_, _, _, _, _, _, hz2⟩
          rw [← hz1] at hz2; exact (Adrs.wotsHash.inj hz2).1.symm)
  have h2 : (wotsPrfAdrs p).Nodup := by
    refine nodup_flatMap List.nodup_range (fun j _ =>
      nodup_flatMap List.nodup_range (fun g _ =>
        nodup_map_inj List.nodup_range fun _ _ h => (Adrs.wotsPrf.inj h).2.2)
        (by simp only [List.mem_map]; intro g1 _ g2 _ z ⟨_, _, hz1⟩ ⟨_, _, hz2⟩
            rw [← hz1] at hz2; exact (Adrs.wotsPrf.inj hz2).2.1.symm))
      (by simp only [List.mem_flatMap, List.mem_map]
          intro j1 _ j2 _ z ⟨_, _, _, _, hz1⟩ ⟨_, _, _, _, hz2⟩
          rw [← hz1] at hz2; exact (Adrs.wotsPrf.inj hz2).1.symm)
  have h3 : (forsPrfAdrs p).Nodup :=
    nodup_flatMap List.nodup_range (fun g _ =>
      nodup_map_inj List.nodup_range fun _ _ h => (Adrs.forsPrf.inj h).2)
      (by simp only [List.mem_map]; intro g1 _ g2 _ z ⟨_, _, hz1⟩ ⟨_, _, hz2⟩
          rw [← hz1] at hz2; exact (Adrs.forsPrf.inj hz2).1.symm)
  refine nodup_append_disj (nodup_append_disj h1 h2 ?_) h3 ?_
  · intro a ha hb
    rw [mem_wotsHashAdrs] at ha; rw [mem_wotsPrfAdrs] at hb
    obtain ⟨_, _, _, _, rfl, _⟩ := ha; obtain ⟨_, _, _, hc, _⟩ := hb; cases hc
  · intro a ha hb
    rw [List.mem_append, mem_wotsHashAdrs, mem_wotsPrfAdrs] at ha
    rw [mem_forsPrfAdrs] at hb
    obtain ⟨_, _, rfl, _⟩ := hb
    rcases ha with ⟨_, _, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ <;> cases hc

/-! ## Random address tables (`sampleMap`) -/

/-- Fixed 32-byte zero vector used as default outside the sampled support. -/
def defaultVec32 : Vector UInt8 32 := beVec32 0

/-- Sample an independent uniform 32-byte digest for each address in `xs`. -/
def sampleMap : List Adrs → Dist (Adrs → Vector UInt8 32)
  | [] => .pure (fun _ => defaultVec32)
  | a :: xs =>
    .bind unifDigestVec fun v =>
    .bind (sampleMap xs) fun f =>
    .pure (fun b => if b = a then v else f b)

/-- For any address `a` in a duplicate-free list `xs`, `(f a).toList.take 16` matches any fixed
target `t` with probability at most `2^(−128)`. -/
theorem sampleMap_eval_take16_le :
    ∀ {xs : List Adrs}, xs.Nodup → ∀ {a : Adrs}, a ∈ xs → ∀ (t : Bytes),
      prob (sampleMap xs) (fun f => (f a).toList.take 16 = t) ≤
        ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)
  | [], _, _, hmem, _ => by simp at hmem
  | b :: xs, hnd, a, hmem, t => by
    simp only [List.nodup_cons] at hnd
    simp only [sampleMap, prob_bind, prob_pure]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · have hinner : ∀ v : Vector UInt8 32,
          expect (sampleMap xs) (fun f =>
            @ite NNQ (((if a = a then v else f a).toList.take 16) = t)
              (Classical.propDecidable _) 1 0) =
          @ite NNQ (v.toList.take 16 = t) (Classical.propDecidable _) 1 0 := fun v => by
        have hcongr : (fun f : Adrs → Vector UInt8 32 =>
            @ite NNQ (((if a = a then v else f a).toList.take 16) = t)
              (Classical.propDecidable _) 1 0) =
            fun _ => @ite NNQ (v.toList.take 16 = t) (Classical.propDecidable _) 1 0 :=
          funext fun f => by simp
        rw [hcongr, expect_const]
      have hrew : expect unifDigestVec (fun v =>
            expect (sampleMap xs) fun f =>
              @ite NNQ (((if a = a then v else f a).toList.take 16) = t)
                (Classical.propDecidable _) 1 0) =
          prob unifDigestVec (fun v => v.toList.take 16 = t) :=
        expect_congr unifDigestVec hinner
      rw [hrew]
      exact prob_unifDigestVec_trunc_le t
    · have hne : a ≠ b := fun heq => hnd.1 (heq ▸ hrest)
      have hinner : ∀ v : Vector UInt8 32,
          expect (sampleMap xs) (fun f =>
            @ite NNQ (((if a = b then v else f a).toList.take 16) = t)
              (Classical.propDecidable _) 1 0) =
          prob (sampleMap xs) (fun f => (f a).toList.take 16 = t) := fun v => by
        unfold prob
        refine expect_congr (sampleMap xs) fun f => ?_
        simp [hne]
      rw [expect_congr unifDigestVec hinner, expect_const]
      exact sampleMap_eval_take16_le hnd.2 hrest t

/-- Splitting `sampleMap xs` along any boolean partition `P : Adrs → Bool` preserves all expectations
(independent exposed/hidden table factorization via Fubini). -/
theorem sampleMap_split (P : Adrs → Bool) :
    ∀ (xs : List Adrs) (g : (Adrs → Vector UInt8 32) → NNQ),
      expect (sampleMap xs) g =
        expect (sampleMap (xs.filter P)) fun f1 =>
        expect (sampleMap (xs.filter fun a => !P a)) fun f2 =>
          g (fun a => if P a then f1 a else f2 a)
  | [], g => by
    simp only [List.filter_nil, sampleMap, expect_pure]
    have hfun : (fun _ : Adrs => defaultVec32) =
        fun a => if P a then defaultVec32 else defaultVec32 := funext fun a => by
      cases P a <;> rfl
    rw [← hfun]
  | a :: xs, g => by
    simp only [sampleMap, expect_bind, expect_pure, List.filter_cons]
    cases hPa : P a
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, sampleMap, expect_bind, expect_pure]
      have h1 : expect unifDigestVec (fun v => expect (sampleMap xs) fun f =>
            g (fun b => if b = a then v else f b)) =
          expect unifDigestVec (fun v =>
            expect (sampleMap (xs.filter P)) fun f1 =>
            expect (sampleMap (xs.filter fun x => !P x)) fun f2 =>
              g (fun b => if b = a then v else if P b then f1 b else f2 b)) :=
        expect_congr unifDigestVec fun v => sampleMap_split P xs _
      rw [h1, expect_swap]
      refine expect_congr _ fun f1 => expect_congr unifDigestVec fun v => expect_congr _ fun f2 => ?_
      exact congrArg g (funext fun b => by
        by_cases hba : b = a
        · subst hba; simp [hPa]
        · simp [hba])
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, sampleMap, expect_bind, expect_pure]
      refine expect_congr unifDigestVec fun v => ?_
      rw [sampleMap_split P xs (fun f => g (fun b => if b = a then v else f b))]
      refine expect_congr _ fun f1 => expect_congr _ fun f2 => ?_
      exact congrArg g (funext fun b => by
        by_cases hba : b = a
        · subst hba; simp [hPa]
        · simp [hba])

/-! ## Uniform valid signing digests (`unifValidDigest`, `unifValidDigests`) -/

/-- Pack `k` `a`-bit FORS indices into a single `(k·a)`-bit big-endian integer. -/
def packFors (a : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, xs => packFors a k xs * 2 ^ a + xs k

private theorem packFors_lt (a : Nat) :
    ∀ (k : Nat) (xs : Nat → Nat), (∀ i < k, xs i < 2 ^ a) → packFors a k xs < 2 ^ (k * a)
  | 0, _, _ => by simp [packFors]
  | k + 1, xs, hxs => by
    have ih := packFors_lt a k xs (fun i hi => hxs i (Nat.lt_succ_of_lt hi))
    have hk := hxs k (Nat.lt_succ_self k)
    simp only [packFors, Nat.add_mul, Nat.one_mul, Nat.pow_add]
    have hmul : (packFors a k xs + 1) * 2 ^ a ≤ 2 ^ (k * a) * 2 ^ a :=
      Nat.mul_le_mul_right _ ih
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

private theorem packFors_extract (a : Nat) :
    ∀ (k : Nat) (xs : Nat → Nat), (∀ i < k, xs i < 2 ^ a) →
      ∀ i < k, packFors a k xs / 2 ^ ((k - 1 - i) * a) % 2 ^ a = xs i
  | 0, _, _, _, hi => absurd hi (by omega)
  | k + 1, xs, hxs, i, hi => by
    by_cases hik : i = k
    · subst hik
      simp only [packFors, Nat.add_sub_cancel, Nat.sub_self, Nat.zero_mul, Nat.pow_zero, Nat.div_one]
      rw [Nat.mul_add_mod_of_lt (hxs i (Nat.lt_succ_self i))]
    · have hi' : i < k := by omega
      have hsub : (k + 1 - 1 - i) * a = (k - 1 - i) * a + a := by
        have : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      rw [hsub, Nat.pow_add, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      simp only [packFors]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos a),
        Nat.div_eq_of_lt (hxs k (Nat.lt_succ_self k)), Nat.zero_add]
      exact packFors_extract a k xs (fun j hj => hxs j (Nat.lt_succ_of_lt hj)) i hi'

/-- Pack FORS indices `xs`, hypertree leaf `idx`, `z` zero bits, and `256 − (k·a + h + z)` tail bits
into a 256-bit integer `N < 2^256`. -/
def packDigestNat (p : Params) (idx : Nat) (xs : Nat → Nat) (tail : Nat) : Nat :=
  ((packFors p.a p.k xs * 2 ^ p.h + idx) * 2 ^ p.z) *
    2 ^ (256 - (p.k * p.a + p.h + p.z)) + tail

private theorem packDigestNat_lt {p : Params} (hv : p.Valid) {idx tail : Nat} {xs : Nat → Nat}
    (hidx : idx < 2 ^ p.h) (hxs : ∀ i < p.k, xs i < 2 ^ p.a)
    (htail : tail < 2 ^ (256 - (p.k * p.a + p.h + p.z))) :
    packDigestNat p idx xs tail < 2 ^ 256 := by
  have hbits := hv.bits_le
  have h1 : packFors p.a p.k xs * 2 ^ p.h + idx < 2 ^ (p.k * p.a + p.h) := by
    have hp := packFors_lt p.a p.k xs hxs
    rw [Nat.pow_add]
    have hmul : (packFors p.a p.k xs + 1) * 2 ^ p.h ≤ 2 ^ (p.k * p.a) * 2 ^ p.h :=
      Nat.mul_le_mul_right _ hp
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have h2 : (packFors p.a p.k xs * 2 ^ p.h + idx) * 2 ^ p.z < 2 ^ (p.k * p.a + p.h + p.z) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos p.z)
  unfold packDigestNat
  have hsplit : 2 ^ 256 = 2 ^ (p.k * p.a + p.h + p.z) * 2 ^ (256 - (p.k * p.a + p.h + p.z)) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hbits]
  rw [hsplit]
  have hmul : ((packFors p.a p.k xs * 2 ^ p.h + idx) * 2 ^ p.z + 1) *
      2 ^ (256 - (p.k * p.a + p.h + p.z)) ≤
      2 ^ (p.k * p.a + p.h + p.z) * 2 ^ (256 - (p.k * p.a + p.h + p.z)) :=
    Nat.mul_le_mul_right _ h2
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

private theorem pow256_32' : (256 : Nat) ^ 32 = 2 ^ 256 := by
  rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]

private theorem packDigest_fields {p : Params} (hv : p.Valid) {idx tail : Nat} {xs : Nat → Nat}
    (hidx : idx < 2 ^ p.h) (hxs : ∀ i < p.k, xs i < 2 ^ p.a)
    (htail : tail < 2 ^ (256 - (p.k * p.a + p.h + p.z))) :
    let d := (beVec32 (packDigestNat p idx xs tail)).toList
    zeroOK p d = true ∧
    leafIndex p d = idx ∧
    ∀ i < p.k, forsIndex p d i = xs i := by
  have hbits := hv.bits_le
  have hlt := packDigestNat_lt hv hidx hxs htail
  have htoN : toNat (be (packDigestNat p idx xs tail) 32) = packDigestNat p idx xs tail := by
    rw [toNat_be, pow256_32', Nat.mod_eq_of_lt hlt]
  have hlen : (be (packDigestNat p idx xs tail) 32).length = 32 := be_length _ 32
  let rem := 256 - (p.k * p.a + p.h + p.z)
  refine ⟨?_, ?_, ?_⟩
  · simp only [beVec32_toList, zeroOK, bitsAt, hlen, htoN, beq_iff_eq]
    have hshift : 8 * 32 - (p.k * p.a + p.h) - p.z = rem := by omega
    rw [hshift]
    unfold packDigestNat
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos rem),
      Nat.div_eq_of_lt htail, Nat.zero_add, Nat.mul_mod_left]
  · simp only [beVec32_toList, leafIndex, bitsAt, hlen, htoN]
    have hshift : 8 * 32 - p.k * p.a - p.h = rem + p.z := by omega
    rw [hshift, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    unfold packDigestNat
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos rem),
      Nat.div_eq_of_lt htail, Nat.zero_add,
      Nat.mul_div_cancel _ (Nat.two_pow_pos p.z),
      Nat.mul_add_mod_of_lt hidx]
  · intro i hi
    simp only [beVec32_toList, forsIndex, bitsAt, hlen, htoN]
    have hka : (p.k - 1 - i) * p.a + i * p.a + p.a = p.k * p.a := by
      have h1 : (p.k - 1 - i) + i + 1 = p.k := by omega
      calc (p.k - 1 - i) * p.a + i * p.a + p.a
          = ((p.k - 1 - i) + i + 1) * p.a := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        _ = p.k * p.a := by rw [h1]
    have hshift : 8 * 32 - i * p.a - p.a = rem + p.z + p.h + (p.k - 1 - i) * p.a := by omega
    rw [hshift, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      Nat.pow_add, ← Nat.div_div_eq_div_mul]
    unfold packDigestNat
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos rem),
      Nat.div_eq_of_lt htail, Nat.zero_add,
      Nat.mul_div_cancel _ (Nat.two_pow_pos p.z),
      Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos p.h),
      Nat.div_eq_of_lt hidx, Nat.zero_add]
    exact packFors_extract p.a p.k xs hxs i hi

/-- Uniform distribution over all `2^(256 − z)` 32-byte digests satisfying `zeroOK p dg = true`. -/
def unifValidDigest (p : Params) : Dist (Vector UInt8 32) :=
  .bind (.unif (2 ^ p.h) (Nat.two_pow_pos p.h)) fun idx =>
  .bind (unifTuple (2 ^ p.a) (Nat.two_pow_pos p.a) p.k) fun xs =>
  .bind (.unif (2 ^ (256 - (p.k * p.a + p.h + p.z))) (Nat.two_pow_pos _)) fun tail =>
  .pure (beVec32 (packDigestNat p idx.val xs tail.val))

/-- Uniform distribution over `q` independent valid signing digests (`zeroOK = true`). -/
def unifValidDigests (p : Params) : Nat → Dist (List (Vector UInt8 32))
  | 0 => .pure []
  | q + 1 =>
    .bind (unifValidDigest p) fun d =>
    .bind (unifValidDigests p q) fun ds =>
    .pure (d :: ds)

/-- Extract the `(leafIndex, forsIndex)` transcript pair from a 32-byte digest. -/
def digestToPair (p : Params) (d : Vector UInt8 32) : Nat × (Nat → Nat) :=
  (leafIndex p d.toList, forsIndex p d.toList)

private theorem unifTuple_support (T : Nat) (hT : 0 < T) :
    ∀ (k : Nat) (f g : (Nat → Nat) → NNQ),
      (∀ xs, (∀ i < k, xs i < T) → f xs = g xs) →
      expect (unifTuple T hT k) f = expect (unifTuple T hT k) g
  | 0, f, g, h => h _ (fun _ hi => absurd hi (by omega))
  | k + 1, f, g, h => by
    simp only [unifTuple, expect_bind, expect_pure]
    refine unifTuple_support T hT k _ _ fun xs hxs => ?_
    refine expect_congr _ fun x => ?_
    refine h _ fun i hi => ?_
    by_cases hik : i = k
    · subst hik; simp [x.isLt]
    · simp only [ite_eq_right hik]; exact hxs i (by omega)

/-- Any expectation over `unifValidDigests p q` that depends only on `(leafIndex, forsIndex)`
equals the corresponding expectation over `unifTranscript (2^p.h) (2^p.a) p.k q`, and every
digest in the support of `unifValidDigests p q` satisfies `zeroOK p d.toList = true` and
`ds.length = q`. -/
theorem expect_unifValidDigests_eq_transcript {p : Params} (hv : p.Valid) :
    ∀ (q : Nat) (f : List (Nat × (Nat → Nat)) → NNQ),
      (∀ tr1 tr2 : List (Nat × (Nat → Nat)),
        tr1.length = tr2.length →
        (∀ (s : Nat) (a b : Nat × (Nat → Nat)), tr1[s]? = some a → tr2[s]? = some b →
          a.1 = b.1 ∧ ∀ i < p.k, a.2 i = b.2 i) →
        f tr1 = f tr2) →
      expect (unifValidDigests p q) (fun ds => f (ds.map (digestToPair p))) =
        expect (unifTranscript (2 ^ p.h) (2 ^ p.a) (Nat.two_pow_pos p.h) (Nat.two_pow_pos p.a) p.k q) f
  | 0, f, _ => rfl
  | q + 1, f, hcongr => by
    simp only [unifValidDigests, unifValidDigest, unifTranscript, expect_bind, expect_pure, List.map_cons]
    refine expect_congr _ fun idx => ?_
    refine unifTuple_support (2 ^ p.a) (Nat.two_pow_pos p.a) p.k _ _ fun xs hxs => ?_
    have htail_indep : ∀ tail : Fin (2 ^ (256 - (p.k * p.a + p.h + p.z))),
        expect (unifValidDigests p q) (fun ds =>
          f (digestToPair p (beVec32 (packDigestNat p idx.val xs tail.val)) :: ds.map (digestToPair p))) =
        expect (unifTranscript (2 ^ p.h) (2 ^ p.a) (Nat.two_pow_pos p.h) (Nat.two_pow_pos p.a) p.k q)
          (fun tr => f ((idx.val, xs) :: tr)) := fun tail => by
      have hf := packDigest_fields hv idx.isLt hxs tail.isLt
      have hsub : ∀ tr1 tr2 : List (Nat × (Nat → Nat)),
          tr1.length = tr2.length →
          (∀ (s : Nat) (a b : Nat × (Nat → Nat)),
            tr1[s]? = some a → tr2[s]? = some b → a.1 = b.1 ∧ ∀ i < p.k, a.2 i = b.2 i) →
          f (digestToPair p (beVec32 (packDigestNat p idx.val xs tail.val)) :: tr1) =
            f ((idx.val, xs) :: tr2) := fun tr1 tr2 hlen hpt => by
        refine hcongr _ _ (by simp [hlen]) fun s a b ha hb => ?_
        cases s with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
          subst ha hb
          exact ⟨hf.2.1, hf.2.2⟩
        | succ s =>
          exact hpt s a b ha hb
      have h1 : expect (unifValidDigests p q) (fun ds =>
            f (digestToPair p (beVec32 (packDigestNat p idx.val xs tail.val)) :: ds.map (digestToPair p))) =
          expect (unifValidDigests p q) (fun ds => f ((idx.val, xs) :: ds.map (digestToPair p))) :=
        expect_congr _ fun ds => hsub _ _ rfl (fun _ _ _ h1 h2 => by
          rw [h1, Option.some.injEq] at h2; subst h2; exact ⟨rfl, fun _ _ => rfl⟩)
      rw [h1]
      exact expect_unifValidDigests_eq_transcript hv q (fun tr => f ((idx.val, xs) :: tr))
        (fun tr1 tr2 hlen hpt => hcongr _ _ (by simp [hlen]) fun s a b ha hb => by
          cases s with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
            subst ha hb; exact ⟨rfl, fun _ _ => rfl⟩
          | succ s => exact hpt s a b ha hb)
    rw [expect_congr _ htail_indep, expect_const]

/-- Support invariant of `unifValidDigests p q`: every drawn list has length `q` and every digest
in it satisfies `zeroOK p d.toList = true`. -/
theorem expect_unifValidDigests_support {p : Params} (hv : p.Valid) :
    ∀ (q : Nat) (f g : List (Vector UInt8 32) → NNQ),
      (∀ ds, ds.length = q → (∀ d ∈ ds, zeroOK p d.toList = true) → f ds = g ds) →
      expect (unifValidDigests p q) f = expect (unifValidDigests p q) g
  | 0, f, g, h => h [] rfl (by simp)
  | q + 1, f, g, h => by
    simp only [unifValidDigests, unifValidDigest, expect_bind, expect_pure]
    refine expect_congr _ fun idx => ?_
    refine unifTuple_support (2 ^ p.a) (Nat.two_pow_pos p.a) p.k _ _ fun xs hxs => ?_
    refine expect_congr _ fun tail => ?_
    have hz := (packDigest_fields hv idx.isLt hxs tail.isLt).1
    refine expect_unifValidDigests_support hv q _ _ fun ds hlen hds => ?_
    refine h _ (by simp [hlen]) fun d hd => ?_
    rcases List.mem_cons.mp hd with rfl | hmem
    · exact hz
    · exact hds d hmem

/-- **Expected fixed-transcript FORS+C probability over `q` valid signing digests** equals
`epsBin q p.h p.a p.k p.z`. -/
theorem expect_unifValidDigests_fixedProb {p : Params} (hv : p.Valid) (q : Nat) :
    expect (unifValidDigests p q) (fun ds => fixedTranscriptProb p (trOpened (ds.map (digestToPair p)))) =
      epsBin q p.h p.a p.k p.z := by
  rw [expect_unifValidDigests_eq_transcript hv q (fun tr => fixedTranscriptProb p (trOpened tr))]
  · exact expect_unifTranscript_fixedProb p q
  · intro tr1 tr2 hlen hpt
    have heq : ∀ ℓ i x, i < p.k → trOpened tr1 ℓ i x = trOpened tr2 ℓ i x := by
      intro ℓ i x hi
      unfold trOpened
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨a, ha, h1, h2⟩
        obtain ⟨s, hs, hget⟩ := List.getElem_of_mem ha
        have hget1 : tr1[s]? = some a := by rw [List.getElem?_eq_getElem hs, hget]
        have hs2 : s < tr2.length := hlen ▸ hs
        have hget2 : tr2[s]? = some tr2[s] := List.getElem?_eq_getElem hs2
        have hpair := hpt s a tr2[s] hget1 hget2
        exact ⟨tr2[s], List.getElem_mem hs2, hpair.1.symm.trans h1, (hpair.2 i hi).symm.trans h2⟩
      · rintro ⟨b, hb, h1, h2⟩
        obtain ⟨s, hs, hget⟩ := List.getElem_of_mem hb
        have hget2 : tr2[s]? = some b := by rw [List.getElem?_eq_getElem hs, hget]
        have hs1 : s < tr1.length := hlen.symm ▸ hs
        have hget1 : tr1[s]? = some tr1[s] := List.getElem?_eq_getElem hs1
        have hpair := hpt s tr1[s] b hget1 hget2
        exact ⟨tr1[s], List.getElem_mem hs1, hpair.1.trans h1, (hpair.2 i hi).trans h2⟩
    unfold fixedTranscriptProb
    refine sumFin_congr fun ℓ _ => ?_
    refine congrArg (fun x => (ofFrac 1 (2 ^ p.h) (Nat.two_pow_pos p.h) * x) *
        ofFrac 1 (2 ^ p.z) (Nat.two_pow_pos p.z)) ?_
    refine prodFin_congr fun i hi => ?_
    refine congrArg (fun n => ofFrac n (2 ^ p.a) (Nat.two_pow_pos p.a)) ?_
    unfold openedCard
    refine natSum_congr fun x _ => ?_
    rw [heq ℓ i x hi]

end Security
end BSlhDsa128
