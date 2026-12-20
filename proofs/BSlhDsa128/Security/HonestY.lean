import BSlhDsa128.Security.Domain

/-! # Non-circular `Y`-table representation and secret/public decoupling

Defines the honest key, tree, payload, and signature values directly from a public output table
`Y_pub : Adrs → Vector UInt8 32` and a secret output table `Y_sec : Adrs → Vector UInt8 32`
without circularity, builds the corresponding total `BSlhDsa128.HashModel` (`mkHashModel`), proves exact
agreement with `BSlhDsa128.pkRoot`, `BSlhDsa128.sign`, and `BSlhDsa128.Security.honestPayload`, and proves the static
exposed/hidden decoupling (`isExposedSec`, `isExposedAdrs`):

- `signY` and every exposed `honestInputY` depend only on `(Y_pub, Y_exp)` (independent of
  `(skSeed, Y_hid)`);
- for any fixed query `u : Bytes`, the probability over `(skSeed, Y_hid)` that `u` equals any
  unexposed `honestInputY` is at most `2^(−128)` (`prob_hidden_hit_le`);
- both `WotsPreimage` and `ForsPreimage` against a transcript with digests `Ds` imply an unexposed
  `honestInputY` hit in `log`. -/

namespace BSlhDsa128
namespace Security

open NNQ Dist

/-! ## Combining `Y_pub` and `Y_sec` and direct `Y`-table formulas -/

/-- Whether an address belongs to the secret-output roles (`wotsHash`, `wotsPrf`, `forsPrf`). -/
def isSecAdrs : Adrs → Bool
  | .wotsHash _ _ _ _ | .wotsPrf _ _ _ | .forsPrf _ _ => true
  | _ => false

/-- Combine public-output and secret-output address tables. -/
def combineY (Y_pub Y_sec : Adrs → Vector UInt8 32) (a : Adrs) : Vector UInt8 32 :=
  if isSecAdrs a then Y_sec a else Y_pub a

/-- First 16 bytes (`Trunc16`) of a table entry. -/
def truncY (Y : Adrs → Vector UInt8 32) (a : Adrs) : Bytes :=
  (Y a).toList.take 16

theorem truncY_length (Y : Adrs → Vector UInt8 32) (a : Adrs) : (truncY Y a).length = 16 := by
  simp [truncY]

/-- Derived parameter-bound seed `PK.seed′ = Trunc16(Y_pub .params)` from `Y_pub`. -/
def boundSeedY (Y_pub : Adrs → Vector UInt8 32) : Bytes :=
  truncY Y_pub .params

theorem boundSeedY_length (Y_pub : Adrs → Vector UInt8 32) : (boundSeedY Y_pub).length = 16 :=
  truncY_length Y_pub .params

/-- Direct WOTS chain value at position `pos` of chain `(j, g, i)` from `Y_sec`. -/
def chainY (Y_sec : Adrs → Vector UInt8 32) (j g i : Nat) : Nat → Bytes
  | 0 => truncY Y_sec (.wotsPrf j g i)
  | pos + 1 => truncY Y_sec (.wotsHash j g i pos)

theorem chainY_length (Y_sec : Adrs → Vector UInt8 32) (j g i pos : Nat) :
    (chainY Y_sec j g i pos).length = 16 := by
  cases pos <;> exact truncY_length ..

/-- Direct WOTS leaf value in tree `(j, tr)` of height `hj` from `Y_pub`. -/
def wotsLeafY (Y_pub : Adrs → Vector UInt8 32) (j tr hj m : Nat) : Bytes :=
  truncY Y_pub (.wotsPk j (tr * 2 ^ hj + m))

/-- Direct FORS leaf value `m` of instance `g0` from `Y_pub`. -/
def forsLeafY (Y_pub : Adrs → Vector UInt8 32) (g0 m : Nat) : Bytes :=
  truncY Y_pub (.forsTree g0 0 m)

/-- Direct tree node at height `rs.length` and index `m` from `Y_pub`. -/
def treeNodeY (Y_pub : Adrs → Vector UInt8 32) (adrs : Nat → Nat → Adrs) (leafY : Nat → Bytes) :
    List Nat → Nat → Bytes
  | [], m => leafY m
  | _ :: rs, m => truncY Y_pub (adrs (rs.length + 1) m)

theorem treeNodeY_length (Y_pub : Adrs → Vector UInt8 32) (adrs : Nat → Nat → Adrs)
    {leafY : Nat → Bytes} (hleaf : ∀ m, (leafY m).length = 16) (rs : List Nat) (m : Nat) :
    (treeNodeY Y_pub adrs leafY rs m).length = 16 := by
  cases rs with
  | nil => exact hleaf m
  | cons _ _ => exact truncY_length ..

/-- Direct sibling concatenation from `Y_pub`. -/
def siblingsY (Y_pub : Adrs → Vector UInt8 32) (adrs : Nat → Nat → Adrs) (leafY : Nat → Bytes)
    (rs : List Nat) (b q slot : Nat) : Bytes :=
  (((List.range (2 ^ b)).filter (· ≠ slot)).map fun c =>
    treeNodeY Y_pub adrs leafY rs (q * 2 ^ b + c)).flatten

/-- Direct authentication path from `Y_pub`. -/
def authPathY (Y_pub : Adrs → Vector UInt8 32) (adrs : Nat → Nat → Adrs) (leafY : Nat → Bytes) :
    List Nat → List Nat → Nat → Bytes
  | [], _, _ => []
  | b :: bs, pre, pos =>
    let q := pos / 2 ^ pre.sum
    siblingsY Y_pub adrs leafY pre.reverse b (q / 2 ^ b) (q % 2 ^ b) ++
      authPathY Y_pub adrs leafY bs (pre ++ [b]) pos

/-- Direct tree root from `Y_pub`. -/
def treeRootY (Y_pub : Adrs → Vector UInt8 32) (j tr hj qj : Nat) : Bytes :=
  treeNodeY Y_pub (treeAdrs j tr) (wotsLeafY Y_pub j tr hj) (sched hj qj).reverse 0

/-- Direct folded tree top (two children of root) from `Y_pub`. -/
def treeTopY (Y_pub : Adrs → Vector UInt8 32) (j tr hj qj : Nat) : Bytes :=
  treeNodeY Y_pub (treeAdrs j tr) (wotsLeafY Y_pub j tr hj) (sched (hj - 1) qj).reverse 0 ++
    treeNodeY Y_pub (treeAdrs j tr) (wotsLeafY Y_pub j tr hj) (sched (hj - 1) qj).reverse 1

/-- Direct `PK.root` from `Y_pub`. -/
def pkRootY (p : Params) (Y_pub : Adrs → Vector UInt8 32) : Bytes :=
  let t := p.trees.getLast?.getD (0, 0)
  treeRootY Y_pub (p.d - 1) 0 t.1 t.2

theorem pkRootY_length (p : Params) (Y_pub : Adrs → Vector UInt8 32) :
    (pkRootY p Y_pub).length = 16 :=
  treeNodeY_length Y_pub _ (fun _ => truncY_length ..) _ _

/-- Direct folded FORS tree top from `Y_pub`. -/
def forsTopY (p : Params) (Y_pub : Adrs → Vector UInt8 32) (g0 i : Nat) : Bytes :=
  treeNodeY Y_pub (forsAdrs g0) (forsLeafY Y_pub g0) (sched (p.a - 1) p.fq).reverse (2 * i) ++
    treeNodeY Y_pub (forsAdrs g0) (forsLeafY Y_pub g0) (sched (p.a - 1) p.fq).reverse (2 * i + 1)

/-- Direct `P_0 = forsMsg` from `Y_pub`. -/
def forsMsgY (p : Params) (Y_pub : Adrs → Vector UInt8 32) (g0 : Nat) : Bytes :=
  ((List.range p.k).map (forsTopY p Y_pub g0)).flatten

/-- Direct signed value `P_j` of WOTS key `(j, g)` from `Y_pub`. -/
def honestPY (p : Params) (Y_pub : Adrs → Vector UInt8 32) : Nat → Nat → Bytes
  | 0, g => forsMsgY p Y_pub g
  | j + 1, g => treeTopY Y_pub j g (p.heights.getD j 0) (p.quats.getD j 0)

/-- Direct children concatenation at node `m` of level `k + 1` from `Y_pub`. -/
def honestChildrenY (Y_pub : Adrs → Vector UInt8 32) (adrs : Nat → Nat → Adrs)
    (leafY : Nat → Bytes) (bs : List Nat) (k m : Nat) : Bytes :=
  let b := bs.getD k 1
  ((List.range (2 ^ b)).map fun c =>
    treeNodeY Y_pub adrs leafY (bs.take k).reverse (m * 2 ^ b + c)).flatten

/-- Direct honest payload at address `a` from `(skSeed, Y_pub, Y_sec, wctr)`. -/
def honestPayloadY (p : Params) (skSeed : Bytes) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) : Adrs → Bytes
  | .wotsHash j g i pos => chainY Y_sec j g i pos
  | .wotsPk j g => ((List.range p.l).map fun i => chainY Y_sec j g i (p.w - 1)).flatten
  | .tree j tr lv m =>
    let hj := p.heights.getD j 0
    let qj := p.quats.getD j 0
    honestChildrenY Y_pub (treeAdrs j tr) (wotsLeafY Y_pub j tr hj) (sched hj qj) (lv - 1) m
  | .forsTree g lv m =>
    if lv = 0 then truncY Y_sec (.forsPrf g m)
    else honestChildrenY Y_pub (forsAdrs g) (forsLeafY Y_pub g) (sched p.a p.fq) (lv - 1) m
  | .wotsDigest j g =>
    let P := honestPY p Y_pub j g
    P ++ wctr j g P
  | .msgDigest => []
  | .wotsPrf _ _ _ => skSeed
  | .forsPrf _ _ => skSeed
  | .params => p.enc

/-- Direct honest hash input at address `a`: type 9 (`params`) uses the raw `PK.seed` and `p.enc`,
while every other address uses the derived seed `PK.seed′ = boundSeedY Y_pub`. -/
def honestInputY (p : Params) (seed skSeed : Bytes) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) : Adrs → Bytes
  | .params => bindInput p seed
  | a => tweakInput (boundSeedY Y_pub) a (honestPayloadY p skSeed Y_pub Y_sec wctr a)

theorem honestInputY_of_ne_params {p : Params} {seed skSeed : Bytes}
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    {a : Adrs} (hne : a ≠ .params) :
    honestInputY p seed skSeed Y_pub Y_sec wctr a =
      tweakInput (boundSeedY Y_pub) a (honestPayloadY p skSeed Y_pub Y_sec wctr a) := by
  cases a with
  | params => exact absurd rfl hne
  | _ => rfl

theorem honestInputY_inj {p : Params} (hv : p.Valid) {seed skSeed : Bytes} (hseed : seed.length = 16)
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    {a1 a2 : Adrs} (h1 : a1.InDomain p) (h2 : a2.InDomain p)
    (heq : honestInputY p seed skSeed Y_pub Y_sec wctr a1 =
      honestInputY p seed skSeed Y_pub Y_sec wctr a2) :
    a1 = a2 := by
  have hlen : (boundSeedY Y_pub).length = seed.length := (boundSeedY_length Y_pub).trans hseed.symm
  cases a1 with
  | params =>
    cases a2 with
    | params => rfl
    | wotsHash _ _ _ _ | wotsPk _ _ | tree _ _ _ _ | forsTree _ _ _ | wotsDigest _ _
    | msgDigest | wotsPrf _ _ _ | forsPrf _ _ =>
      exact absurd heq.symm (tweakInput_ne_bindInput hlen (fun h => by cases h))
  | wotsHash _ _ _ _ | wotsPk _ _ | tree _ _ _ _ | forsTree _ _ _ | wotsDigest _ _
  | msgDigest | wotsPrf _ _ _ | forsPrf _ _ =>
    cases a2 with
    | params =>
      exact absurd heq (tweakInput_ne_bindInput hlen (fun h => by cases h))
    | wotsHash _ _ _ _ | wotsPk _ _ | tree _ _ _ _ | forsTree _ _ _ | wotsDigest _ _
    | msgDigest | wotsPrf _ _ _ | forsPrf _ _ =>
      exact (tweakInput_inDomain_inj hv h1 h2 heq).1

/-- WOTS+C digits determined by `Y_pub (.wotsDigest j g)`. -/
def wotsDigitsY (p : Params) (Y_pub : Adrs → Vector UInt8 32) (j g : Nat) : List Nat :=
  (digits p (Y_pub (.wotsDigest j g)).toList).getD []

/-- Direct WOTS signature chain values from `Y_sec`. -/
def wotsSigValuesY (Y_sec : Adrs → Vector UInt8 32) (j g : Nat) : List Nat → Nat → Bytes
  | [], _ => []
  | c :: cs, i => chainY Y_sec j g i c ++ wotsSigValuesY Y_sec j g cs (i + 1)

/-- Direct FORS signature parts from `(Y_pub, Y_sec)`. -/
def signForsY (p : Params) (Y_pub Y_sec : Adrs → Vector UInt8 32) (g0 : Nat) (dg : Bytes) :
    Nat → Nat → List ForsPart
  | _, 0 => []
  | i, n + 1 =>
    let m := i * 2 ^ p.a + forsIndex p dg i
    ⟨truncY Y_sec (.forsPrf g0 m),
      authPathY Y_pub (forsAdrs g0) (forsLeafY Y_pub g0) (sched p.a p.fq) [] m⟩ ::
      signForsY p Y_pub Y_sec g0 dg (i + 1) n

/-- Direct hypertree signature layers from `(Y_pub, Y_sec, wctr)`. -/
def signLayersY (p : Params) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (idx : Nat) :
    Nat → Nat → List (Nat × Nat) → Bytes → List LayerPart
  | _, _, [], _ => []
  | j, s, (hj, qj) :: ts, P =>
    let g := idx / 2 ^ s
    let tr := g / 2 ^ hj
    let c := wctr j g P
    let cs := wotsDigitsY p Y_pub j g
    ⟨c, wotsSigValuesY Y_sec j g cs 0,
      authPathY Y_pub (treeAdrs j tr) (wotsLeafY Y_pub j tr hj) (sched hj qj) [] (g % 2 ^ hj)⟩ ::
      signLayersY p Y_pub Y_sec wctr idx (j + 1) (s + hj) ts (treeTopY Y_pub j tr hj qj)

/-- Direct signature computed from `(Y_pub, Y_sec, wctr)` and a message digest `dg`. -/
def signY (p : Params) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (r ctr : Bytes) (dg : Bytes) : SigParts :=
  let idx := leafIndex p dg
  { r := r
    ctr := ctr
    fors := signForsY p Y_pub Y_sec idx dg 0 p.k
    layers := signLayersY p Y_pub Y_sec wctr idx 0 0 p.trees (forsMsgY p Y_pub idx) }

/-- Validity of `wctr` on the public output table `Y_pub`: every in-domain WOTS key has a 4-byte
counter and an accepted WOTS+C digest `Y_pub (.wotsDigest j g)`. -/
def ValidPubTable (p : Params) (Y_pub : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) : Prop :=
  ∀ j < p.d, ∀ g < 2 ^ (p.h - (p.heights.take j).sum),
    let P := honestPY p Y_pub j g
    (wctr j g P).length = 4 ∧ (digits p (Y_pub (.wotsDigest j g)).toList).isSome

/-! ## Total `HashModel` built from `(Y_pub, Y_sec, signed, tbl)` -/

/-- Association-list lookup returning the first matching entry. -/
def lookupAssoc (xs : List (Bytes × Vector UInt8 32)) (u : Bytes) : Option (Vector UInt8 32) :=
  match xs.find? (fun kv => kv.1 == u) with
  | some (_, v) => some v
  | none => none

/-- Lookup `u` among all honest key-determined inputs `honestInputY ... a` (`a ∈ keyDomainAdrs p`). -/
def lookupHonest (p : Params) (seed skSeed : Bytes) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (u : Bytes) : Option (Vector UInt8 32) :=
  match (keyDomainAdrs p).find? (fun a => decide (u = honestInputY p seed skSeed Y_pub Y_sec wctr a)) with
  | some a => some (combineY Y_pub Y_sec a)
  | none => none

/-- Hash function underlying `mkHashModel`. -/
def mkHashModelFn (p : Params) (seed skSeed : Bytes) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes)
    (signed tbl : List (Bytes × Vector UInt8 32)) (u : Bytes) : Vector UInt8 32 :=
  match lookupHonest p seed skSeed Y_pub Y_sec wctr u with
  | some v => v
  | none =>
    match lookupAssoc signed u with
    | some v => v
    | none =>
      match lookupAssoc tbl u with
      | some v => v
      | none => defaultVec32

/-- Total `BSlhDsa128.HashModel` consistent with `Y_pub`, `Y_sec` on all honest key-determined inputs,
`signed` on signed message-digest inputs, and `tbl` on all other lazily sampled inputs. -/
abbrev mkHashModel (p : Params) (seed skSeed : Bytes) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes)
    (signed tbl : List (Bytes × Vector UInt8 32)) : HashModel :=
  ⟨mkHashModelFn p seed skSeed Y_pub Y_sec wctr signed tbl⟩

theorem lookupHonest_eq_some_iff {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16)
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes} {u : Bytes}
    {v : Vector UInt8 32} :
    lookupHonest p seed skSeed Y_pub Y_sec wctr u = some v ↔
      ∃ a, IsKeyDomain p a ∧ u = honestInputY p seed skSeed Y_pub Y_sec wctr a ∧
        v = combineY Y_pub Y_sec a := by
  unfold lookupHonest
  cases hfind : (keyDomainAdrs p).find? (fun a => decide (u = honestInputY p seed skSeed Y_pub Y_sec wctr a)) with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨a, hdom, hu, -⟩
      have hmem : a ∈ keyDomainAdrs p := (mem_keyDomainAdrs p a).mpr hdom
      have hdec := List.find?_eq_none.mp hfind a hmem
      simp [hu] at hdec
  | some a0 =>
    have hmem0 := List.mem_of_find?_eq_some hfind
    have hpred0 := List.find?_some hfind
    simp only [decide_eq_true_eq] at hpred0
    have hdom0 : IsKeyDomain p a0 := (mem_keyDomainAdrs p a0).mp hmem0
    simp only [Option.some.injEq]
    constructor
    · intro hv0
      exact ⟨a0, hdom0, hpred0, hv0.symm⟩
    · rintro ⟨a, hdom, hu, rfl⟩
      have heq : honestInputY p seed skSeed Y_pub Y_sec wctr a0 =
          honestInputY p seed skSeed Y_pub Y_sec wctr a := hpred0.symm.trans hu
      have ha := honestInputY_inj hv hseed hdom0.1 hdom.1 heq
      subst ha
      rfl

theorem lookupHonest_honestInputY {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16)
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    {a : Adrs} (ha : IsKeyDomain p a) :
    lookupHonest p seed skSeed Y_pub Y_sec wctr (honestInputY p seed skSeed Y_pub Y_sec wctr a) =
      some (combineY Y_pub Y_sec a) :=
  (lookupHonest_eq_some_iff hv hseed).mpr ⟨a, ha, rfl, rfl⟩

theorem lookupHonest_eq_none_iff {p : Params} {seed skSeed : Bytes}
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes} {u : Bytes} :
    lookupHonest p seed skSeed Y_pub Y_sec wctr u = none ↔
      ∀ a, IsKeyDomain p a → u ≠ honestInputY p seed skSeed Y_pub Y_sec wctr a := by
  unfold lookupHonest
  cases hfind : (keyDomainAdrs p).find? (fun a => decide (u = honestInputY p seed skSeed Y_pub Y_sec wctr a)) with
  | none =>
    simp only [true_iff]
    intro a hdom hu
    have hmem := (mem_keyDomainAdrs p a).mpr hdom
    have hdec := List.find?_eq_none.mp hfind a hmem
    simp [hu] at hdec
  | some a0 =>
    simp only [Option.some_ne_none, false_iff]
    intro hall
    have hmem0 := List.mem_of_find?_eq_some hfind
    have hpred0 := List.find?_some hfind
    simp only [decide_eq_true_eq] at hpred0
    exact hall a0 ((mem_keyDomainAdrs p a0).mp hmem0) hpred0

theorem mkHashModel_honestInputY {p : Params} (hv : p.Valid) {seed : Bytes} (hseed : seed.length = 16)
    (skSeed : Bytes) (Y_pub Y_sec : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (signed tbl : List (Bytes × Vector UInt8 32))
    {a : Adrs} (ha : IsKeyDomain p a) :
    (mkHashModel p seed skSeed Y_pub Y_sec wctr signed tbl).sha256
        (honestInputY p seed skSeed Y_pub Y_sec wctr a) =
      combineY Y_pub Y_sec a := by
  unfold mkHashModel mkHashModelFn
  dsimp only
  rw [lookupHonest_honestInputY hv hseed ha]

theorem mkHashModel_of_not_honest {p : Params} {seed skSeed : Bytes}
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    {signed tbl : List (Bytes × Vector UInt8 32)} {u : Bytes}
    (hnot : ∀ a, IsKeyDomain p a → u ≠ honestInputY p seed skSeed Y_pub Y_sec wctr a) :
    (mkHashModel p seed skSeed Y_pub Y_sec wctr signed tbl).sha256 u =
      match lookupAssoc signed u with
      | some v => v
      | none =>
        match lookupAssoc tbl u with
        | some v => v
        | none => defaultVec32 := by
  unfold mkHashModel mkHashModelFn
  dsimp only
  rw [lookupHonest_eq_none_iff.mpr hnot]

theorem msgInput_ne_honestInputY {p : Params} {seed skSeed root r ctx msg ctr : Bytes}
    (hseed : seed.length = 16)
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    {a : Adrs} (ha : IsKeyDomain p a) :
    msgInput (boundSeedY Y_pub) root r ctx msg ctr ≠
      honestInputY p seed skSeed Y_pub Y_sec wctr a := by
  cases a with
  | msgDigest => exact absurd rfl ha.2
  | params =>
    exact tweakInput_ne_bindInput ((boundSeedY_length Y_pub).trans hseed.symm) (fun h => by cases h)
  | wotsHash _ _ _ _ | wotsPk _ _ | tree _ _ _ _ | forsTree _ _ _
  | wotsDigest _ _ | wotsPrf _ _ _ | forsPrf _ _ =>
    unfold msgInput honestInputY
    apply tweakInput_ne_of_type_ne rfl
    simp [Adrs.type, Adrs.fields]

/-! ## Exact agreement between `BSlhDsa128.Spec.Sign` (under `mkHashModel`) and direct `Y` formulas -/

private theorem sched_getD_eq_getElem {H Q k : Nat} (hk : k < (sched H Q).length) :
    (sched H Q).getD k 1 = (sched H Q)[k]'hk := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

section Agreement

variable {p : Params} (hv : p.Valid) {seed skSeed : Bytes} (hseed : seed.length = 16)
  {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
  {signed tbl : List (Bytes × Vector UInt8 32)}

include hv hseed

private abbrev Hmod (p : Params) (seed skSeed : Bytes) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (signed tbl : List (Bytes × Vector UInt8 32)) : HashModel :=
  mkHashModel p seed skSeed Y_pub Y_sec wctr signed tbl

omit hseed in
private theorem trees_drop_eq {j : Nat} (hj : j < p.d) :
    p.trees.drop j = (p.heights.getD j 0, p.quats.getD j 0) :: p.trees.drop (j + 1) := by
  have hj1 : j < p.heights.length := hj
  have hj2 : j < p.quats.length := by rw [hv.quats_length]; exact hj
  have hlt_z : j < (p.heights.zip p.quats).length := by rw [List.length_zip]; omega
  show (p.heights.zip p.quats).drop j = _
  rw [List.drop_eq_getElem_cons hlt_z, List.getElem_zip]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2,
    Option.getD_some]
  rfl

theorem boundSeed_mkHashModel :
    @boundSeed (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) p seed =
      boundSeedY Y_pub := by
  have hdom : IsKeyDomain p .params := ⟨trivial, fun h => by cases h⟩
  simp only [boundSeed, boundSeedT, th, hash, Traced.val_bind, Traced.val_pure]
  have h1 := mkHashModel_honestInputY hv hseed skSeed Y_pub Y_sec wctr signed tbl hdom
  simpa [honestInputY, bindInput, combineY, isSecAdrs, boundSeedY, truncY] using
    congrArg (fun v => v.toList.take 16) h1

theorem wotsSecret_mkHashModel {j g i : Nat}
    (hj : j < p.d) (hg : g < 2 ^ (p.h - (p.heights.take j).sum)) (hi : i < p.l) :
    @wotsSecret (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) (boundSeedY Y_pub) skSeed j g i =
      truncY Y_sec (.wotsPrf j g i) := by
  have hdom : IsKeyDomain p (.wotsPrf j g i) := ⟨⟨hj, hg, hi⟩, fun h => by cases h⟩
  simp only [wotsSecret, th, hash, Traced.val_bind, Traced.val_pure]
  have h1 := mkHashModel_honestInputY hv hseed skSeed Y_pub Y_sec wctr signed tbl hdom
  simpa [honestInputY, honestPayloadY, combineY, isSecAdrs, truncY] using congrArg (fun v => v.toList.take 16) h1

theorem chain_mkHashModel {j g i : Nat}
    (hj : j < p.d) (hg : g < 2 ^ (p.h - (p.heights.take j).sum)) (hi : i < p.l) :
    ∀ r, r ≤ p.w - 1 →
      (@chain (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) (boundSeedY Y_pub) j g i
        (@wotsSecret (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) (boundSeedY Y_pub) skSeed j g i) 0 r).val =
        chainY Y_sec j g i r
  | 0, _ => by
    simp only [chain, Traced.val_pure, chainY]
    exact wotsSecret_mkHashModel hv hseed hj hg hi
  | r + 1, hr => by
    have hsplit := congrArg Traced.val
      (@chain_add (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) (boundSeedY Y_pub) j g i
        (@wotsSecret (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) (boundSeedY Y_pub) skSeed j g i) 0 r 1)
    simp only [Traced.val_bind, Nat.zero_add] at hsplit
    rw [hsplit, chain_mkHashModel hj hg hi r (by omega)]
    have hdom : IsKeyDomain p (.wotsHash j g i r) := ⟨⟨hj, hg, hi, by omega⟩, fun h => by cases h⟩
    simp only [chain, th, hash, Traced.val_bind, Traced.val_pure]
    have h1 := mkHashModel_honestInputY hv hseed skSeed Y_pub Y_sec wctr signed tbl hdom
    simpa [honestInputY, honestPayloadY, combineY, isSecAdrs, chainY, truncY] using
      congrArg (fun v => v.toList.take 16) h1

theorem wotsPublic_mkHashModel {j g : Nat}
    (hj : j < p.d) (hg : g < 2 ^ (p.h - (p.heights.take j).sum)) :
    (@wotsPublic (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) p (boundSeedY Y_pub) skSeed j g).val =
      truncY Y_pub (.wotsPk j g) := by
  letI : HashModel := Hmod p seed skSeed Y_pub Y_sec wctr signed tbl
  have hends : (Traced.forList (fun i => chain (boundSeedY Y_pub) j g i (wotsSecret (boundSeedY Y_pub) skSeed j g i) 0 (p.w - 1))
      (List.range p.l)).val =
      (List.range p.l).map fun i => chainY Y_sec j g i (p.w - 1) := by
    rw [Traced.forList_val]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    exact chain_mkHashModel hv hseed hj hg hi (p.w - 1) (Nat.le_refl _)
  have hdom : IsKeyDomain p (.wotsPk j g) := ⟨⟨hj, hg⟩, fun h => by cases h⟩
  simp only [wotsPublic, Traced.val_bind, hends, th, hash, Traced.val_pure]
  have h1 := mkHashModel_honestInputY hv hseed skSeed Y_pub Y_sec wctr signed tbl hdom
  simpa [honestInputY, honestPayloadY, combineY, isSecAdrs, truncY] using
    congrArg (fun v => v.toList.take 16) h1

theorem forsSecret_mkHashModel {g m : Nat}
    (hg : g < 2 ^ p.h) (hm : m < p.k * 2 ^ p.a) :
    @forsSecret (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) (boundSeedY Y_pub) skSeed g m =
      truncY Y_sec (.forsPrf g m) := by
  have hdom : IsKeyDomain p (.forsPrf g m) := ⟨⟨hg, hm⟩, fun h => by cases h⟩
  simp only [forsSecret, th, hash, Traced.val_bind, Traced.val_pure]
  have h1 := mkHashModel_honestInputY hv hseed skSeed Y_pub Y_sec wctr signed tbl hdom
  simpa [honestInputY, honestPayloadY, combineY, isSecAdrs, truncY] using
    congrArg (fun v => v.toList.take 16) h1

theorem forsLeaf_mkHashModel {g m : Nat}
    (hg : g < 2 ^ p.h) (hm : m < p.k * 2 ^ p.a) :
    (@forsLeaf (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) (boundSeedY Y_pub) skSeed g m).val =
      forsLeafY Y_pub g m := by
  letI : HashModel := Hmod p seed skSeed Y_pub Y_sec wctr signed tbl
  have hsec := forsSecret_mkHashModel (seed := seed) (skSeed := skSeed) (Y_pub := Y_pub)
    (Y_sec := Y_sec) (wctr := wctr) (signed := signed) (tbl := tbl) hv hseed hg hm
  have hdom : IsKeyDomain p (.forsTree g 0 m) := by
    refine ⟨⟨hg, Nat.zero_le _, ?_⟩, fun h => by cases h⟩
    simpa [shift] using hm
  simp only [forsLeaf, hsec, th, hash, Traced.val_bind, Traced.val_pure]
  have h1 := mkHashModel_honestInputY hv hseed skSeed Y_pub Y_sec wctr signed tbl hdom
  simpa [honestInputY, honestPayloadY, combineY, isSecAdrs, forsLeafY, truncY, forsAdrs] using
    congrArg (fun v => v.toList.take 16) h1

private theorem treeNode_mkHashModel_gen {adrs : Nat → Nat → Adrs} {bs : List Nat}
    {leaf : Nat → Traced Bytes} {leafY : Nat → Bytes}
    (hdom_node : ∀ lv m, 1 ≤ lv → lv ≤ bs.length → m < 2 ^ (bs.sum - (bs.take lv).sum) →
      IsKeyDomain p (adrs lv m) ∧
      adrs lv m ≠ .params ∧
      honestPayloadY p skSeed Y_pub Y_sec wctr (adrs lv m) =
        honestChildrenY Y_pub adrs leafY bs (lv - 1) m ∧
      isSecAdrs (adrs lv m) = false)
    (hleaf : ∀ m, m < 2 ^ bs.sum → (leaf m).val = leafY m) :
    ∀ lv, lv ≤ bs.length → ∀ m, m < 2 ^ (bs.sum - (bs.take lv).sum) →
      (@treeNode (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) (boundSeedY Y_pub) adrs leaf (bs.take lv).reverse m).val =
        treeNodeY Y_pub adrs leafY (bs.take lv).reverse m
  | 0, _, m, hm => by
    simp only [List.take_zero, List.reverse_nil, treeNode, treeNodeY]
    simpa using hleaf m (by simpa using hm)
  | lv + 1, hlv, m, hm => by
    letI : HashModel := Hmod p seed skSeed Y_pub Y_sec wctr signed tbl
    have hlt : lv < bs.length := by omega
    have hrev : (bs.take (lv + 1)).reverse = bs.getD lv 1 :: (bs.take lv).reverse := by
      have h1 : bs.take (lv + 1) = bs.take lv ++ [bs[lv]'hlt] := List.take_succ_eq_append_getElem hlt
      have h2 : bs.getD lv 1 = bs[lv]'hlt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      rw [h1, h2, List.reverse_append, List.reverse_singleton, List.singleton_append]
    have hsum_step : (bs.take (lv + 1)).sum = (bs.take lv).sum + bs.getD lv 1 := by
      have h1 : bs.take (lv + 1) = bs.take lv ++ [bs[lv]'hlt] := List.take_succ_eq_append_getElem hlt
      have h2 : bs.getD lv 1 = bs[lv]'hlt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      rw [h1, h2, List.sum_append, List.sum_singleton]
    have hsum_le : (bs.take (lv + 1)).sum ≤ bs.sum := by
      have := congrArg List.sum (List.take_append_drop (lv + 1) bs)
      rw [List.sum_append] at this
      omega
    have hchild : ∀ c < 2 ^ bs.getD lv 1,
        (treeNode (boundSeedY Y_pub) adrs leaf (bs.take lv).reverse (m * 2 ^ bs.getD lv 1 + c)).val =
          treeNodeY Y_pub adrs leafY (bs.take lv).reverse (m * 2 ^ bs.getD lv 1 + c) := by
      intro c hc
      refine treeNode_mkHashModel_gen hdom_node hleaf lv (by omega) _ ?_
      have hexp : bs.sum - (bs.take lv).sum = (bs.sum - (bs.take (lv + 1)).sum) + bs.getD lv 1 := by omega
      rw [hexp, Nat.pow_add]
      have hmul : (m + 1) * 2 ^ bs.getD lv 1 ≤ 2 ^ (bs.sum - (bs.take (lv + 1)).sum) * 2 ^ bs.getD lv 1 :=
        Nat.mul_le_mul_right _ hm
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    have hfor : (Traced.forList (fun c =>
          treeNode (boundSeedY Y_pub) adrs leaf (bs.take lv).reverse (m * 2 ^ bs.getD lv 1 + c))
          (List.range (2 ^ bs.getD lv 1))).val =
        (List.range (2 ^ bs.getD lv 1)).map fun c =>
          treeNodeY Y_pub adrs leafY (bs.take lv).reverse (m * 2 ^ bs.getD lv 1 + c) := by
      rw [Traced.forList_val]
      refine List.map_congr_left fun c hc => hchild c (List.mem_range.mp hc)
    obtain ⟨hdom, hne9, hpl, hsec⟩ := hdom_node (lv + 1) m (Nat.succ_le_succ (Nat.zero_le _)) hlv hm
    have hlen_rev : (bs.take lv).reverse.length = lv := by simp [Nat.min_eq_left (by omega : lv ≤ bs.length)]
    rw [hrev]
    simp only [treeNode, Traced.val_bind, hfor, hlen_rev, th, hash, Traced.val_pure]
    have h1 := mkHashModel_honestInputY hv hseed skSeed Y_pub Y_sec wctr signed tbl hdom
    have hinput : tweakInput (boundSeedY Y_pub) (adrs (lv + 1) m)
        ((List.range (2 ^ bs.getD lv 1)).map fun c =>
          treeNodeY Y_pub adrs leafY (bs.take lv).reverse (m * 2 ^ bs.getD lv 1 + c)).flatten =
        honestInputY p seed skSeed Y_pub Y_sec wctr (adrs (lv + 1) m) := by
      rw [honestInputY_of_ne_params hne9, hpl]
      rfl
    rw [hinput, h1]
    simp [treeNodeY, hlen_rev, combineY, hsec, truncY]

private theorem treeNode_fors_mkHashModel_gen {g0 : Nat} (hg0 : g0 < 2 ^ p.h) :
    ∀ lv, lv ≤ p.a - p.fq → ∀ m, m < p.k * 2 ^ (p.a - shift p.fq lv) →
      (@treeNode (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) (boundSeedY Y_pub) (forsAdrs g0)
        (@forsLeaf (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) (boundSeedY Y_pub) skSeed g0)
        ((sched p.a p.fq).take lv).reverse m).val =
        treeNodeY Y_pub (forsAdrs g0) (forsLeafY Y_pub g0) ((sched p.a p.fq).take lv).reverse m
  | 0, _, m, hm => by
    simp only [List.take_zero, List.reverse_nil, treeNode, treeNodeY]
    exact forsLeaf_mkHashModel hv hseed hg0 (by simpa [shift] using hm)
  | lv + 1, hlv, m, hm => by
    letI : HashModel := Hmod p seed skSeed Y_pub Y_sec wctr signed tbl
    have hfq : 2 * p.fq ≤ p.a := by have := hv.fq_lt; omega
    have hlen_sched : (sched p.a p.fq).length = p.a - p.fq := sched_length p.a p.fq hfq
    have hlt : lv < (sched p.a p.fq).length := by omega
    have hrev : ((sched p.a p.fq).take (lv + 1)).reverse =
        (sched p.a p.fq).getD lv 1 :: ((sched p.a p.fq).take lv).reverse := by
      have h1 := List.take_succ_eq_append_getElem hlt
      have h2 := sched_getD_eq_getElem hlt
      rw [h1, h2, List.reverse_append, List.reverse_singleton, List.singleton_append]
    have hsum1 : ((sched p.a p.fq).take (lv + 1)).sum = shift p.fq (lv + 1) := by
      rw [sched_take_sum p.a p.fq (lv + 1) hfq, Nat.min_eq_left hlv]
    have hsum0 : ((sched p.a p.fq).take lv).sum = shift p.fq lv := by
      rw [sched_take_sum p.a p.fq lv hfq, Nat.min_eq_left (by omega)]
    have hstep : shift p.fq (lv + 1) = shift p.fq lv + (sched p.a p.fq).getD lv 1 := by
      have h1 := List.take_succ_eq_append_getElem hlt
      have h2 := sched_getD_eq_getElem hlt
      rw [← hsum1, ← hsum0, h1, h2, List.sum_append, List.sum_singleton]
    have hsh_le : shift p.fq (lv + 1) ≤ p.a := shift_le p.a p.fq (lv + 1) hfq hlv
    have hchild : ∀ c < 2 ^ (sched p.a p.fq).getD lv 1,
        (treeNode (boundSeedY Y_pub) (forsAdrs g0) (forsLeaf (boundSeedY Y_pub) skSeed g0) ((sched p.a p.fq).take lv).reverse
          (m * 2 ^ (sched p.a p.fq).getD lv 1 + c)).val =
          treeNodeY Y_pub (forsAdrs g0) (forsLeafY Y_pub g0) ((sched p.a p.fq).take lv).reverse
            (m * 2 ^ (sched p.a p.fq).getD lv 1 + c) := by
      intro c hc
      refine treeNode_fors_mkHashModel_gen hg0 lv (by omega) _ ?_
      have hexp : p.a - shift p.fq lv = (p.a - shift p.fq (lv + 1)) + (sched p.a p.fq).getD lv 1 := by omega
      rw [hexp, Nat.pow_add, ← Nat.mul_assoc]
      have hmul : (m + 1) * 2 ^ (sched p.a p.fq).getD lv 1 ≤
          (p.k * 2 ^ (p.a - shift p.fq (lv + 1))) * 2 ^ (sched p.a p.fq).getD lv 1 :=
        Nat.mul_le_mul_right _ hm
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    have hfor : (Traced.forList (fun c =>
          treeNode (boundSeedY Y_pub) (forsAdrs g0) (forsLeaf (boundSeedY Y_pub) skSeed g0) ((sched p.a p.fq).take lv).reverse
            (m * 2 ^ (sched p.a p.fq).getD lv 1 + c))
          (List.range (2 ^ (sched p.a p.fq).getD lv 1))).val =
        (List.range (2 ^ (sched p.a p.fq).getD lv 1)).map fun c =>
          treeNodeY Y_pub (forsAdrs g0) (forsLeafY Y_pub g0) ((sched p.a p.fq).take lv).reverse
            (m * 2 ^ (sched p.a p.fq).getD lv 1 + c) := by
      rw [Traced.forList_val]
      refine List.map_congr_left fun c hc => hchild c (List.mem_range.mp hc)
    have hdom : IsKeyDomain p (.forsTree g0 (lv + 1) m) := ⟨⟨hg0, hlv, hm⟩, fun h => by cases h⟩
    have hlen_rev : ((sched p.a p.fq).take lv).reverse.length = lv := by
      simp [Nat.min_eq_left (by omega : lv ≤ (sched p.a p.fq).length)]
    rw [hrev]
    simp only [treeNode, Traced.val_bind, hfor, hlen_rev, th, hash, Traced.val_pure]
    have h1 := mkHashModel_honestInputY hv hseed skSeed Y_pub Y_sec wctr signed tbl hdom
    have hinput : tweakInput (boundSeedY Y_pub) (forsAdrs g0 (lv + 1) m)
        ((List.range (2 ^ (sched p.a p.fq).getD lv 1)).map fun c =>
          treeNodeY Y_pub (forsAdrs g0) (forsLeafY Y_pub g0) ((sched p.a p.fq).take lv).reverse
            (m * 2 ^ (sched p.a p.fq).getD lv 1 + c)).flatten =
        honestInputY p seed skSeed Y_pub Y_sec wctr (.forsTree g0 (lv + 1) m) := by
      simp [honestInputY, honestPayloadY, honestChildrenY, forsAdrs]
    rw [hinput, h1]
    simp [treeNodeY, hlen_rev, combineY, isSecAdrs, truncY, forsAdrs]

omit hseed in
private theorem heights_quats_ok {j : Nat} (hj : j < p.d) :
    let hj' := p.heights.getD j 0
    let qj' := p.quats.getD j 0
    1 ≤ hj' ∧ hj' ≤ 32 ∧ 2 * qj' ≤ hj' ∧ (j + 1 < p.d → 2 * qj' + 1 ≤ hj') := by
  have hmem : (p.heights.getD j 0, p.quats.getD j 0) ∈ p.trees := by
    unfold Params.trees
    have hj1 : j < p.heights.length := hj
    have hj2 : j < p.quats.length := by rw [hv.quats_length]; exact hj
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2, Option.getD_some, Option.getD_some]
    have hlen : j < (p.heights.zip p.quats).length := by rw [List.length_zip]; omega
    have hget : (p.heights.zip p.quats)[j]'hlen = (p.heights[j]'hj1, p.quats[j]'hj2) :=
      List.getElem_zip
    rw [← hget]
    exact List.getElem_mem hlen
  obtain ⟨h1, h2, h3⟩ := treesOK_mem hv.trees_ok _ hmem
  refine ⟨h1, h2, h3, fun hlt => ?_⟩
  have hd2 : p.d = 2 := by have := hv.d_le; omega
  have hj0 : j = 0 := by omega
  subst hj0
  cases hh : p.heights with
  | nil => simp [Params.d, hh] at hd2
  | cons h0 hs =>
    cases hs with
    | nil => simp [Params.d, hh] at hd2
    | cons h1' hs' =>
      cases hq : p.quats with
      | nil => have := hv.quats_length; rw [hq, hd2] at this; simp at this
      | cons q0 qs =>
        cases qs with
        | nil => have := hv.quats_length; rw [hq, hd2] at this; simp at this
        | cons q1 qs' =>
          have hok := hv.trees_ok
          simp only [Params.trees, hh, hq, List.zip_cons_cons] at hok
          obtain ⟨hq0, -⟩ := treesOK_cons hok
          simpa [hh, hq] using hq0

theorem treeNode_hypertree_mkHashModel {j tr : Nat} (hj : j < p.d)
    (htr : tr < 2 ^ (p.h - (p.heights.take (j + 1)).sum)) :
    let hj' := p.heights.getD j 0
    let qj' := p.quats.getD j 0
    ∀ lv, lv ≤ hj' - qj' → ∀ m, m < 2 ^ (hj' - shift qj' lv) →
      (@treeNode (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) (boundSeedY Y_pub) (treeAdrs j tr)
        (@wotsLeaf (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) p (boundSeedY Y_pub) skSeed j tr hj')
        ((sched hj' qj').take lv).reverse m).val =
        treeNodeY Y_pub (treeAdrs j tr) (wotsLeafY Y_pub j tr hj') ((sched hj' qj').take lv).reverse m := by
  intro hj' qj'
  obtain ⟨-, -, hq, -⟩ := heights_quats_ok hv hj
  have htake_step : (p.heights.take (j + 1)).sum = (p.heights.take j).sum + hj' := by
    have hlt : j < p.heights.length := hj
    have h1 := List.take_succ_eq_append_getElem hlt
    have h2 : hj' = p.heights[j]'hlt := by
      simp only [hj', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [h1, h2, List.sum_append, List.sum_singleton]
  have hsum_le : (p.heights.take (j + 1)).sum ≤ p.h := by
    unfold Params.h
    have := congrArg List.sum (List.take_append_drop (j + 1) p.heights)
    rw [List.sum_append] at this
    omega
  have hsched_len : (sched hj' qj').length = hj' - qj' := sched_length hj' qj' hq
  have hsched_sum : (sched hj' qj').sum = hj' := sched_sum hj' qj' hq
  intro lv hlv m hm
  have hsum_lv : ((sched hj' qj').take lv).sum = shift qj' lv := by
    rw [sched_take_sum hj' qj' lv hq, Nat.min_eq_left hlv]
  refine treeNode_mkHashModel_gen hv hseed (bs := sched hj' qj') ?_ ?_ lv (by omega) m (by rw [hsched_sum, hsum_lv]; exact hm)
  · intro lv' m' h1 h2 hm'
    rw [hsched_len] at h2
    rw [hsched_sum, sched_take_sum hj' qj' lv' hq, Nat.min_eq_left h2] at hm'
    refine ⟨⟨⟨hj, htr, h1, h2, hm'⟩, fun h => by cases h⟩, (fun h => by cases h), ?_, rfl⟩
    simp [honestPayloadY, treeAdrs, hj', qj']
  · intro m' hm'
    rw [hsched_sum] at hm'
    have hg_lt : tr * 2 ^ hj' + m' < 2 ^ (p.h - (p.heights.take j).sum) := by
      have hexp : p.h - (p.heights.take j).sum = (p.h - (p.heights.take (j + 1)).sum) + hj' := by omega
      rw [hexp, Nat.pow_add]
      have hmul : (tr + 1) * 2 ^ hj' ≤ 2 ^ (p.h - (p.heights.take (j + 1)).sum) * 2 ^ hj' :=
        Nat.mul_le_mul_right _ htr
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    exact wotsPublic_mkHashModel hv hseed hj hg_lt

theorem treeRoot_mkHashModel {j tr : Nat} (hj : j < p.d)
    (htr : tr < 2 ^ (p.h - (p.heights.take (j + 1)).sum)) :
    @treeRoot (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) p (boundSeedY Y_pub) skSeed j tr
        (p.heights.getD j 0) (p.quats.getD j 0) =
      treeRootY Y_pub j tr (p.heights.getD j 0) (p.quats.getD j 0) := by
  obtain ⟨-, -, hq, -⟩ := heights_quats_ok hv hj
  let hj' := p.heights.getD j 0
  let qj' := p.quats.getD j 0
  have htake : (sched hj' qj').take (hj' - qj') = sched hj' qj' :=
    List.take_of_length_le (by rw [sched_length hj' qj' hq]; exact Nat.le_refl _)
  have h0 : 0 < 2 ^ (hj' - shift qj' (hj' - qj')) := Nat.two_pow_pos _
  have h := treeNode_hypertree_mkHashModel (seed := seed) (skSeed := skSeed) (Y_pub := Y_pub)
    (Y_sec := Y_sec) (wctr := wctr) (signed := signed) (tbl := tbl) hv hseed hj htr (hj' - qj') (Nat.le_refl _) 0 h0
  rw [htake] at h
  exact h

theorem treeTop_mkHashModel {j tr : Nat} (hj : j + 1 < p.d)
    (htr : tr < 2 ^ (p.h - (p.heights.take (j + 1)).sum)) :
    @treeTop (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) p (boundSeedY Y_pub) skSeed j tr
        (p.heights.getD j 0) (p.quats.getD j 0) =
      treeTopY Y_pub j tr (p.heights.getD j 0) (p.quats.getD j 0) := by
  have hj_lt : j < p.d := by omega
  obtain ⟨-, -, hq, hq1⟩ := heights_quats_ok hv hj_lt
  have hq1' := hq1 hj
  let hj' := p.heights.getD j 0
  let qj' := p.quats.getD j 0
  have htake : (sched hj' qj').take (hj' - 1 - qj') = sched (hj' - 1) qj' := by
    rw [sched_top hj' qj' hq1', List.take_append_of_le_length (by rw [sched_length _ _ (by omega)]; exact Nat.le_refl _)]
    exact List.take_of_length_le (by rw [sched_length _ _ (by omega)]; exact Nat.le_refl _)
  have hsh : shift qj' (hj' - 1 - qj') = hj' - 1 := by
    unfold shift; split <;> omega
  have hpow : 2 ^ (hj' - shift qj' (hj' - 1 - qj')) = 2 := by
    rw [hsh, show hj' - (hj' - 1) = 1 by omega]
  have h0 := treeNode_hypertree_mkHashModel (seed := seed) (skSeed := skSeed) (Y_pub := Y_pub)
    (Y_sec := Y_sec) (wctr := wctr) (signed := signed) (tbl := tbl) hv hseed hj_lt htr (hj' - 1 - qj')
    (by omega) 0 (by rw [hpow]; decide)
  have h1 := treeNode_hypertree_mkHashModel (seed := seed) (skSeed := skSeed) (Y_pub := Y_pub)
    (Y_sec := Y_sec) (wctr := wctr) (signed := signed) (tbl := tbl) hv hseed hj_lt htr (hj' - 1 - qj')
    (by omega) 1 (by rw [hpow]; decide)
  rw [htake] at h0 h1
  unfold treeTop treeTopY
  rw [h0, h1]

theorem pkRoot_mkHashModel :
    @pkRoot (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) p seed skSeed =
      pkRootY p Y_pub := by
  have hd_pos := hv.d_pos
  have hlast : p.trees.getLast?.getD (0, 0) = (p.heights.getD (p.d - 1) 0, p.quats.getD (p.d - 1) 0) := by
    have hlt1 : p.d - 1 < p.heights.length := by change p.d - 1 < p.d; omega
    have hlt2 : p.d - 1 < p.quats.length := by rw [hv.quats_length]; omega
    have hlen : p.trees.length = p.d := hv.trees_length
    have hlt_t : p.trees.length - 1 < p.trees.length := by rw [hlen]; omega
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt_t, Option.getD_some]
    have hlt_z : p.d - 1 < (p.heights.zip p.quats).length := by rw [List.length_zip]; omega
    have hidx_eq : p.trees.length - 1 = p.d - 1 := by omega
    show (p.heights.zip p.quats)[p.trees.length - 1]'hlt_t = _
    simp only [hidx_eq, List.getElem_zip, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2, Option.getD_some]
  have htake : (p.heights.take (p.d - 1 + 1)).sum = p.h := by
    rw [Nat.sub_add_cancel hd_pos]
    unfold Params.d Params.h
    rw [List.take_of_length_le (Nat.le_refl _)]
  unfold pkRoot pkRootY
  rw [hlast, boundSeed_mkHashModel hv hseed]
  exact treeRoot_mkHashModel hv hseed (by omega) (by rw [htake, Nat.sub_self]; decide)

theorem forsTop_mkHashModel {g0 i : Nat} (hg0 : g0 < 2 ^ p.h) (hi : i < p.k) :
    @forsTop (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) p (boundSeedY Y_pub) skSeed g0 i =
      forsTopY p Y_pub g0 i := by
  have hfq := hv.fq_lt
  have htake : (sched p.a p.fq).take (p.a - 1 - p.fq) = sched (p.a - 1) p.fq := by
    rw [sched_top p.a p.fq hfq, List.take_append_of_le_length (by rw [sched_length _ _ (by omega)]; exact Nat.le_refl _)]
    exact List.take_of_length_le (by rw [sched_length _ _ (by omega)]; exact Nat.le_refl _)
  have hsh : shift p.fq (p.a - 1 - p.fq) = p.a - 1 := by
    unfold shift; split <;> omega
  have hpow : p.k * 2 ^ (p.a - shift p.fq (p.a - 1 - p.fq)) = p.k * 2 := by
    rw [hsh, show p.a - (p.a - 1) = 1 by omega]
  have h0 := treeNode_fors_mkHashModel_gen (seed := seed) (skSeed := skSeed) (Y_pub := Y_pub)
    (Y_sec := Y_sec) (wctr := wctr) (signed := signed) (tbl := tbl) hv hseed hg0 (p.a - 1 - p.fq)
    (by omega) (2 * i) (by rw [hpow]; omega)
  have h1 := treeNode_fors_mkHashModel_gen (seed := seed) (skSeed := skSeed) (Y_pub := Y_pub)
    (Y_sec := Y_sec) (wctr := wctr) (signed := signed) (tbl := tbl) hv hseed hg0 (p.a - 1 - p.fq)
    (by omega) (2 * i + 1) (by rw [hpow]; omega)
  rw [htake] at h0 h1
  unfold forsTop forsTopY
  rw [h0, h1]

theorem forsMsg_mkHashModel {g0 : Nat} (hg0 : g0 < 2 ^ p.h) :
    @forsMsg (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) p (boundSeedY Y_pub) skSeed g0 =
      forsMsgY p Y_pub g0 := by
  unfold forsMsg forsMsgY
  congr 1
  refine List.map_congr_left fun i hi => forsTop_mkHashModel hv hseed hg0 (List.mem_range.mp hi)

theorem honestP_mkHashModel {j g : Nat} (hj : j < p.d)
    (hg : g < 2 ^ (p.h - (p.heights.take j).sum)) :
    @honestP (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) p (boundSeedY Y_pub) skSeed j g =
      honestPY p Y_pub j g := by
  cases j with
  | zero =>
    simp only [honestP, honestPY]
    exact forsMsg_mkHashModel hv hseed (by simpa using hg)
  | succ j =>
    simp only [honestP, honestPY]
    exact treeTop_mkHashModel hv hseed hj hg

/-- Under `mkHashModel`, `BSlhDsa128.Security.honestPayload` agrees with `honestPayloadY` on every
post-derivation key-determined address `a` (`IsKeyDomain p a`, `a ≠ .params`). -/
theorem honestPayload_mkHashModel {a : Adrs} (ha : IsKeyDomain p a) (hne : a ≠ .params) :
    @honestPayload (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) p (boundSeedY Y_pub) skSeed wctr a =
      some (honestPayloadY p skSeed Y_pub Y_sec wctr a) := by
  cases a with
  | msgDigest => exact absurd rfl ha.2
  | params => exact absurd rfl hne
  | wotsPrf j g i => rfl
  | forsPrf g m => rfl
  | wotsHash j g i pos =>
    obtain ⟨hj, hg, hi, hpos⟩ := ha.1
    simp only [honestPayload, honestPayloadY, Option.some.injEq]
    exact chain_mkHashModel hv hseed hj hg hi pos (by omega)
  | wotsPk j g =>
    obtain ⟨hj, hg⟩ := ha.1
    simp only [honestPayload, honestPayloadY, Option.some.injEq]
    congr 1
    refine List.map_congr_left fun i hi =>
      chain_mkHashModel hv hseed hj hg (List.mem_range.mp hi) (p.w - 1) (Nat.le_refl _)
  | wotsDigest j g =>
    obtain ⟨hj, hg⟩ := ha.1
    simp only [honestPayload, honestPayloadY, Option.some.injEq]
    rw [honestP_mkHashModel hv hseed hj hg]
  | forsTree g lv m =>
    obtain ⟨hg, hlv, hm⟩ := ha.1
    cases lv with
    | zero =>
      simp only [honestPayload, honestPayloadY, ↓reduceIte, Option.some.injEq]
      exact forsSecret_mkHashModel hv hseed hg (by simpa [shift] using hm)
    | succ lv =>
      simp only [honestPayload, honestPayloadY, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        Option.some.injEq, honestChildren, honestChildrenY]
      congr 1
      have hfq : 2 * p.fq ≤ p.a := by have := hv.fq_lt; omega
      have hlt : lv < (sched p.a p.fq).length := by rw [sched_length p.a p.fq hfq]; omega
      have hsum1 : ((sched p.a p.fq).take (lv + 1)).sum = shift p.fq (lv + 1) := by
        rw [sched_take_sum p.a p.fq (lv + 1) hfq, Nat.min_eq_left hlv]
      have hsum0 : ((sched p.a p.fq).take lv).sum = shift p.fq lv := by
        rw [sched_take_sum p.a p.fq lv hfq, Nat.min_eq_left (by omega)]
      have hstep : shift p.fq (lv + 1) = shift p.fq lv + (sched p.a p.fq).getD lv 1 := by
        rw [← hsum1, ← hsum0, List.take_succ_eq_append_getElem hlt, sched_getD_eq_getElem hlt,
          List.sum_append, List.sum_singleton]
      have hsh_le : shift p.fq (lv + 1) ≤ p.a := shift_le p.a p.fq (lv + 1) hfq hlv
      refine List.map_congr_left fun c hc => ?_
      have hc' := List.mem_range.mp hc
      refine treeNode_fors_mkHashModel_gen hv hseed hg lv (by omega) _ ?_
      have hexp : p.a - shift p.fq lv = (p.a - shift p.fq (lv + 1)) + (sched p.a p.fq).getD lv 1 := by omega
      rw [hexp, Nat.pow_add, ← Nat.mul_assoc]
      have hmul : (m + 1) * 2 ^ (sched p.a p.fq).getD lv 1 ≤
          (p.k * 2 ^ (p.a - shift p.fq (lv + 1))) * 2 ^ (sched p.a p.fq).getD lv 1 :=
        Nat.mul_le_mul_right _ hm
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
  | tree j tr lv m =>
    obtain ⟨hj, htr, h1, hlv, hm⟩ := ha.1
    cases lv with
    | zero => omega
    | succ lv =>
      simp only [honestPayload, honestPayloadY, Nat.add_sub_cancel, Option.some.injEq,
        honestChildren, honestChildrenY]
      congr 1
      obtain ⟨-, -, hq, -⟩ := heights_quats_ok hv hj
      let hj' := p.heights.getD j 0
      let qj' := p.quats.getD j 0
      have hlt : lv < (sched hj' qj').length := by rw [sched_length hj' qj' hq]; omega
      have hsum1 : ((sched hj' qj').take (lv + 1)).sum = shift qj' (lv + 1) := by
        rw [sched_take_sum hj' qj' (lv + 1) hq, Nat.min_eq_left hlv]
      have hsum0 : ((sched hj' qj').take lv).sum = shift qj' lv := by
        rw [sched_take_sum hj' qj' lv hq, Nat.min_eq_left (by omega)]
      have hstep : shift qj' (lv + 1) = shift qj' lv + (sched hj' qj').getD lv 1 := by
        rw [← hsum1, ← hsum0, List.take_succ_eq_append_getElem hlt, sched_getD_eq_getElem hlt,
          List.sum_append, List.sum_singleton]
      have hsh_le : shift qj' (lv + 1) ≤ hj' := shift_le hj' qj' (lv + 1) hq hlv
      refine List.map_congr_left fun c hc => ?_
      have hc' := List.mem_range.mp hc
      refine treeNode_hypertree_mkHashModel hv hseed hj htr lv (by omega) _ ?_
      have hexp : hj' - shift qj' lv = (hj' - shift qj' (lv + 1)) + (sched hj' qj').getD lv 1 := by omega
      rw [hexp, Nat.pow_add]
      have hmul : (m + 1) * 2 ^ (sched hj' qj').getD lv 1 ≤
          2 ^ (hj' - shift qj' (lv + 1)) * 2 ^ (sched hj' qj').getD lv 1 :=
        Nat.mul_le_mul_right _ hm
      rw [Nat.add_mul, Nat.one_mul] at hmul
      dsimp only [hj', qj'] at hmul ⊢
      omega

omit hv hseed in
private theorem authPath_mkHashModel_gen {adrs : Nat → Nat → Adrs} {leaf : Nat → Traced Bytes}
    {leafY : Nat → Bytes} {all : List Nat}
    (hnode : ∀ lv, lv ≤ all.length → ∀ m, m < 2 ^ (all.sum - (all.take lv).sum) →
      (@treeNode (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) (boundSeedY Y_pub) adrs leaf (all.take lv).reverse m).val =
        treeNodeY Y_pub adrs leafY (all.take lv).reverse m) :
    ∀ (bs pre : List Nat) (pos : Nat), pre ++ bs = all → pos < 2 ^ all.sum →
      @authPath (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) (boundSeedY Y_pub) adrs leaf bs pre pos =
        authPathY Y_pub adrs leafY bs pre pos
  | [], _, _, _, _ => rfl
  | b :: bs, pre, pos, happ, hpos => by
    letI : HashModel := Hmod p seed skSeed Y_pub Y_sec wctr signed tbl
    have hpre_take : pre = all.take pre.length := by
      rw [← happ, List.take_left' rfl]
    have hpre_le : pre.length ≤ all.length := by rw [← happ, List.length_append]; omega
    have hsum_app : pre.sum + (b + bs.sum) = all.sum := by
      have := congrArg List.sum happ
      simpa [List.sum_append] using this
    have hsib : siblings (boundSeedY Y_pub) adrs leaf pre.reverse b (pos / 2 ^ pre.sum / 2 ^ b) (pos / 2 ^ pre.sum % 2 ^ b) =
        siblingsY Y_pub adrs leafY pre.reverse b (pos / 2 ^ pre.sum / 2 ^ b) (pos / 2 ^ pre.sum % 2 ^ b) := by
      unfold siblings siblingsY
      congr 1
      refine List.map_congr_left fun c hc => ?_
      rw [List.mem_filter, List.mem_range] at hc
      rw [hpre_take]
      refine hnode pre.length hpre_le _ ?_
      rw [← hpre_take]
      have hq_lt : pos / 2 ^ pre.sum < 2 ^ (all.sum - pre.sum) := by
        apply Nat.div_lt_of_lt_mul
        rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        exact hpos
      have hexp : all.sum - pre.sum = bs.sum + b := by omega
      have hqq_lt : pos / 2 ^ pre.sum / 2 ^ b < 2 ^ bs.sum := by
        apply Nat.div_lt_of_lt_mul
        rw [← Nat.pow_add, show b + bs.sum = all.sum - pre.sum by omega]
        exact hq_lt
      rw [hexp, Nat.pow_add]
      have hmul : (pos / 2 ^ pre.sum / 2 ^ b + 1) * 2 ^ b ≤ 2 ^ bs.sum * 2 ^ b :=
        Nat.mul_le_mul_right _ hqq_lt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    simp only [authPath, authPathY, hsib]
    congr 1
    exact authPath_mkHashModel_gen hnode bs (pre ++ [b]) pos (by simpa [List.append_assoc] using happ) hpos

private theorem authPath_fors_mkHashModel {g0 pos : Nat} (hg0 : g0 < 2 ^ p.h)
    (hpos : pos < p.k * 2 ^ p.a) :
    ∀ (bs pre : List Nat), pre ++ bs = sched p.a p.fq →
      @authPath (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) (boundSeedY Y_pub) (forsAdrs g0)
        (@forsLeaf (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) (boundSeedY Y_pub) skSeed g0) bs pre pos =
        authPathY Y_pub (forsAdrs g0) (forsLeafY Y_pub g0) bs pre pos
  | [], _, _ => rfl
  | b :: bs, pre, happ => by
    letI : HashModel := Hmod p seed skSeed Y_pub Y_sec wctr signed tbl
    have hfq : 2 * p.fq ≤ p.a := by have := hv.fq_lt; omega
    have hpre_take : pre = (sched p.a p.fq).take pre.length := by
      rw [← happ, List.take_left' rfl]
    have hlen_all : (sched p.a p.fq).length = p.a - p.fq := sched_length p.a p.fq hfq
    have hpre_le : pre.length ≤ p.a - p.fq := by
      have : pre.length ≤ (sched p.a p.fq).length := by rw [← happ, List.length_append]; omega
      omega
    have hpre_sum : pre.sum = shift p.fq pre.length := by
      have h1 : pre.sum = ((sched p.a p.fq).take pre.length).sum := congrArg List.sum hpre_take
      rw [h1, sched_take_sum p.a p.fq pre.length hfq, Nat.min_eq_left hpre_le]
    have hsum_all : (sched p.a p.fq).sum = p.a := sched_sum p.a p.fq hfq
    have hsum_app : pre.sum + (b + bs.sum) = p.a := by
      have := congrArg List.sum happ
      simpa [List.sum_append, hsum_all] using this
    have hsib : siblings (boundSeedY Y_pub) (forsAdrs g0) (forsLeaf (boundSeedY Y_pub) skSeed g0) pre.reverse b
          (pos / 2 ^ pre.sum / 2 ^ b) (pos / 2 ^ pre.sum % 2 ^ b) =
        siblingsY Y_pub (forsAdrs g0) (forsLeafY Y_pub g0) pre.reverse b
          (pos / 2 ^ pre.sum / 2 ^ b) (pos / 2 ^ pre.sum % 2 ^ b) := by
      unfold siblings siblingsY
      congr 1
      refine List.map_congr_left fun c hc => ?_
      rw [List.mem_filter, List.mem_range] at hc
      have hc_lt : c < 2 ^ b := hc.1
      rw [hpre_take]
      refine treeNode_fors_mkHashModel_gen hv hseed hg0 pre.length hpre_le _ ?_
      rw [← hpre_sum]
      have hq_lt : pos / 2 ^ pre.sum < p.k * 2 ^ (p.a - pre.sum) := by
        apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_left_comm, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        exact hpos
      have hexp : p.a - pre.sum = bs.sum + b := by omega
      have hqq_lt : pos / 2 ^ pre.sum / 2 ^ b < p.k * 2 ^ bs.sum := by
        apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_left_comm, ← Nat.pow_add, show b + bs.sum = p.a - pre.sum by omega]
        exact hq_lt
      rw [hexp, Nat.pow_add, ← Nat.mul_assoc]
      have hmul : (pos / 2 ^ pre.sum / 2 ^ b + 1) * 2 ^ b ≤ (p.k * 2 ^ bs.sum) * 2 ^ b :=
        Nat.mul_le_mul_right _ hqq_lt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have htake_sum : ((sched p.a p.fq).take pre.length).sum = pre.sum := congrArg List.sum hpre_take.symm
      rw [htake_sum]
      omega
    simp only [authPath, authPathY, hsib]
    congr 1
    exact authPath_fors_mkHashModel hg0 hpos bs (pre ++ [b]) (by simpa [List.append_assoc] using happ)

private theorem wotsSigValues_mkHashModel {j g : Nat}
    (hj : j < p.d) (hg : g < 2 ^ (p.h - (p.heights.take j).sum)) :
    ∀ (cs : List Nat) (i : Nat), i + cs.length ≤ p.l → (∀ c ∈ cs, c ≤ p.w - 1) →
      @wotsSigValues (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) (boundSeedY Y_pub) skSeed j g cs i =
        wotsSigValuesY Y_sec j g cs i
  | [], _, _, _ => rfl
  | c :: cs, i, hlen, hcs => by
    simp only [wotsSigValues, wotsSigValuesY, List.length_cons] at hlen ⊢
    rw [chain_mkHashModel hv hseed hj hg (by omega) c (hcs c (List.mem_cons_self ..)),
      wotsSigValues_mkHashModel hj hg cs (i + 1) (by omega) (fun x hx => hcs x (List.mem_cons_of_mem _ hx))]

private theorem signFors_mkHashModel {g0 : Nat} {dg : Bytes} (hg0 : g0 < 2 ^ p.h) :
    ∀ (i n : Nat), i + n ≤ p.k →
      @signFors (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) p (boundSeedY Y_pub) skSeed g0 dg i n =
        signForsY p Y_pub Y_sec g0 dg i n
  | _, 0, _ => rfl
  | i, n + 1, hin => by
    have hm_lt : i * 2 ^ p.a + forsIndex p dg i < p.k * 2 ^ p.a := by
      have hx := forsIndex_lt p dg i
      have hmul : (i + 1) * 2 ^ p.a ≤ p.k * 2 ^ p.a := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    simp only [signFors, signForsY]
    rw [forsSecret_mkHashModel hv hseed hg0 hm_lt,
      authPath_fors_mkHashModel hv hseed hg0 hm_lt (sched p.a p.fq) [] rfl,
      signFors_mkHashModel hg0 (i + 1) n (by omega)]

private theorem signLayers_mkHashModel {idx : Nat} (hidx : idx < 2 ^ p.h) :
    ∀ (j : Nat), j ≤ p.d →
      @signLayers (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) p (boundSeedY Y_pub) skSeed wctr idx j
        (p.heights.take j).sum (p.trees.drop j)
        (if j = 0 then forsMsgY p Y_pub idx
         else treeTopY Y_pub (j - 1) (idx / 2 ^ (p.heights.take j).sum)
           (p.heights.getD (j - 1) 0) (p.quats.getD (j - 1) 0)) =
      signLayersY p Y_pub Y_sec wctr idx j (p.heights.take j).sum (p.trees.drop j)
        (if j = 0 then forsMsgY p Y_pub idx
         else treeTopY Y_pub (j - 1) (idx / 2 ^ (p.heights.take j).sum)
           (p.heights.getD (j - 1) 0) (p.quats.getD (j - 1) 0)) := by
  letI : HashModel := Hmod p seed skSeed Y_pub Y_sec wctr signed tbl
  have step : ∀ k, ∀ j, j + k = p.d →
      signLayers p (boundSeedY Y_pub) skSeed wctr idx j (p.heights.take j).sum (p.trees.drop j) (honestPY p Y_pub j (idx / 2 ^ (p.heights.take j).sum)) =
      signLayersY p Y_pub Y_sec wctr idx j (p.heights.take j).sum (p.trees.drop j) (honestPY p Y_pub j (idx / 2 ^ (p.heights.take j).sum)) := by
    intro k
    induction k with
    | zero =>
      intro j hjk
      have hd : j = p.d := by omega
      have hdrop : p.trees.drop j = [] := List.drop_of_length_le (by rw [hv.trees_length]; omega)
      rw [hdrop]; rfl
    | succ k ih =>
      intro j hjk
      have hj : j < p.d := by omega
      have hj1 : j < p.heights.length := hj
      have hdrop : p.trees.drop j = (p.heights.getD j 0, p.quats.getD j 0) :: p.trees.drop (j + 1) :=
        trees_drop_eq hv hj
      let hj' := p.heights.getD j 0
      let qj' := p.quats.getD j 0
      let s := (p.heights.take j).sum
      let g := idx / 2 ^ s
      have hs_le : s ≤ p.h := by
        unfold Params.h
        have := congrArg List.sum (List.take_append_drop j p.heights)
        rw [List.sum_append] at this; omega
      have hg_lt : g < 2 ^ (p.h - s) := by
        apply Nat.div_lt_of_lt_mul
        rw [← Nat.pow_add, Nat.add_sub_of_le hs_le]
        exact hidx
      have hs_next : (p.heights.take (j + 1)).sum = s + hj' := by
        have h1 := List.take_succ_eq_append_getElem hj1
        have h2 : hj' = p.heights[j]'hj1 := by
          simp only [hj', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some]
        rw [h1, h2, List.sum_append, List.sum_singleton]
      have hs_next_le : s + hj' ≤ p.h := by
        rw [← hs_next]
        unfold Params.h
        have := congrArg List.sum (List.take_append_drop (j + 1) p.heights)
        rw [List.sum_append] at this; omega
      have htr_lt : g / 2 ^ hj' < 2 ^ (p.h - (p.heights.take (j + 1)).sum) := by
        rw [hs_next]
        apply Nat.div_lt_of_lt_mul
        rw [← Nat.pow_add, show hj' + (p.h - (s + hj')) = p.h - s by omega]
        exact hg_lt
      have hwd : (hash (wotsDigestInput (boundSeedY Y_pub) j g (honestPY p Y_pub j g) (wctr j g (honestPY p Y_pub j g)))).val =
          (Y_pub (.wotsDigest j g)).toList := by
        have hdom : IsKeyDomain p (.wotsDigest j g) := ⟨⟨hj, hg_lt⟩, fun h => by cases h⟩
        have h1 := mkHashModel_honestInputY hv hseed skSeed Y_pub Y_sec wctr signed tbl hdom
        simpa [hash, wotsDigestInput, honestInputY, honestPayloadY, combineY, isSecAdrs] using
          congrArg Vector.toList h1
      have hcs_eq : (digits p (hash (wotsDigestInput (boundSeedY Y_pub) j g (honestPY p Y_pub j g)
            (wctr j g (honestPY p Y_pub j g)))).val).getD [] = wotsDigitsY p Y_pub j g := by
        rw [hwd]; rfl
      have hcs_len : (wotsDigitsY p Y_pub j g).length ≤ p.l := by
        unfold wotsDigitsY
        cases hdig : digits p (Y_pub (.wotsDigest j g)).toList with
        | none => simp
        | some cs => simp [digits_length hdig]
      have hcs_lt : ∀ c ∈ wotsDigitsY p Y_pub j g, c ≤ p.w - 1 := by
        unfold wotsDigitsY
        cases hdig : digits p (Y_pub (.wotsDigest j g)).toList with
        | none => simp
        | some cs =>
          intro c hc
          have := digits_lt hdig c hc
          omega
      obtain ⟨-, -, hq, -⟩ := heights_quats_ok hv hj
      have hauth : authPath (boundSeedY Y_pub) (treeAdrs j (g / 2 ^ hj'))
            (wotsLeaf p (boundSeedY Y_pub) skSeed j (g / 2 ^ hj') hj') (sched hj' qj') [] (g % 2 ^ hj') =
          authPathY Y_pub (treeAdrs j (g / 2 ^ hj')) (wotsLeafY Y_pub j (g / 2 ^ hj') hj')
            (sched hj' qj') [] (g % 2 ^ hj') := by
        refine authPath_mkHashModel_gen (all := sched hj' qj') ?_ (sched hj' qj') [] (g % 2 ^ hj') rfl
          (by rw [sched_sum hj' qj' hq]; exact Nat.mod_lt _ (Nat.two_pow_pos hj'))
        intro lv hlv m hm
        rw [sched_length hj' qj' hq] at hlv
        rw [sched_sum hj' qj' hq, sched_take_sum hj' qj' lv hq, Nat.min_eq_left hlv] at hm
        exact treeNode_hypertree_mkHashModel hv hseed hj htr_lt lv hlv m hm
      rw [hdrop]
      simp only [signLayers, signLayersY]
      rw [hcs_eq, wotsSigValues_mkHashModel hv hseed hj hg_lt _ 0 (by omega) hcs_lt, hauth]
      congr 1
      cases k with
      | zero =>
        have hdrop2 : p.trees.drop (j + 1) = [] := List.drop_of_length_le (by rw [hv.trees_length]; omega)
        rw [hdrop2]; rfl
      | succ k' =>
        have hj1_lt : j + 1 < p.d := by omega
        rw [treeTop_mkHashModel hv hseed hj1_lt htr_lt]
        have hg_next : g / 2 ^ hj' = idx / 2 ^ (p.heights.take (j + 1)).sum := by
          rw [hs_next, Nat.pow_add, Nat.div_div_eq_div_mul]
        have hih := ih (j + 1) (by omega)
        rw [← hg_next, hs_next] at hih
        rw [trees_drop_eq hv hj1_lt] at hih ⊢
        exact hih
  intro j hj
  have h := step (p.d - j) j (by omega)
  cases j with
  | zero => simpa [honestPY] using h
  | succ j => simpa [honestPY] using h

/-- Exact agreement between `BSlhDsa128.sign` (under `mkHashModel`) and `signY` whenever the message digest
input (under `PK.seed′ = boundSeedY Y_pub`) maps to `d`. -/
theorem sign_mkHashModel {r ctr ctx msg : Bytes} {d : Vector UInt8 32}
    (hdig : (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl).sha256
      (msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg ctr) = d) :
    @sign (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) p seed skSeed r ctr wctr ctx msg =
      signY p Y_pub Y_sec wctr r ctr d.toList := by
  letI : HashModel := Hmod p seed skSeed Y_pub Y_sec wctr signed tbl
  have hdg : (hash (msgInput (boundSeed p seed) (pkRoot p seed skSeed) r ctx msg ctr)).val = d.toList := by
    rw [boundSeed_mkHashModel hv hseed, pkRoot_mkHashModel hv hseed, hash, hdig]
  have hidx : leafIndex p d.toList < 2 ^ p.h := leafIndex_lt p d.toList
  unfold sign signY
  dsimp only
  rw [hdg, boundSeed_mkHashModel hv hseed, signFors_mkHashModel hv hseed hidx 0 p.k (by omega),
    forsMsg_mkHashModel hv hseed hidx]
  have hlay := signLayers_mkHashModel (seed := seed) (skSeed := skSeed) (Y_pub := Y_pub)
    (Y_sec := Y_sec) (wctr := wctr) (signed := signed) (tbl := tbl) hv hseed hidx 0 (Nat.zero_le _)
  simpa using hlay

end Agreement

/-! ## Static exposed/hidden partition and decoupling from `(skSeed, Y_hid)` -/

/-- Whether WOTS key `(j, g)` is used by some digest in `Ds`. -/
def wotsUsedInDs (p : Params) (Ds : List (Vector UInt8 32)) (j g : Nat) : Bool :=
  Ds.any fun d => leafIndex p d.toList / 2 ^ (p.heights.take j).sum == g

/-- Whether FORS leaf `(idx, i, x)` is opened by some digest in `Ds`. -/
def forsOpenedInDs (p : Params) (Ds : List (Vector UInt8 32)) (idx i x : Nat) : Bool :=
  Ds.any fun d => leafIndex p d.toList == idx && forsIndex p d.toList i == x

/-- Secret addresses whose outputs are exposed by signatures for `Ds` (and their forward chains). -/
def isExposedSec (p : Params) (Y_pub : Adrs → Vector UInt8 32)
    (Ds : List (Vector UInt8 32)) : Adrs → Bool
  | .forsPrf g m => forsOpenedInDs p Ds g (m / 2 ^ p.a) (m % 2 ^ p.a)
  | .wotsPrf j g i => wotsUsedInDs p Ds j g && (wotsDigitsY p Y_pub j g).getD i p.w == 0
  | .wotsHash j g i r => wotsUsedInDs p Ds j g && decide ((wotsDigitsY p Y_pub j g).getD i p.w ≤ r + 1)
  | _ => false

/-- Key-determined addresses whose honest input and output depend only on `(Y_pub, Y_exp)`
(never touching `skSeed` or `Y_hid`). -/
def isExposedAdrs (p : Params) (Y_pub : Adrs → Vector UInt8 32)
    (Ds : List (Vector UInt8 32)) : Adrs → Bool
  | .wotsPrf _ _ _ => false
  | .forsPrf _ _ => false
  | .forsTree g 0 m => forsOpenedInDs p Ds g (m / 2 ^ p.a) (m % 2 ^ p.a)
  | .forsTree _ (_ + 1) _ => true
  | .tree _ _ _ _ => true
  | .wotsDigest _ _ => true
  | .wotsPk j g => wotsUsedInDs p Ds j g
  | .wotsHash j g i pos => wotsUsedInDs p Ds j g && decide ((wotsDigitsY p Y_pub j g).getD i p.w ≤ pos)
  | .msgDigest => false
  | .params => true

/-- Merge exposed and hidden secret-address tables according to `isExposedSec`. -/
def mergeSec (p : Params) (Y_pub : Adrs → Vector UInt8 32) (Ds : List (Vector UInt8 32))
    (Y_exp Y_hid : Adrs → Vector UInt8 32) (a : Adrs) : Vector UInt8 32 :=
  if isExposedSec p Y_pub Ds a then Y_exp a else Y_hid a

private theorem wotsDigitsY_getD_eq {p : Params} {Y_pub : Adrs → Vector UInt8 32} {j g i c : Nat}
    {cs : List Nat} (hdig : digits p (Y_pub (.wotsDigest j g)).toList = some cs)
    (hi : cs[i]? = some c) :
    (wotsDigitsY p Y_pub j g).getD i p.w = c := by
  simp [wotsDigitsY, hdig, List.getD_eq_getElem?_getD, hi]

/-- `signY` for any digest `d ∈ Ds` depends only on `(Y_pub, Y_exp)` (never on `Y_hid`). -/
theorem signY_depends_on_exp {p : Params} (hv : p.Valid) {Y_pub Y_exp Y_hid : Adrs → Vector UInt8 32}
    {wctr : Nat → Nat → Bytes → Bytes} (hpub : ValidPubTable p Y_pub wctr)
    {Ds : List (Vector UInt8 32)} {d : Vector UInt8 32} (hd : d ∈ Ds) (r ctr : Bytes) :
    signY p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr r ctr d.toList =
      signY p Y_pub Y_exp wctr r ctr d.toList := by
  have hfors : ∀ i n, i + n ≤ p.k →
      signForsY p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) (leafIndex p d.toList) d.toList i n =
        signForsY p Y_pub Y_exp (leafIndex p d.toList) d.toList i n := by
    intro i n
    induction n generalizing i with
    | zero => intro _; rfl
    | succ n ih =>
      intro hin
      simp only [signForsY]
      have hx := forsIndex_lt p d.toList i
      have hdiv : (i * 2 ^ p.a + forsIndex p d.toList i) / 2 ^ p.a = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos p.a), Nat.div_eq_of_lt hx, Nat.zero_add]
      have hmod : (i * 2 ^ p.a + forsIndex p d.toList i) % 2 ^ p.a = forsIndex p d.toList i := by
        rw [Nat.mul_add_mod_of_lt hx]
      have hexp : isExposedSec p Y_pub Ds (.forsPrf (leafIndex p d.toList) (i * 2 ^ p.a + forsIndex p d.toList i)) = true := by
        simp only [isExposedSec, hdiv, hmod, forsOpenedInDs, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
        exact ⟨d, hd, rfl, rfl⟩
      have htr : truncY (mergeSec p Y_pub Ds Y_exp Y_hid)
            (.forsPrf (leafIndex p d.toList) (i * 2 ^ p.a + forsIndex p d.toList i)) =
          truncY Y_exp (.forsPrf (leafIndex p d.toList) (i * 2 ^ p.a + forsIndex p d.toList i)) := by
        simp [truncY, mergeSec, hexp]
      rw [htr, ih (i + 1) (by omega)]
  have hwots : ∀ j g, j < p.d → g < 2 ^ (p.h - (p.heights.take j).sum) →
      wotsUsedInDs p Ds j g = true →
      wotsSigValuesY (mergeSec p Y_pub Ds Y_exp Y_hid) j g (wotsDigitsY p Y_pub j g) 0 =
        wotsSigValuesY Y_exp j g (wotsDigitsY p Y_pub j g) 0 := by
    intro j g hj hg hused
    obtain ⟨-, hsome⟩ := hpub j hj g hg
    cases hdig : digits p (Y_pub (.wotsDigest j g)).toList with
    | none => simp [hdig] at hsome
    | some cs =>
      have hcs_eq : wotsDigitsY p Y_pub j g = cs := by simp [wotsDigitsY, hdig]
      rw [hcs_eq]
      have hgen : ∀ (suf : List Nat) (i : Nat),
          (∀ t c, suf[t]? = some c → cs[i + t]? = some c) →
          wotsSigValuesY (mergeSec p Y_pub Ds Y_exp Y_hid) j g suf i =
            wotsSigValuesY Y_exp j g suf i := by
        intro suf
        induction suf with
        | nil => intro _ _; rfl
        | cons c suf ih =>
          intro i hmatch
          have hc0 : cs[i]? = some c := by simpa using hmatch 0 c rfl
          have hgetD : (wotsDigitsY p Y_pub j g).getD i p.w = c := wotsDigitsY_getD_eq hdig hc0
          have hch : chainY (mergeSec p Y_pub Ds Y_exp Y_hid) j g i c = chainY Y_exp j g i c := by
            cases c with
            | zero =>
              have hexp : isExposedSec p Y_pub Ds (.wotsPrf j g i) = true := by
                unfold isExposedSec; dsimp only; rw [hgetD]; simp [hused]
              simp [chainY, truncY, mergeSec, hexp]
            | succ c' =>
              have hexp : isExposedSec p Y_pub Ds (.wotsHash j g i c') = true := by
                unfold isExposedSec; dsimp only; rw [hgetD]; simp [hused]
              simp [chainY, truncY, mergeSec, hexp]
          simp only [wotsSigValuesY, hch]
          congr 1
          exact ih (i + 1) fun t x ht => by
            have := hmatch (t + 1) x ht
            rwa [show i + (t + 1) = i + 1 + t by omega] at this
      exact hgen cs 0 (fun t c ht => by simpa using ht)
  have hlay : ∀ k j, j + k = p.d → ∀ P,
      signLayersY p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr (leafIndex p d.toList) j
        (p.heights.take j).sum (p.trees.drop j) P =
      signLayersY p Y_pub Y_exp wctr (leafIndex p d.toList) j
        (p.heights.take j).sum (p.trees.drop j) P := by
    intro k
    induction k with
    | zero =>
      intro j hjk P
      have hdrop : p.trees.drop j = [] := List.drop_of_length_le (by rw [hv.trees_length]; omega)
      rw [hdrop]; rfl
    | succ k ih =>
      intro j hjk P
      have hj : j < p.d := by omega
      have hj1 : j < p.heights.length := hj
      have hdrop : p.trees.drop j = (p.heights.getD j 0, p.quats.getD j 0) :: p.trees.drop (j + 1) :=
        trees_drop_eq hv hj
      have hs_next : (p.heights.take (j + 1)).sum = (p.heights.take j).sum + p.heights.getD j 0 := by
        have h1 := List.take_succ_eq_append_getElem hj1
        have h2 : p.heights.getD j 0 = p.heights[j]'hj1 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some]
        rw [h1, h2, List.sum_append, List.sum_singleton]
      have hs_le : (p.heights.take j).sum ≤ p.h := by
        unfold Params.h
        have := congrArg List.sum (List.take_append_drop j p.heights)
        rw [List.sum_append] at this; omega
      have hg_lt : leafIndex p d.toList / 2 ^ (p.heights.take j).sum < 2 ^ (p.h - (p.heights.take j).sum) := by
        apply Nat.div_lt_of_lt_mul
        rw [← Nat.pow_add, Nat.add_sub_of_le hs_le]
        exact leafIndex_lt p d.toList
      have hused : wotsUsedInDs p Ds j (leafIndex p d.toList / 2 ^ (p.heights.take j).sum) = true := by
        simp only [wotsUsedInDs, List.any_eq_true, beq_iff_eq]
        exact ⟨d, hd, rfl⟩
      rw [hdrop]
      simp only [signLayersY]
      rw [hwots j _ hj hg_lt hused, ← hs_next, ih (j + 1) (by omega)]
  unfold signY
  dsimp only
  rw [hfors 0 p.k (by omega)]
  have h0 := hlay p.d 0 (by omega) (forsMsgY p Y_pub (leafIndex p d.toList))
  simpa using h0

/-- For every exposed key-determined address `a`, both `honestInputY` and `combineY` depend only on
`(Y_pub, Y_exp)` (independent of `skSeed` and `Y_hid`). -/
theorem exposed_depends_on_exp {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    {Y_pub Y_exp Y_hid : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable p Y_pub wctr) {Ds : List (Vector UInt8 32)}
    {a : Adrs} (hdom : IsKeyDomain p a) (hexp : isExposedAdrs p Y_pub Ds a = true) :
    honestInputY p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr a =
      honestInputY p seed [] Y_pub Y_exp wctr a ∧
    combineY Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) a = combineY Y_pub Y_exp a := by
  cases a with
  | msgDigest => exact absurd rfl hdom.2
  | params => simp [honestInputY, combineY, isSecAdrs]
  | wotsPrf _ _ _ => simp [isExposedAdrs] at hexp
  | forsPrf _ _ => simp [isExposedAdrs] at hexp
  | tree _ _ _ _ => simp [honestInputY, honestPayloadY, combineY, isSecAdrs]
  | wotsDigest _ _ => simp [honestInputY, honestPayloadY, combineY, isSecAdrs]
  | forsTree g lv m =>
    cases lv with
    | zero =>
      simp only [isExposedAdrs] at hexp
      have hsec : isExposedSec p Y_pub Ds (.forsPrf g m) = true := hexp
      simp [honestInputY, honestPayloadY, truncY, mergeSec, hsec, combineY, isSecAdrs]
    | succ lv =>
      simp [honestInputY, honestPayloadY, combineY, isSecAdrs]
  | wotsPk j g =>
    simp only [isExposedAdrs] at hexp
    obtain ⟨hj, hg⟩ := hdom.1
    obtain ⟨-, hsome⟩ := hpub j hj g hg
    cases hdig : digits p (Y_pub (.wotsDigest j g)).toList with
    | none => simp [hdig] at hsome
    | some cs =>
      have hw2 : 2 ≤ p.w := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hv.lgw_pos
        simpa [Params.w] using this
      have hlen_cs : cs.length = p.l := digits_length hdig
      refine ⟨?_, by simp [combineY, isSecAdrs]⟩
      simp only [honestInputY, honestPayloadY]
      congr 1; congr 1
      refine List.map_congr_left fun i hi => ?_
      have hi_lt : i < p.l := List.mem_range.mp hi
      have hget : cs[i]? = some (cs[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
      have hci_lt : cs[i]'(by omega) < p.w := digits_lt hdig _ (List.getElem_mem _)
      have hgetD : (wotsDigitsY p Y_pub j g).getD i p.w = cs[i]'(by omega) := wotsDigitsY_getD_eq hdig hget
      have hp_eq : p.w - 1 = (p.w - 2) + 1 := by omega
      rw [hp_eq]
      have hsec : isExposedSec p Y_pub Ds (.wotsHash j g i (p.w - 2)) = true := by
        simp only [isExposedSec, hexp, hgetD, Bool.true_and, decide_eq_true_eq]
        omega
      simp [chainY, truncY, mergeSec, hsec]
  | wotsHash j g i pos =>
    simp only [isExposedAdrs, Bool.and_eq_true, decide_eq_true_eq] at hexp
    obtain ⟨hused, hle⟩ := hexp
    have hout : isExposedSec p Y_pub Ds (.wotsHash j g i pos) = true := by
      simp only [isExposedSec, hused, Bool.true_and, decide_eq_true_eq]; omega
    refine ⟨?_, by simp [combineY, isSecAdrs, mergeSec, hout]⟩
    cases pos with
    | zero =>
      have h0 : (wotsDigitsY p Y_pub j g).getD i p.w = 0 := by omega
      have hsec : isExposedSec p Y_pub Ds (.wotsPrf j g i) = true := by
        unfold isExposedSec; dsimp only; rw [h0]; simp [hused]
      simp [honestInputY, honestPayloadY, chainY, truncY, mergeSec, hsec]
    | succ r =>
      have hsec : isExposedSec p Y_pub Ds (.wotsHash j g i r) = true := by
        unfold isExposedSec
        simp only [hused, Bool.true_and, decide_eq_true_eq]
        omega
      simp [honestInputY, honestPayloadY, chainY, truncY, mergeSec, hsec]

/-- **Per-query hidden-secret hitting bound**: for any fixed query `u : Bytes` and fixed
`(Y_pub, Ds, Y_exp)`, the probability over `(skSeed, Y_hid)` that `u` equals some unexposed
`honestInputY` is at most `2^(−128)`. -/
theorem prob_hidden_hit_le {p : Params} (hv : p.Valid) (seed : Bytes)
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (Ds : List (Vector UInt8 32)) (u : Bytes) :
    prob (.bind unifSecret fun skSeed =>
          .bind (sampleMap ((secDomainAdrs p).filter fun a => !isExposedSec p Y_pub Ds a)) fun Y_hid =>
          .pure (skSeed, Y_hid))
      (fun p0 =>
        ∃ a, IsKeyDomain p a ∧ isExposedAdrs p Y_pub Ds a = false ∧
          u = honestInputY p seed p0.1 Y_pub (mergeSec p Y_pub Ds Y_exp p0.2) wctr a)
      ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) := by
  let hidList := (secDomainAdrs p).filter fun a => !isExposedSec p Y_pub Ds a
  have hnd : hidList.Nodup := (secDomainAdrs_nodup p).filter _
  by_cases hex : ∃ a payload, IsKeyDomain p a ∧ isExposedAdrs p Y_pub Ds a = false ∧
      u = tweakInput (boundSeedY Y_pub) a payload
  · obtain ⟨a, payload, hdom, hnotexp, hu⟩ := hex
    have ha_ne9 : a ≠ .params := fun e => by subst e; simp [isExposedAdrs] at hnotexp
    have heq_ev : ∀ skSeed Y_hid,
        (∃ a', IsKeyDomain p a' ∧ isExposedAdrs p Y_pub Ds a' = false ∧
          u = honestInputY p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr a') ↔
        payload = honestPayloadY p skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr a := by
      intro skSeed Y_hid
      constructor
      · rintro ⟨a', hdom', hnotexp', hu'⟩
        have ha'_ne9 : a' ≠ .params := fun e => by subst e; simp [isExposedAdrs] at hnotexp'
        rw [honestInputY_of_ne_params ha'_ne9] at hu'
        have h1 := tweakInput_inDomain_inj hv hdom.1 hdom'.1 (hu.symm.trans hu')
        rcases h1 with ⟨rfl, hpl⟩
        exact hpl
      · intro hpl
        exact ⟨a, hdom, hnotexp, by rw [hu, honestInputY_of_ne_params ha_ne9, hpl]⟩
    have hprob_eq : prob (.bind unifSecret fun skSeed =>
          .bind (sampleMap hidList) fun Y_hid => .pure (skSeed, Y_hid))
        (fun p0 => ∃ a', IsKeyDomain p a' ∧ isExposedAdrs p Y_pub Ds a' = false ∧
          u = honestInputY p seed p0.1 Y_pub (mergeSec p Y_pub Ds Y_exp p0.2) wctr a') =
        prob (.bind unifSecret fun skSeed =>
          .bind (sampleMap hidList) fun Y_hid => .pure (skSeed, Y_hid))
        (fun p0 => payload = honestPayloadY p p0.1 Y_pub (mergeSec p Y_pub Ds Y_exp p0.2) wctr a) :=
      prob_congr _ fun p0 => heq_ev p0.1 p0.2
    rw [hprob_eq]
    have hby_sk : (∀ skSeed Y_hid,
        (payload = honestPayloadY p skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr a) →
        skSeed = payload) →
        prob (.bind unifSecret fun skSeed => .bind (sampleMap hidList) fun Y_hid => .pure (skSeed, Y_hid))
          (fun p0 => payload = honestPayloadY p p0.1 Y_pub (mergeSec p Y_pub Ds Y_exp p0.2) wctr a) ≤
          ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) := fun himp => by
      have h1 : prob (.bind unifSecret fun skSeed => .bind (sampleMap hidList) fun Y_hid => .pure (skSeed, Y_hid))
            (fun p0 => payload = honestPayloadY p p0.1 Y_pub (mergeSec p Y_pub Ds Y_exp p0.2) wctr a) ≤
          prob (.bind unifSecret fun skSeed => .bind (sampleMap hidList) fun Y_hid => .pure (skSeed, Y_hid))
            (fun p0 => p0.1 = payload) := prob_mono _ fun p0 h => himp p0.1 p0.2 h
      have h2 : prob (.bind unifSecret fun skSeed => .bind (sampleMap hidList) fun Y_hid => .pure (skSeed, Y_hid))
            (fun p0 => p0.1 = payload) = prob unifSecret (fun s => s = payload) := by
        rw [prob_bind]
        unfold prob
        refine expect_congr unifSecret fun s => ?_
        rw [expect_bind]
        dsimp only
        have hinner : (fun Y_hid : Adrs → Vector UInt8 32 =>
            expect (.pure (s, Y_hid)) fun a => @ite NNQ (a.1 = payload) (Classical.propDecidable _) 1 0) =
            fun _ => @ite NNQ (s = payload) (Classical.propDecidable _) 1 0 := rfl
        rw [hinner]
        exact expect_const (sampleMap hidList) _
      rw [h2] at h1
      exact le_trans h1 (prob_unifSecret_eq_le payload)
    have hby_hid : ∀ (b : Adrs) (target : Bytes), b ∈ hidList →
        (∀ skSeed Y_hid,
          (payload = honestPayloadY p skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr a) →
          (Y_hid b).toList.take 16 = target) →
        prob (.bind unifSecret fun skSeed => .bind (sampleMap hidList) fun Y_hid => .pure (skSeed, Y_hid))
          (fun p0 => payload = honestPayloadY p p0.1 Y_pub (mergeSec p Y_pub Ds Y_exp p0.2) wctr a) ≤
          ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) := fun b target hb himp => by
      have h1 : prob (.bind unifSecret fun skSeed => .bind (sampleMap hidList) fun Y_hid => .pure (skSeed, Y_hid))
            (fun p0 => payload = honestPayloadY p p0.1 Y_pub (mergeSec p Y_pub Ds Y_exp p0.2) wctr a) ≤
          prob (.bind unifSecret fun skSeed => .bind (sampleMap hidList) fun Y_hid => .pure (skSeed, Y_hid))
            (fun p0 => (p0.2 b).toList.take 16 = target) := prob_mono _ fun p0 h => himp p0.1 p0.2 h
      have h2 : prob (.bind unifSecret fun skSeed => .bind (sampleMap hidList) fun Y_hid => .pure (skSeed, Y_hid))
            (fun p0 => (p0.2 b).toList.take 16 = target) =
          prob (sampleMap hidList) (fun Y_hid => (Y_hid b).toList.take 16 = target) := by
        rw [prob_bind]
        have hinner : ∀ skSeed : Bytes,
            prob (.bind (sampleMap hidList) fun Y_hid => .pure (skSeed, Y_hid))
              (fun p0 => (p0.2 b).toList.take 16 = target) =
            prob (sampleMap hidList) (fun Y_hid => (Y_hid b).toList.take 16 = target) :=
          fun _ => prob_bind_pure ..
        rw [expect_congr unifSecret hinner, expect_const]
      rw [h2] at h1
      exact le_trans h1 (sampleMap_eval_take16_le hnd hb target)
    cases a with
    | msgDigest => exact absurd rfl hdom.2
    | params => exact absurd rfl ha_ne9
    | tree _ _ _ _ => simp [isExposedAdrs] at hnotexp
    | wotsDigest _ _ => simp [isExposedAdrs] at hnotexp
    | wotsPrf j g i => exact hby_sk fun _ _ h => h.symm
    | forsPrf g m => exact hby_sk fun _ _ h => h.symm
    | forsTree g lv m =>
      cases lv with
      | succ _ => simp [isExposedAdrs] at hnotexp
      | zero =>
        simp only [isExposedAdrs] at hnotexp
        have hsec : isExposedSec p Y_pub Ds (.forsPrf g m) = false := hnotexp
        have hmem : .forsPrf g m ∈ hidList := by
          rw [List.mem_filter, mem_secDomainAdrs]
          refine ⟨⟨⟨hdom.1.1, by simpa [shift] using hdom.1.2.2⟩, trivial⟩, by simp [hsec]⟩
        refine hby_hid (.forsPrf g m) payload hmem fun _ _ h => ?_
        simpa [honestPayloadY, truncY, mergeSec, hsec] using h.symm
    | wotsHash j g i pos =>
      obtain ⟨hj, hg, hi, hpos⟩ := hdom.1
      cases pos with
      | zero =>
        have hsec : isExposedSec p Y_pub Ds (.wotsPrf j g i) = false := by
          simp only [isExposedAdrs, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.le_zero] at hnotexp
          simp only [isExposedSec, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          exact hnotexp
        have hmem : .wotsPrf j g i ∈ hidList := by
          rw [List.mem_filter, mem_secDomainAdrs]
          exact ⟨⟨⟨hj, hg, hi⟩, trivial⟩, by simp [hsec]⟩
        refine hby_hid (.wotsPrf j g i) payload hmem fun _ _ h => ?_
        simpa [honestPayloadY, chainY, truncY, mergeSec, hsec] using h.symm
      | succ r =>
        have hsec : isExposedSec p Y_pub Ds (.wotsHash j g i r) = false := by
          simp only [isExposedAdrs] at hnotexp
          exact hnotexp
        have hmem : .wotsHash j g i r ∈ hidList := by
          rw [List.mem_filter, mem_secDomainAdrs]
          exact ⟨⟨⟨hj, hg, hi, by omega⟩, trivial⟩, by simp [hsec]⟩
        refine hby_hid (.wotsHash j g i r) payload hmem fun _ _ h => ?_
        simpa [honestPayloadY, chainY, truncY, mergeSec, hsec] using h.symm
    | wotsPk j g =>
      simp only [isExposedAdrs] at hnotexp
      obtain ⟨hj, hg⟩ := hdom.1
      have hl_pos : 0 < p.l := by
        have h1 := hv.l_lgw_ge; have h2 := hv.lgw_le
        by_cases h0 : p.l = 0
        · rw [h0, Nat.zero_mul] at h1; omega
        · omega
      have hw2 : 2 ≤ p.w := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hv.lgw_pos
        simpa [Params.w] using this
      have hsec : isExposedSec p Y_pub Ds (.wotsHash j g 0 (p.w - 2)) = false := by
        simp [isExposedSec, hnotexp]
      have hmem : .wotsHash j g 0 (p.w - 2) ∈ hidList := by
        rw [List.mem_filter, mem_secDomainAdrs]
        exact ⟨⟨⟨hj, hg, hl_pos, by omega⟩, trivial⟩, by simp [hsec]⟩
      refine hby_hid (.wotsHash j g 0 (p.w - 2)) (payload.take 16) hmem fun _ Y_hid h => ?_
      have hl_cons : List.range p.l = 0 :: (List.range' 1 (p.l - 1)) := by
        cases hl : p.l with
        | zero => omega
        | succ m =>
          rw [List.range_eq_range', List.range'_succ]
          simp
      have htake16 : ((List.range p.l).map fun i =>
            chainY (mergeSec p Y_pub Ds Y_exp Y_hid) j g i (p.w - 1)).flatten.take 16 =
          chainY (mergeSec p Y_pub Ds Y_exp Y_hid) j g 0 (p.w - 1) := by
        rw [hl_cons, List.map_cons, List.flatten_cons, List.take_left' (chainY_length ..)]
      have h1 := congrArg (List.take 16) h
      simp only [honestPayloadY] at h1
      rw [htake16, show p.w - 1 = (p.w - 2) + 1 by omega] at h1
      simpa [chainY, truncY, mergeSec, hsec] using h1.symm
  · have hzero : prob (.bind unifSecret fun skSeed =>
          .bind (sampleMap hidList) fun Y_hid => .pure (skSeed, Y_hid))
        (fun p0 => ∃ a, IsKeyDomain p a ∧ isExposedAdrs p Y_pub Ds a = false ∧
          u = honestInputY p seed p0.1 Y_pub (mergeSec p Y_pub Ds Y_exp p0.2) wctr a) = 0 :=
      prob_eq_zero _ fun p0 ⟨a, hdom, hnotexp, hu⟩ => by
        have ha_ne9 : a ≠ .params := fun e => by subst e; simp [isExposedAdrs] at hnotexp
        rw [honestInputY_of_ne_params ha_ne9] at hu
        exact hex ⟨a, _, hdom, hnotexp, hu⟩
    rw [hzero]
    exact zero_le _

/-! ## Connecting `WotsPreimage` and `ForsPreimage` to unexposed `honestInputY` hits -/

/-- `WotsPreimage` under `mkHashModel` against a transcript `qs` whose digests match `Ds` implies
an unexposed `honestInputY` hit in `log`. -/
theorem wotsPreimage_implies_hidden {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16)
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    {signed tbl : List (Bytes × Vector UInt8 32)}
    {qs : List SignRecord} {Ds : List (Vector UInt8 32)}
    (hlen : qs.length = Ds.length)
    (hdigs : ∀ s < qs.length, ∀ e d, qs[s]? = some e → Ds[s]? = some d →
      @SignRecord.digest (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) p seed skSeed e = d.toList)
    {log : List Bytes}
    (hw : @WotsPreimage (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) p seed skSeed wctr qs log) :
    ∃ u ∈ log, ∃ a, IsKeyDomain p a ∧ isExposedAdrs p Y_pub Ds a = false ∧
      u = honestInputY p seed skSeed Y_pub Y_sec wctr a := by
  letI : HashModel := Hmod p seed skSeed Y_pub Y_sec wctr signed tbl
  have hbs : boundSeed p seed = boundSeedY Y_pub := boundSeed_mkHashModel hv hseed
  obtain ⟨j, g, t, c, hj, hg, ht, hcw, hbelow, hmem⟩ := hw
  rw [hbs] at hbelow hmem
  have hdom : IsKeyDomain p (.wotsHash j g t c) := ⟨⟨hj, hg, ht, hcw⟩, fun h => by cases h⟩
  have hu_eq : tweakInput (boundSeedY Y_pub) (.wotsHash j g t c)
        (chain (boundSeedY Y_pub) j g t (wotsSecret (boundSeedY Y_pub) skSeed j g t) 0 c).val =
      honestInputY p seed skSeed Y_pub Y_sec wctr (.wotsHash j g t c) := by
    rw [chain_mkHashModel hv hseed hj hg ht c (by omega)]
    rfl
  refine ⟨_, hmem, .wotsHash j g t c, hdom, ?_, hu_eq⟩
  simp only [isExposedAdrs, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  by_cases hused : wotsUsedInDs p Ds j g = true
  · right
    simp only [wotsUsedInDs, List.any_eq_true, beq_iff_eq] at hused
    obtain ⟨d, hd, hleaf⟩ := hused
    obtain ⟨s, hs, hds⟩ := List.getElem_of_mem hd
    have hs' : s < qs.length := by omega
    have hq_mem : qs[s] ∈ qs := List.getElem_mem hs'
    have hd_eq := hdigs s hs' qs[s] d (List.getElem?_eq_getElem hs') (by rw [List.getElem?_eq_getElem hs, hds])
    have hused_qs : WotsKeyUsed p seed skSeed qs j g :=
      ⟨qs[s], hq_mem, by unfold WotsKeyUsedBy SignRecord.leaf; rw [hd_eq]; exact hleaf⟩
    have hwd : (hash (wotsDigestInput (boundSeedY Y_pub) j g (honestP p (boundSeedY Y_pub) skSeed j g)
          (wctr j g (honestP p (boundSeedY Y_pub) skSeed j g)))).val = (Y_pub (.wotsDigest j g)).toList := by
      rw [honestP_mkHashModel hv hseed hj hg]
      have hdom5 : IsKeyDomain p (.wotsDigest j g) := ⟨⟨hj, hg⟩, fun h => by cases h⟩
      have h1 := mkHashModel_honestInputY hv hseed skSeed Y_pub Y_sec wctr signed tbl hdom5
      simpa [hash, wotsDigestInput, honestInputY, honestPayloadY, combineY, isSecAdrs] using
        congrArg Vector.toList h1
    cases hdig : digits p (Y_pub (.wotsDigest j g)).toList with
    | none =>
      have hget : (wotsDigitsY p Y_pub j g).getD t p.w = p.w := by simp [wotsDigitsY, hdig]
      rw [hget]; omega
    | some cs =>
      have hlen_cs := digits_length hdig
      have hget_cs : cs[t]? = some (cs[t]'(by omega)) := List.getElem?_eq_getElem (by omega)
      have hgetD := wotsDigitsY_getD_eq hdig hget_cs
      have hclt := hbelow cs hused_qs (by rw [hwd]; exact hdig) (cs[t]'(by omega)) hget_cs
      rw [hgetD]; omega
  · left
    cases hb : wotsUsedInDs p Ds j g
    · rfl
    · exact absurd hb hused

/-- `ForsPreimage` under `mkHashModel` against a transcript `qs` whose digests match `Ds` implies
an unexposed `honestInputY` hit in `log`. -/
theorem forsPreimage_implies_hidden {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16)
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    {signed tbl : List (Bytes × Vector UInt8 32)}
    {qs : List SignRecord} {Ds : List (Vector UInt8 32)}
    (hlen : qs.length = Ds.length)
    (hdigs : ∀ s < qs.length, ∀ e d, qs[s]? = some e → Ds[s]? = some d →
      @SignRecord.digest (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) p seed skSeed e = d.toList)
    {log : List Bytes}
    (hf : @ForsPreimage (Hmod p seed skSeed Y_pub Y_sec wctr signed tbl) p seed skSeed qs log) :
    ∃ u ∈ log, ∃ a, IsKeyDomain p a ∧ isExposedAdrs p Y_pub Ds a = false ∧
      u = honestInputY p seed skSeed Y_pub Y_sec wctr a := by
  letI : HashModel := Hmod p seed skSeed Y_pub Y_sec wctr signed tbl
  have hbs : boundSeed p seed = boundSeedY Y_pub := boundSeed_mkHashModel hv hseed
  obtain ⟨idx, i, x, hidx, hi, hx, hnotopen, hmem⟩ := hf
  rw [hbs] at hmem
  have hm_lt : i * 2 ^ p.a + x < p.k * 2 ^ p.a := by
    have hmul : (i + 1) * 2 ^ p.a ≤ p.k * 2 ^ p.a := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have hdom : IsKeyDomain p (.forsTree idx 0 (i * 2 ^ p.a + x)) :=
    ⟨⟨hidx, Nat.zero_le _, by simpa [shift] using hm_lt⟩, fun h => by cases h⟩
  have hu_eq : tweakInput (boundSeedY Y_pub) (.forsTree idx 0 (i * 2 ^ p.a + x))
        (forsSecret (boundSeedY Y_pub) skSeed idx (i * 2 ^ p.a + x)) =
      honestInputY p seed skSeed Y_pub Y_sec wctr (.forsTree idx 0 (i * 2 ^ p.a + x)) := by
    rw [forsSecret_mkHashModel hv hseed hidx hm_lt]
    rfl
  refine ⟨_, hmem, .forsTree idx 0 (i * 2 ^ p.a + x), hdom, ?_, hu_eq⟩
  have hdiv : (i * 2 ^ p.a + x) / 2 ^ p.a = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos p.a), Nat.div_eq_of_lt hx, Nat.zero_add]
  have hmod : (i * 2 ^ p.a + x) % 2 ^ p.a = x := Nat.mul_add_mod_of_lt hx
  simp only [isExposedAdrs, hdiv, hmod]
  cases hop : forsOpenedInDs p Ds idx i x with
  | false => rfl
  | true =>
    exfalso
    simp only [forsOpenedInDs, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hop
    obtain ⟨d, hd, hl, hf_i⟩ := hop
    obtain ⟨s, hs, hds⟩ := List.getElem_of_mem hd
    have hs' : s < qs.length := by omega
    have hd_eq := hdigs s hs' qs[s] d (List.getElem?_eq_getElem hs') (by rw [List.getElem?_eq_getElem hs, hds])
    exact hnotopen ⟨qs[s], List.getElem_mem hs', by unfold SignRecord.leaf; rw [hd_eq]; exact hl,
      by rw [hd_eq]; exact hf_i⟩

end Security
end BSlhDsa128
