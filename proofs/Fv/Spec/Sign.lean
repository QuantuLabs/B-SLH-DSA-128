import Fv.Spec.Verify

/-! # A model signer (SPEC "Signing")

The signer's computations, generic in the hash interpretation. The randomizer `R` and the counter function
`ctr` (layer, key, signed value ↦ counter) are inputs: the grinding loops of SPEC "Signing" are not
modelled, and the completeness theorem assumes that they succeeded. -/

namespace Fv

variable [HashModel]

/-- The secret start of chain `i` of WOTS key `(j, g)`. -/
def wotsSecret (seed skSeed : Bytes) (j g i : Nat) : Bytes := (th seed (.wotsPrf j g i) skSeed).val

/-- The public key of WOTS key `(j, g)`: the hash of its `l` chain ends. -/
def wotsPublic (p : Params) (seed skSeed : Bytes) (j g : Nat) : Traced Bytes := do
  let ends ← Traced.forList (fun i => chain seed j g i (wotsSecret seed skSeed j g i) 0 (p.w - 1)) (List.range p.l)
  th seed (.wotsPk j g) ends.flatten

/-- The chain values of a WOTS+C signature with digits `cs`, from chain `i` on: chain `i` after `c_i` steps. -/
def wotsSigValues (seed skSeed : Bytes) (j g : Nat) : List Nat → Nat → Bytes
  | [], _ => []
  | c :: cs, i => (chain seed j g i (wotsSecret seed skSeed j g i) 0 c).val ++ wotsSigValues seed skSeed j g cs (i + 1)

/-- Leaf `m` of tree `tr` of layer `j`, of height `hj`: the public key of WOTS key `tr·2^hj + m`. -/
def wotsLeaf (p : Params) (seed skSeed : Bytes) (j tr hj : Nat) (m : Nat) : Traced Bytes :=
  wotsPublic p seed skSeed j (tr * 2 ^ hj + m)

/-- The root of tree `tr` of layer `j`, of height `hj`. -/
def treeRoot (p : Params) (seed skSeed : Bytes) (j tr hj : Nat) : Bytes :=
  (treeNode seed (treeAdrs j tr) (wotsLeaf p seed skSeed j tr hj) (p.treeSchedule hj).reverse 0).val

/-- `PK.root`: the root of the single tree of the top layer. -/
def pkRoot (p : Params) (seed skSeed : Bytes) : Bytes :=
  treeRoot p seed skSeed (p.d - 1) 0 (p.heights.getLast?.getD 0)

/-- The secret value of FORS leaf `m` (`m = i·2^a + x` for leaf `x` of tree `i`) of instance `g0`. -/
def forsSecret (seed skSeed : Bytes) (g0 m : Nat) : Bytes := (th seed (.forsPrf g0 m) skSeed).val

/-- FORS leaf `m` of instance `g0`. -/
def forsLeaf (seed skSeed : Bytes) (g0 m : Nat) : Traced Bytes := th seed (forsAdrs g0 0 m) (forsSecret seed skSeed g0 m)

/-- The root of FORS tree `i` of instance `g0`. -/
def forsRoot (p : Params) (seed skSeed : Bytes) (g0 i : Nat) : Bytes :=
  (treeNode seed (forsAdrs g0) (forsLeaf seed skSeed g0) p.forsSchedule.reverse i).val

/-- The FORS public key of instance `g0`. -/
def forsPublic (p : Params) (seed skSeed : Bytes) (g0 : Nat) : Bytes :=
  (th seed (.forsPk g0) ((List.range p.k).map (forsRoot p seed skSeed g0)).flatten).val

/-- The FORS signature parts of trees `i, …, i + n − 1` of instance `g0` for the digest `dg`. -/
def signFors (p : Params) (seed skSeed : Bytes) (g0 : Nat) (dg : Bytes) : Nat → Nat → List ForsPart
  | _, 0 => []
  | i, n + 1 =>
    let m := i * 2 ^ p.a + forsIndex p dg i
    ⟨forsSecret seed skSeed g0 m, authPath seed (forsAdrs g0) (forsLeaf seed skSeed g0) p.forsSchedule [] m⟩ ::
      signFors p seed skSeed g0 dg (i + 1) n

/-- The hypertree layers `j, j+1, …` of heights `hs`, signing `node` at layer `j`; `idx` is the hypertree
leaf index and `s = s_j`. -/
def signLayers (p : Params) (seed skSeed : Bytes) (ctr : Nat → Nat → Bytes → Bytes) (idx : Nat) :
    Nat → Nat → List Nat → Bytes → List LayerPart
  | _, _, [], _ => []
  | j, s, hj :: hs, node =>
    let g := idx / 2 ^ s
    let tr := g / 2 ^ hj
    let c := ctr j g node
    let cs := (digits p (hash (wotsDigestInput seed j g c node)).val).getD []
    ⟨c, wotsSigValues seed skSeed j g cs 0,
      authPath seed (treeAdrs j tr) (wotsLeaf p seed skSeed j tr hj) (p.treeSchedule hj) [] (g % 2 ^ hj)⟩ ::
      signLayers p seed skSeed ctr idx (j + 1) (s + hj) hs (treeRoot p seed skSeed j tr hj)

/-- The signature fields for `msg` under `ctx` with randomizer `R`, for the key `(SK.seed, PK.seed)`. -/
def sign (p : Params) (seed skSeed R : Bytes) (ctr : Nat → Nat → Bytes → Bytes) (ctx msg : Bytes) : SigParts :=
  let dg := (hash (msgInput seed (pkRoot p seed skSeed) R ctx msg)).val
  let idx := leafIndex p dg
  { r := R
    fors := signFors p seed skSeed idx dg 0 p.k
    layers := signLayers p seed skSeed ctr idx 0 0 p.heights (forsPublic p seed skSeed idx) }

end Fv
