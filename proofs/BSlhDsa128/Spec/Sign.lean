import BSlhDsa128.Spec.Verify

/-! # A model signer (SPEC "Signing")

The signer's computations, generic in the hash interpretation. The randomizer `R`, the message counter
`ctr` and the WOTS+C counter function `wctr` (layer, key, signed value ↦ counter) are inputs: the grinding
loops of SPEC "Signing" are not modelled, and the completeness theorem assumes that they succeeded. -/

namespace BSlhDsa128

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

/-- The root of tree `tr` of layer `j`, of height `hj` with `qj` quaternary levels. -/
def treeRoot (p : Params) (seed skSeed : Bytes) (j tr hj qj : Nat) : Bytes :=
  (treeNode seed (treeAdrs j tr) (wotsLeaf p seed skSeed j tr hj) (sched hj qj).reverse 0).val

/-- The two children of the root of tree `tr` of layer `j` (a layer below the top), left then right. -/
def treeTop (p : Params) (seed skSeed : Bytes) (j tr hj qj : Nat) : Bytes :=
  (treeNode seed (treeAdrs j tr) (wotsLeaf p seed skSeed j tr hj) (sched (hj - 1) qj).reverse 0).val ++
    (treeNode seed (treeAdrs j tr) (wotsLeaf p seed skSeed j tr hj) (sched (hj - 1) qj).reverse 1).val

/-- `PK.root`: the root of the single tree of the top layer, computed with `PK.seed′ = boundSeed p seed`. -/
def pkRoot (p : Params) (seed skSeed : Bytes) : Bytes :=
  let seed' := boundSeed p seed
  let t := p.trees.getLast?.getD (0, 0)
  treeRoot p seed' skSeed (p.d - 1) 0 t.1 t.2

/-- The secret value of FORS leaf `m` (`m = i·2^a + x` for leaf `x` of tree `i`) of instance `g0`. -/
def forsSecret (seed skSeed : Bytes) (g0 m : Nat) : Bytes := (th seed (.forsPrf g0 m) skSeed).val

/-- FORS leaf `m` of instance `g0`. -/
def forsLeaf (seed skSeed : Bytes) (g0 m : Nat) : Traced Bytes := th seed (forsAdrs g0 0 m) (forsSecret seed skSeed g0 m)

/-- The two children of the root of FORS tree `i` of instance `g0`, left then right. -/
def forsTop (p : Params) (seed skSeed : Bytes) (g0 i : Nat) : Bytes :=
  (treeNode seed (forsAdrs g0) (forsLeaf seed skSeed g0) (sched (p.a - 1) p.fq).reverse (2 * i)).val ++
    (treeNode seed (forsAdrs g0) (forsLeaf seed skSeed g0) (sched (p.a - 1) p.fq).reverse (2 * i + 1)).val

/-- `P_0` of FORS instance `g0`: the children of the roots of its `k` trees. -/
def forsMsg (p : Params) (seed skSeed : Bytes) (g0 : Nat) : Bytes :=
  ((List.range p.k).map (forsTop p seed skSeed g0)).flatten

/-- The FORS signature parts of trees `i, …, i + n − 1` of instance `g0` for the digest `dg`. -/
def signFors (p : Params) (seed skSeed : Bytes) (g0 : Nat) (dg : Bytes) : Nat → Nat → List ForsPart
  | _, 0 => []
  | i, n + 1 =>
    let m := i * 2 ^ p.a + forsIndex p dg i
    ⟨forsSecret seed skSeed g0 m, authPath seed (forsAdrs g0) (forsLeaf seed skSeed g0) (sched p.a p.fq) [] m⟩ ::
      signFors p seed skSeed g0 dg (i + 1) n

/-- The hypertree layers `j, j+1, …` with trees `ts`, signing `P` at layer `j`; `idx` is the hypertree
leaf index and `s = s_j`. The value signed at the next layer is the pair of children of the root. -/
def signLayers (p : Params) (seed skSeed : Bytes) (wctr : Nat → Nat → Bytes → Bytes) (idx : Nat) :
    Nat → Nat → List (Nat × Nat) → Bytes → List LayerPart
  | _, _, [], _ => []
  | j, s, (hj, qj) :: ts, P =>
    let g := idx / 2 ^ s
    let tr := g / 2 ^ hj
    let c := wctr j g P
    let cs := (digits p (hash (wotsDigestInput seed j g P c)).val).getD []
    ⟨c, wotsSigValues seed skSeed j g cs 0,
      authPath seed (treeAdrs j tr) (wotsLeaf p seed skSeed j tr hj) (sched hj qj) [] (g % 2 ^ hj)⟩ ::
      match ts with
      | [] => []
      | _ :: _ => signLayers p seed skSeed wctr idx (j + 1) (s + hj) ts (treeTop p seed skSeed j tr hj qj)

/-- The signature fields for `msg` under `ctx` with randomizer `R` and message counter `ctr`, for the key
`(SK.seed, PK.seed)`, using the bound seed `PK.seed′ = boundSeed p seed`. -/
def sign (p : Params) (seed skSeed R ctr : Bytes) (wctr : Nat → Nat → Bytes → Bytes) (ctx msg : Bytes) :
    SigParts :=
  let seed' := boundSeed p seed
  let dg := (hash (msgInput seed' (pkRoot p seed skSeed) R ctx msg ctr)).val
  let idx := leafIndex p dg
  { r := R
    ctr := ctr
    fors := signFors p seed' skSeed idx dg 0 p.k
    layers := signLayers p seed' skSeed wctr idx 0 0 p.trees (forsMsg p seed' skSeed idx) }

end BSlhDsa128
