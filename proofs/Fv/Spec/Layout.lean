import Fv.Spec.Params

/-! # Byte layouts

Every byte layout of the scheme, in one module: the 12-byte address of each hash role, the hash inputs
built from it, the HMAC key blocks of the signer, the bit fields of the message digest and the fields of
the signature. -/

namespace Fv

/-- The nine hash roles of SPEC "Hashing", with their address fields. -/
inductive Adrs where
  /-- Type 0: WOTS chain step at position `pos` of chain `chain` of key `key` of layer `layer`. -/
  | wotsHash (layer key chain pos : Nat)
  /-- Type 1: WOTS public key. -/
  | wotsPk (layer key : Nat)
  /-- Type 2: hypertree node `node` at level `level` of tree `tree` of layer `layer`. -/
  | tree (layer tree level node : Nat)
  /-- Type 3: FORS leaf (`level = 0`) or node of FORS instance `key`. -/
  | forsTree (key level node : Nat)
  /-- Type 4: FORS public key. -/
  | forsPk (key : Nat)
  /-- Type 5: WOTS+C digest. -/
  | wotsDigest (layer key : Nat)
  /-- Type 6: message digest. -/
  | msgDigest
  /-- Type 7: WOTS secret (signer). -/
  | wotsPrf (layer key chain : Nat)
  /-- Type 8: FORS secret (signer). -/
  | forsPrf (key node : Nat)
  deriving DecidableEq, Repr

namespace Adrs

/-- `(type, layer, index, byte 7, bytes 8–11)`; fields not listed for a type are zero. -/
def fields : Adrs → Nat × Nat × Nat × Nat × Nat
  | wotsHash j g i pos => (0, j, g, i, pos)
  | wotsPk j g => (1, j, g, 0, 0)
  | tree j t lv m => (2, j, t, lv, m)
  | forsTree g lv m => (3, 0, g, lv, m)
  | forsPk g => (4, 0, g, 0, 0)
  | wotsDigest j g => (5, j, g, 0, 0)
  | msgDigest => (6, 0, 0, 0, 0)
  | wotsPrf j g i => (7, j, g, i, 0)
  | forsPrf g m => (8, 0, g, 0, m)

/-- The type byte. -/
def type (a : Adrs) : Nat := a.fields.1

/-- ADRS, 12 bytes: type (1), layer (1), index (5), byte 7 (1), bytes 8–11 (4). -/
def encode (a : Adrs) : Bytes :=
  match a.fields with
  | (ty, layer, index, b7, b8) => be ty 1 ++ be layer 1 ++ be index 5 ++ be b7 1 ++ be b8 4

/-- Every field fits its bytes. -/
def Fits (a : Adrs) : Prop :=
  match a.fields with
  | (_, layer, index, b7, b8) => layer < 2 ^ 8 ∧ index < 2 ^ 40 ∧ b7 < 2 ^ 8 ∧ b8 < 2 ^ 32

/-- The addresses that parameters `p` can use (SPEC "Hashing", with `s_j = h_0 + … + h_{j−1}`):
key indices `g_j < 2^(h − s_j)`, chains `< l`, chain positions `< w − 1`, tree levels `1 … h_j/bx`,
FORS levels `0 … a/bf`, and node indices below the number of nodes of their level. -/
def InDomain (p : Params) : Adrs → Prop
  | wotsHash j g i pos => j < p.d ∧ g < 2 ^ (p.h - (p.heights.take j).sum) ∧ i < p.l ∧ pos < p.w - 1
  | wotsPk j g => j < p.d ∧ g < 2 ^ (p.h - (p.heights.take j).sum)
  | tree j t lv m => j < p.d ∧ t < 2 ^ (p.h - (p.heights.take (j + 1)).sum) ∧ 1 ≤ lv ∧
      lv ≤ p.heights[j]! / p.bx ∧ m < 2 ^ (p.heights[j]! - p.bx * lv)
  | forsTree g lv m => g < 2 ^ p.h ∧ lv ≤ p.a / p.bf ∧ m < p.k * 2 ^ (p.a - p.bf * lv)
  | forsPk g => g < 2 ^ p.h
  | wotsDigest j g => j < p.d ∧ g < 2 ^ (p.h - (p.heights.take j).sum)
  | msgDigest => True
  | wotsPrf j g i => j < p.d ∧ g < 2 ^ (p.h - (p.heights.take j).sum) ∧ i < p.l
  | forsPrf g m => g < 2 ^ p.h ∧ m < p.k * 2 ^ p.a

end Adrs

/-- The first 64-byte block of an HMAC-SHA-256 computation with a 16-byte key: the key padded with zero
bytes, each byte XORed with `pad` (0x36 for the inner hash, 0x5c for the outer hash). -/
def hmacBlock (pad : UInt8) (key : Bytes) : Bytes :=
  (key ++ List.replicate (64 - key.length) 0).map (· ^^^ pad)

/-- A hash input of the scheme: `PK.seed ∥ ADRS ∥ payload`. -/
def tweakInput (seed : Bytes) (a : Adrs) (payload : Bytes) : Bytes := seed ++ a.encode ++ payload

/-- Message digest input: `PK.seed ∥ ADRS(6) ∥ R ∥ PK.root ∥ 0x00 ∥ len(ctx) ∥ ctx ∥ M`. -/
def msgInput (seed root r ctx msg : Bytes) : Bytes :=
  tweakInput seed .msgDigest (r ++ root ++ [0, UInt8.ofNat ctx.length] ++ ctx ++ msg)

/-- WOTS+C digest input of key `(j, g)`: `PK.seed ∥ ADRS(5) ∥ counter ∥ value`. -/
def wotsDigestInput (seed : Bytes) (j g : Nat) (ctr node : Bytes) : Bytes :=
  tweakInput seed (.wotsDigest j g) (ctr ++ node)

/-- `x_i`, the `a`-bit index of FORS tree `i`, read from bit `i·a` of the digest. -/
def forsIndex (p : Params) (dg : Bytes) (i : Nat) : Nat := bitsAt dg (i * p.a) p.a

/-- `idx`, the `h`-bit hypertree leaf index read after the FORS indices. -/
def leafIndex (p : Params) (dg : Bytes) : Nat := bitsAt dg (p.k * p.a) p.h

/-- The `z` bits after `idx` are all zero. -/
def zeroOK (p : Params) (dg : Bytes) : Bool := bitsAt dg (p.k * p.a + p.h) p.z == 0

/-- One FORS tree of the signature: the secret value and the authentication path. -/
structure ForsPart where
  sk : Bytes
  path : Bytes
  deriving Repr, DecidableEq

/-- One hypertree layer of the signature: counter, chain values and authentication path. -/
structure LayerPart where
  ctr : Bytes
  chains : Bytes
  path : Bytes
  deriving Repr, DecidableEq

/-- The fields of a signature (SPEC "Signature"). -/
structure SigParts where
  r : Bytes
  fors : List ForsPart
  layers : List LayerPart
  deriving Repr, DecidableEq

namespace SigParts

/-- The signature bytes: the fields in order. -/
def bytes (s : SigParts) : Bytes :=
  s.r ++ (s.fors.map fun f => f.sk ++ f.path).flatten ++
    (s.layers.map fun L => L.ctr ++ L.chains ++ L.path).flatten

/-- The fields have the lengths that parameters `p` give them. -/
def WellFormed (p : Params) (s : SigParts) : Prop :=
  s.r.length = 16 ∧ s.fors.length = p.k ∧
  (∀ f ∈ s.fors, f.sk.length = 16 ∧ f.path.length = pathLen p.forsSchedule) ∧
  s.layers.length = p.d ∧
  ∀ j (hj : j < s.layers.length), (s.layers[j].ctr.length = 4 ∧ s.layers[j].chains.length = 16 * p.l ∧
    s.layers[j].path.length = pathLen (p.treeSchedule p.heights[j]!))

end SigParts

/-- The FORS trees of the signature, `n` of them, each `pl` bytes of path. -/
def parseFors (pl : Nat) : Nat → Bytes → List ForsPart
  | 0, _ => []
  | n + 1, x => ⟨x.take 16, slice x 16 pl⟩ :: parseFors pl n (x.drop (16 + pl))

/-- The hypertree layers of the signature, one per height. -/
def parseLayers (p : Params) : List Nat → Bytes → List LayerPart
  | [], _ => []
  | hj :: hs, x =>
    ⟨x.take 4, slice x 4 (16 * p.l), slice x (4 + 16 * p.l) (pathLen (p.treeSchedule hj))⟩ ::
      parseLayers p hs (x.drop (p.layerPartLen hj))

/-- Splits a signature into its fields (SPEC "Signature"). -/
def parse (p : Params) (sig : Bytes) : SigParts :=
  { r := sig.take 16
    fors := parseFors (pathLen p.forsSchedule) p.k (sig.drop 16)
    layers := parseLayers p p.heights (sig.drop (16 + p.k * p.forsPartLen)) }

end Fv
