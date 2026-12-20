import Aeneas
import BSlhDsa128.Sha256
import BSlhDsa128.Security.HmacRandomiser
import BSlhDsa128.Extracted.Funs
import BSlhDsa128.Extracted.Sign.Types

/-! # External functions for the extracted signer (`sign/src`)

Provides the external definitions required by `BSlhDsa128/Extracted/Sign/Funs.lean`:

1. **Direct links to the extracted verifier (`BSlhDsa128/Extracted/Funs.lean`)**:
   `b_slh_dsa_128.verify`, `b_slh_dsa_128.hash.{N, PREFIX, WOTS_HASH, WOTS_DIGEST, WOTS_PRF,
   FORS_PRF, set_adrs, set_b7, set_b8}` invoke the already-extracted and verified verifier items
   with zero extra abstraction.
2. **Parameterized environment (`SignEnv`)**:
   `getrandom.getrandom` and `Signer.signature` are class parameters rather than fixed assumptions,
   so every theorem on `Signer.sign` quantifies universally over every random-source behaviour and
   every (even arbitrarily faulty) `Signer::signature` implementation.
3. **Pure Rust standard-library / `zeroize` models**:
   `core.array.Array.map`, `core.mem.take`, `core.slice.Slice.last`, `core.slice.Slice.rotate_right`,
   `alloc.vec.Vec.Insts.CoreDefaultDefault.default`, and transparent functional wrappers for
   `zeroize::Zeroize` / `zeroize::Zeroizing` (memory erasure on drop is trusted).
4. **SHA-256 compression, big-endian word serialization, and HMAC-SHA-256 (`lanes.rs`)**:
   `lanes.compress` and `lanes.compress4` (wrapping `sha2::compress256` and AArch64 NEON SHA-2
   intrinsics), `lanes.digest`, `lanes.put_value`, and `lanes.hmac` (which use `Iterator::zip`,
   outside Aeneas's Lean stdlib) are modeled against `BSlhDsa128.Sha256` and `BSlhDsa128.HashModel`.
   That the Rust/SIMD implementations agree with these models is trusted, not proved. -/

open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.concreteInstances false

namespace b_slh_dsa_128_sign

/-- Environment parameters for `Signer.sign`: the OS random source `getrandom::getrandom` and the
unextracted parallel/early-return core `Signer::signature`. The class imposes no laws on either
operation; individual theorems state any required normal-return assumptions. -/
class SignEnv where
  getrandom : Slice Std.U8 →
    Result ((core.result.Result Unit getrandom.error.Error) × (Slice Std.U8))
  signature : Signer → Slice Std.U8 → Slice Std.U8 → Array Std.U8 16#usize →
    Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) SignError)

/-- Exact field-by-field isomorphism from the signer crate's view of `b_slh_dsa_128::Params` to
the extracted verifier's `b_slh_dsa_128.Params`. -/
def toVerifyParams (p : b_slh_dsa_128.Params) : _root_.b_slh_dsa_128.Params :=
  { layers := p.layers
    tree_heights := p.tree_heights
    tree_quat := p.tree_quat
    fors_trees := p.fors_trees
    fors_height := p.fors_height
    fors_quat := p.fors_quat
    zero_bits := p.zero_bits
    wots_bits := p.wots_bits
    wots_chains := p.wots_chains
    wots_steps := p.wots_steps }

/-- Convert a Lean `UInt32` to an Aeneas `Std.U32`. -/
def ui32ToU32 (x : UInt32) : Std.U32 := ⟨x.toBitVec⟩

/-- Convert an Aeneas `Std.U32` to a Lean `UInt32`. -/
def u32ToUi32 (x : Std.U32) : UInt32 := UInt32.ofBitVec x.bv

/-- Convert an 8-word Aeneas `Array Std.U32 8#usize` to a Lean `Array UInt32`. -/
def wordsToState (h : Array Std.U32 8#usize) : _root_.Array UInt32 :=
  (h.val.map u32ToUi32).toArray

/-- Convert an 8-word Lean `Array UInt32` to an Aeneas `Array Std.U32 8#usize`. -/
def stateToWords (st : _root_.Array UInt32) : Array Std.U32 8#usize :=
  Array.from ((List.range 8).map fun i => ui32ToU32 st[i]!) (by simp)

/-! ### Pure Rust standard-library functions -/

def mapListM {T F U : Type _} (inst : core.ops.function.FnMut F T U) :
    (xs : List T) → F → Result ({ ys : List U // ys.length = xs.length } × F)
  | [], f => .ok (⟨[], rfl⟩, f)
  | x :: xs, f => do
    let p1 ← inst.call_mut f x
    let p2 ← mapListM inst xs p1.2
    .ok (⟨p1.1 :: p2.1.val, by simp only [List.length_cons]; exact congrArg Nat.succ p2.1.property⟩, p2.2)

/-- Model of `[T; N]::map`. -/
def core.array.Array.map {T : Type _} {F : Type _} {U : Type _} {N : Std.Usize}
    (opsfunctionFnMutFTupleTUInst : core.ops.function.FnMut F T U)
    (a : Array T N) (f : F) : Result (Array U N) := do
  let res ← mapListM opsfunctionFnMutFTupleTUInst a.val f
  .ok (Array.from res.1.val (res.1.property.trans a.property))

/-- Model of `core::mem::take`. -/
def core.mem.take {T : Type _} (defaultDefaultInst : core.default.Default T) (x : T) :
    Result (T × T) := do
  let d ← defaultDefaultInst.default
  .ok (x, d)

/-- Model of `[T]::last`. -/
def core.slice.Slice.last {T : Type _} (s : Slice T) : Result (Option T) :=
  .ok s.val.getLast?

/-- Model of `[T]::rotate_right`. -/
def core.slice.Slice.rotate_right {T : Type _} (s : Slice T) (k : Std.Usize) : Result (Slice T) :=
  if h : k.val ≤ s.val.length then
    let split := s.val.length - k.val
    .ok (Slice.from (s.val.drop split ++ s.val.take split) (by
      have hlen : (s.val.drop split ++ s.val.take split).length = s.val.length := by
        simp [List.length_append, List.length_drop, List.length_take]
        omega
      rw [hlen]
      exact s.property))
  else
    .fail .panic

/-- Model of `<Vec<T> as Default>::default`. -/
def alloc.vec.Vec.Insts.CoreDefaultDefault.default (T : Type _) : Result (alloc.vec.Vec T) :=
  .ok (alloc.vec.Vec.new T)

/-! ### Direct links to the extracted verifier (`BSlhDsa128/Extracted/Funs.lean`) -/

def b_slh_dsa_128.hash.N : Result Std.Usize := .ok _root_.b_slh_dsa_128.hash.N

def b_slh_dsa_128.hash.PREFIX : Result Std.Usize := _root_.b_slh_dsa_128.hash.PREFIX

def b_slh_dsa_128.hash.WOTS_HASH : Result Std.U8 := .ok _root_.b_slh_dsa_128.hash.WOTS_HASH

def b_slh_dsa_128.hash.WOTS_DIGEST : Result Std.U8 := .ok _root_.b_slh_dsa_128.hash.WOTS_DIGEST

def b_slh_dsa_128.hash.WOTS_PRF : Result Std.U8 := .ok _root_.b_slh_dsa_128.hash.WOTS_PRF

def b_slh_dsa_128.hash.FORS_PRF : Result Std.U8 := .ok _root_.b_slh_dsa_128.hash.FORS_PRF

def b_slh_dsa_128.hash.set_adrs :
    Slice Std.U8 → Std.U8 → Std.U8 → Std.U64 → Result (Slice Std.U8) :=
  _root_.b_slh_dsa_128.hash.set_adrs

def b_slh_dsa_128.hash.set_b7 : Slice Std.U8 → Std.U8 → Result (Slice Std.U8) :=
  _root_.b_slh_dsa_128.hash.set_b7

def b_slh_dsa_128.hash.set_b8 : Slice Std.U8 → Std.U32 → Result (Slice Std.U8) :=
  _root_.b_slh_dsa_128.hash.set_b8

def b_slh_dsa_128.verify [BSlhDsa128.HashModel]
    (p : b_slh_dsa_128.Params) (pk : Array Std.U8 32#usize)
    (ctx msg sig : Slice Std.U8) : Result Bool :=
  _root_.b_slh_dsa_128.verify (toVerifyParams p) pk ctx msg sig

/-! ### Parameterized runtime items (`SignEnv`) -/

def getrandom.getrandom [env : SignEnv] (buf : Slice Std.U8) :
    Result ((core.result.Result Unit getrandom.error.Error) × (Slice Std.U8)) :=
  env.getrandom buf

def Signer.signature [env : SignEnv] (self : Signer) (ctx msg : Slice Std.U8)
    (rand : Array Std.U8 16#usize) :
    Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) SignError) :=
  env.signature self ctx msg rand

/-! ### Transparent functional model of `zeroize` (erasure on drop is trusted) -/

def zeroize.Zeroize.Blanket.zeroize {Z : Type _}
    (DefaultIsZeroesInst : zeroize.DefaultIsZeroes Z) (_ : Z) : Result Z :=
  DefaultIsZeroesInst.coredefaultDefaultInst.default

def Array.Insts.ZeroizeZeroize.zeroize {Z : Type _} {N : Std.Usize}
    (ZeroizeInst : zeroize.Zeroize Z) (a : Array Z N) : Result (Array Z N) := do
  let res ←
    mapListM { FnOnceInst := { call_once := fun _ x => ZeroizeInst.zeroize x },
               call_mut := fun _ x => do let y ← ZeroizeInst.zeroize x; .ok (y, ()) }
      a.val ()
  .ok (Array.from res.1.val (res.1.property.trans a.property))

def core.option.Option.Insts.ZeroizeZeroize.zeroize {Z : Type _}
    (ZeroizeInst : zeroize.Zeroize Z) : Option Z → Result (Option Z)
  | none => .ok none
  | some x => do let _ ← ZeroizeInst.zeroize x; .ok none

def alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize {Z : Type _}
    (_ : zeroize.Zeroize Z) (_ : alloc.vec.Vec Z) : Result (alloc.vec.Vec Z) :=
  .ok (alloc.vec.Vec.new Z)

def zeroize.Zeroizing.new {Z : Type _} (_ : zeroize.Zeroize Z) (x : Z) :
    Result (zeroize.Zeroizing Z) :=
  .ok ⟨x⟩

def zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref {Z : Type _}
    (_ : zeroize.Zeroize Z) (z : zeroize.Zeroizing Z) : Result Z :=
  .ok z.val

def zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut {Z : Type _}
    (_ : zeroize.Zeroize Z) (z : zeroize.Zeroizing Z) :
    Result (Z × (Z → zeroize.Zeroizing Z)) :=
  .ok (z.val, zeroize.Zeroizing.mk)

/-! ### SHA-256 compression, word serialization, and HMAC models (`sign/src/lanes.rs`) -/

/-- Model of `lanes::compress`: FIPS 180-4 SHA-256 compression (`BSlhDsa128.Sha256.compress`). -/
def lanes.compress (h : Array Std.U32 8#usize) (b : Array Std.U8 64#usize) :
    Result (Array Std.U32 8#usize) :=
  .ok (stateToWords (BSlhDsa128.Sha256.compress (wordsToState h) (_root_.b_slh_dsa_128.toBytes b.val)))

/-- Model of `lanes::digest`: big-endian 32-byte encoding of an 8-word SHA-256 state. -/
def lanes.digest (s : Array Std.U32 8#usize) : Result (Array Std.U8 32#usize) :=
  .ok (Array.from
    (_root_.b_slh_dsa_128.ofBytes (BSlhDsa128.Sha256.stateDigest (wordsToState s)).toList)
    (by simp))

/-- Model of `lanes::compress4`: four independent SHA-256 compressions. -/
def lanes.compress4 (h : Array (Array Std.U32 8#usize) 4#usize)
    (b : Array (Array Std.U8 64#usize) 4#usize) :
    Result (Array (Array Std.U32 8#usize) 4#usize) :=
  let lane (i : Nat) (hi : i < 4) : Array Std.U32 8#usize :=
    let hi' : i < h.val.length := by rw [h.property]; exact hi
    let bi' : i < b.val.length := by rw [b.property]; exact hi
    stateToWords (BSlhDsa128.Sha256.compress
      (wordsToState (h.val.get ⟨i, hi'⟩))
      (_root_.b_slh_dsa_128.toBytes (b.val.get ⟨i, bi'⟩).val))
  .ok (Array.from [lane 0 (by omega), lane 1 (by omega), lane 2 (by omega), lane 3 (by omega)] (by rfl))

/-- Model of `lanes::put_value`: overwrites `b[28..44]` with the first 16 bytes of `digest(h)`. -/
def lanes.put_value (b : Array Std.U8 64#usize) (h : Array Std.U32 8#usize) :
    Result (Array Std.U8 64#usize) :=
  let dig16 := _root_.b_slh_dsa_128.ofBytes
    ((BSlhDsa128.Sha256.stateDigest (wordsToState h)).toList.take 16)
  .ok (Array.from (b.val.take 28 ++ dig16 ++ b.val.drop 44) (by
    have hb : b.val.length = 64 := b.property
    simp [dig16, hb]))

/-- Model of `lanes::hmac`: standard HMAC-SHA-256 over the concatenated parts using `HashModel`. -/
def lanes.hmac [BSlhDsa128.HashModel] (key : Array Std.U8 16#usize)
    (parts : Slice (Slice Std.U8)) : Result (Array Std.U8 32#usize) :=
  let k := _root_.b_slh_dsa_128.toBytes key.val
  let msg := _root_.b_slh_dsa_128.toBytes (parts.val.flatMap Slice.val)
  let inner := (BSlhDsa128.HashModel.sha256 (BSlhDsa128.Security.hmacInnerInput k msg)).toList
  let outer := BSlhDsa128.HashModel.sha256 (BSlhDsa128.Security.hmacOuterInput k inner)
  .ok (Array.from (_root_.b_slh_dsa_128.ofBytes outer.toList) (by simp))

end b_slh_dsa_128_sign
