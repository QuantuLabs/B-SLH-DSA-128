import Aeneas
import BSlhDsa128.Extracted.Types
import BSlhDsa128.Spec.Basic

/-! # The hash primitives of the extracted verifier

The extraction leaves out the bodies of `hash::sha256` and `hash::sha256_to`, the two external functions
wrapping the Solana `sol_sha256` syscall (or the `sha2` crate on host). Here:
- `hash.sha256 parts` evaluates `BSlhDsa128.HashModel.sha256` on the concatenation of `parts` and returns the
  32-byte digest without panicking;
- `hash.sha256_to parts out o` writes the same 32-byte digest into `out[o..o + 32]` and leaves every
  other byte of `out` unchanged, failing on the exact conditions where Rust panics (`o + 32` overflows
  `usize` or `o + 32 > out.len()`).

`BSlhDsa128.HashModel` is a class argument, not an assumption: every theorem about the extracted code holds for
any interpretation of SHA-256, as the theorems of `BSlhDsa128` do. The two definitions below are a model of the
Rust functions, written by hand: that `sol_sha256` and the `sha2` crate behave this way is trusted, not
proved, and the three theorems here are properties of the model. -/

open Aeneas Aeneas.Std Result WP

set_option linter.concreteInstances false

namespace b_slh_dsa_128

/-- The byte string of a list of extracted bytes. -/
def toBytes (xs : List Std.U8) : BSlhDsa128.Bytes := xs.map fun b => UInt8.ofBitVec b.bv

/-- The extracted bytes of a byte string. -/
def ofBytes (xs : BSlhDsa128.Bytes) : List Std.U8 := xs.map fun b => ⟨b.toBitVec⟩

@[simp] theorem toBytes_length (xs : List Std.U8) : (toBytes xs).length = xs.length := by
  simp [toBytes]

@[simp] theorem ofBytes_length (xs : BSlhDsa128.Bytes) : (ofBytes xs).length = xs.length := by
  simp [ofBytes]

@[simp] theorem toBytes_ofBytes (xs : BSlhDsa128.Bytes) : toBytes (ofBytes xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [ofBytes, toBytes, List.map_cons]
    exact congrArg₂ List.cons (by cases x; rfl) ih

@[simp] theorem ofBytes_toBytes (xs : List Std.U8) : ofBytes (toBytes xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [ofBytes, toBytes, List.map_cons]
    exact congrArg₂ List.cons (by cases x; rfl) ih

/-- `SHA-256(parts[0] ∥ … ∥ parts[m − 1])` as a fresh 32-byte array. -/
def hash.sha256 [BSlhDsa128.HashModel] (parts : Slice (Slice Std.U8)) :
    Result (Array Std.U8 32#usize) :=
  .ok (Array.from (ofBytes (BSlhDsa128.HashModel.sha256 (toBytes (parts.val.flatMap Slice.val))).toList)
    (by simp [ofBytes]))

/-- Writes `SHA-256(parts[0] ∥ … ∥ parts[m − 1])` to `out[o..o + 32]`, leaving all other bytes of `out`
unchanged, and failing exactly when Rust panics (`o + 32` overflows `usize` or exceeds `out.len()`). -/
def hash.sha256_to [BSlhDsa128.HashModel] (parts : Slice (Slice Std.U8)) (out : Slice Std.U8)
    (o : Std.Usize) : Result (Slice Std.U8) := do
  let endIdx ← o + 32#usize
  let (dst, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out
      { start := o, «end» := endIdx }
  let dg ← hash.sha256 parts
  let dst' ← core.slice.Slice.copy_from_slice core.marker.CopyU8 dst (Array.to_slice dg)
  .ok (index_mut_back dst')

/-- `hash.sha256` never panics and returns the model's SHA-256 of the concatenated parts. -/
theorem hash.sha256_spec [BSlhDsa128.HashModel] (parts : Slice (Slice Std.U8)) :
    hash.sha256 parts ⦃ r =>
      toBytes r.val = (BSlhDsa128.HashModel.sha256 (toBytes (parts.val.flatMap Slice.val))).toList ⦄ := by
  simp [hash.sha256, spec_ok]

/-- When `o + 32 ≤ out.length`, `hash.sha256_to` succeeds, writes the 32-byte model SHA-256 at
`out[o..o + 32]`, and leaves every other byte of `out` unchanged. -/
theorem hash.sha256_to_spec [BSlhDsa128.HashModel] (parts : Slice (Slice Std.U8)) (out : Slice Std.U8)
    (o : Std.Usize) (ho : o.val + 32 ≤ out.length) :
    hash.sha256_to parts out o ⦃ r =>
      r.val = out.val.take o.val ++
        ofBytes (BSlhDsa128.HashModel.sha256 (toBytes (parts.val.flatMap Slice.val))).toList ++
        out.val.drop (o.val + 32) ∧
      r.length = out.length ⦄ := by
  unfold hash.sha256_to
  have hmax : out.length ≤ Usize.max := out.property
  have hspec : hash.sha256 parts ⦃ dg =>
      dg.val = ofBytes (BSlhDsa128.HashModel.sha256 (toBytes (parts.val.flatMap Slice.val))).toList ⦄ := by
    simp [hash.sha256, spec_ok]
  step*
  rw [dst'_post, dst_post2, Slice.setSlice!_val]
  have hdg : dg.to_slice.val =
      ofBytes (BSlhDsa128.HashModel.sha256 (toBytes (parts.val.flatMap Slice.val))).toList := by
    simpa using dg_post
  rw [hdg]
  have hlen : (ofBytes (BSlhDsa128.HashModel.sha256 (toBytes (parts.val.flatMap Slice.val))).toList).length = 32 := by
    simp
  have hset : out.val.setSlice! o.val
      (ofBytes (BSlhDsa128.HashModel.sha256 (toBytes (parts.val.flatMap Slice.val))).toList) =
      out.val.take o.val ++
        ofBytes (BSlhDsa128.HashModel.sha256 (toBytes (parts.val.flatMap Slice.val))).toList ++
        out.val.drop (o.val + 32) := by
    simp only [List.setSlice!, hlen, show min 32 (out.val.length - o.val) = 32 by scalar_tac]
    rw [List.take_of_length_le hlen.le]
  refine ⟨hset, by simp⟩

/-- `hash.sha256_to` fails if and only if `out.length < o + 32` (covering both `o + 32` overflow and
out-of-bounds slice indexing). -/
theorem hash.sha256_to_fails_iff [BSlhDsa128.HashModel] (parts : Slice (Slice Std.U8)) (out : Slice Std.U8)
    (o : Std.Usize) :
    (∃ e, hash.sha256_to parts out o = Result.fail e) ↔ out.length < o.val + 32 := by
  constructor
  · rintro ⟨e, he⟩
    by_contra hle
    have hok := hash.sha256_to_spec parts out o (by omega)
    rw [he] at hok
    simp [spec_fail] at hok
  · intro hlt
    unfold hash.sha256_to
    have hadd : (o + 32#usize : Result Usize) =
        Result.ofOption (UScalar.tryMkOpt .Usize (o.val + 32)) Error.integerOverflow := rfl
    rw [hadd]
    unfold UScalar.tryMkOpt
    by_cases hov : UScalar.check_bounds .Usize (o.val + 32)
    · simp only [hov, _root_.dite_true, Result.ofOption]
      have hval : (UScalar.ofNatCore (o.val + 32) (UScalar.check_bounds_imp_inBounds hov)).val = o.val + 32 := rfl
      have hidx : core.slice.index.SliceIndexRangeUsizeSlice.index_mut
          { start := o, «end» := UScalar.ofNatCore (o.val + 32) (UScalar.check_bounds_imp_inBounds hov) } out =
          Result.fail Error.panic := by
        simp only [core.slice.index.SliceIndexRangeUsizeSlice.index_mut, UScalar.le_equiv, hval]
        have hl : out.val.length = out.length := rfl
        rw [ite_eq_right (by omega)]
      exact ⟨Error.panic, by simp [hidx]⟩
    · rw [dite_eq_right (fun h => absurd h hov)]
      simp only [Result.ofOption]
      exact ⟨Error.integerOverflow, by simp⟩

end b_slh_dsa_128
