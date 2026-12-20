import BSlhDsa128.Spec.Merkle
import BSlhDsa128.Theorems.Basic

/-! # Loop-shaped specification: buffers and the hash primitive

The logical input to a WOTS or tree hash has `PK.seed′` in bytes 0..16, `ADRS` in bytes 16..28
(`PREFIX = 28`) and the payload from byte 28 on. The parts may come from separate slices. The
functions here model buffer operations on byte strings: `writeAt` (a write that keeps the length),
`setB7`/`setB8` (the ADRS writers, proved equal to the extracted ones in `BSlhDsa128.Refine.Adrs`), `put` (the
16-byte copy) and `hashTo`, the one hash primitive of the loops.

**Contract of the hash primitive** (`hash_to(input, out, o)`, as `hash::sha256_to(parts, out, o)` does
with the concatenation of its parts as `input`): it evaluates SHA-256 once on `input`, writes the 32-byte
digest to `out[o..o + 32]` and leaves every other byte of `out` as it was; `o + 32 ≤ out.len`. `out` is
another buffer than the ones `input` is taken from (the Rust borrows make them distinct), so the input is
never overwritten while it is read. `hashTo` is that contract; with `BSlhDsa128.HashModel` for SHA-256 it is what
the model of `hash.sha256_to` in `BSlhDsa128/Extracted/FunsExternal.lean` computes. -/

namespace BSlhDsa128.Loop

/-- `src` written at offset `o` of `buf`; the length of `buf` is kept when `o + src.length ≤ buf.length`. -/
def writeAt (buf : Bytes) (o : Nat) (src : Bytes) : Bytes := buf.take o ++ src ++ buf.drop (o + src.length)

/-- `set_b7`: ADRS byte 7 (buffer byte 23). -/
def setB7 (buf : Bytes) (v : Nat) : Bytes := writeAt buf 23 (be v 1)

/-- `set_b8`: ADRS bytes 8..12 (buffer bytes 24..28), big-endian. -/
def setB8 (buf : Bytes) (v : Nat) : Bytes := writeAt buf 24 (be v 4)

/-- `put(dst, o, src, so)`: the 16 bytes of `src` from `so`, written at `o` in `dst`. -/
def put (dst : Bytes) (o : Nat) (src : Bytes) (so : Nat) : Bytes := writeAt dst o (slice src so 16)

theorem writeAt_length (buf src : Bytes) (o : Nat) (h : o + src.length ≤ buf.length) :
    (writeAt buf o src).length = buf.length := by
  simp [writeAt]; omega

theorem take_writeAt (buf src : Bytes) (o n : Nat) (h : n ≤ o) (hb : o ≤ buf.length) :
    (writeAt buf o src).take n = buf.take n := by
  rw [writeAt, List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_take,
    Nat.min_eq_left h]

theorem take_writeAt_end (buf src : Bytes) (o : Nat) (hb : o ≤ buf.length) :
    (writeAt buf o src).take (o + src.length) = buf.take o ++ src := by
  rw [writeAt]; exact List.take_left' (by simp; omega)

theorem drop_writeAt_after (buf src : Bytes) (o o' : Nat) (h : o + src.length ≤ o') (hb : o ≤ buf.length) :
    (writeAt buf o src).drop o' = buf.drop o' := by
  have h1 : (buf.take o ++ src).length = o + src.length := by simp; omega
  rw [writeAt, List.drop_append, h1, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop]
  congr 1; omega

theorem slice_writeAt_after (buf src : Bytes) (o o' n : Nat) (h : o + src.length ≤ o') (hb : o ≤ buf.length) :
    slice (writeAt buf o src) o' n = slice buf o' n := by
  rw [slice, drop_writeAt_after buf src o o' h hb, slice]

theorem slice_writeAt (buf src : Bytes) (o n : Nat) (hn : n ≤ src.length) (hb : o ≤ buf.length) :
    slice (writeAt buf o src) o n = src.take n := by
  rw [slice, writeAt, List.append_assoc, List.drop_left' (by simp; omega), List.take_append_of_le_length hn]

theorem slice_eq (x : Bytes) (o n : Nat) : slice x o n = (x.take (o + n)).drop o := by
  rw [slice, List.drop_take, Nat.add_sub_cancel_left]

theorem slice_writeAt_before (buf src : Bytes) (o o' n : Nat) (h : o' + n ≤ o) (hb : o ≤ buf.length) :
    slice (writeAt buf o src) o' n = slice buf o' n := by
  rw [slice_eq, slice_eq, take_writeAt _ _ _ _ h hb]

theorem take_add_slice (buf : Bytes) (m n : Nat) : buf.take (m + n) = buf.take m ++ slice buf m n :=
  List.take_add ..

variable [HashModel]

/-- `hash_to(input, out, o)`: one SHA-256 evaluation on `input`, its digest written at `out[o..o + 32]`. -/
def hashTo (input out : Bytes) (o : Nat) : Traced Bytes := do
  let d ← hash input
  pure (writeAt out o d)

theorem hashTo_val (input out : Bytes) (o : Nat) :
    (hashTo input out o).val = writeAt out o (HashModel.sha256 input).toList := rfl

theorem hashTo_log (input out : Bytes) (o : Nat) : (hashTo input out o).log = [input] := by
  simp [hashTo, hash]

end BSlhDsa128.Loop
