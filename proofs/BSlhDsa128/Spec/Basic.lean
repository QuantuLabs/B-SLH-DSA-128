/-! # Bytes, bits, and the hash interpretation

Byte strings are lists of bytes. Integers are big-endian and bit strings are read most significant bit
first (SPEC "Notation"). The single hash function of the scheme is a parameter, `HashModel.sha256`; every
evaluation goes through `hash`, which records its input in a `Traced` computation. -/

namespace BSlhDsa128

/-- Byte strings. -/
abbrev Bytes := List UInt8

/-- Big-endian encoding of `x` on `n` bytes (the low `8·n` bits of `x`). -/
def be (x : Nat) : Nat → Bytes
  | 0 => []
  | n + 1 => be (x / 256) n ++ [UInt8.ofNat (x % 256)]

/-- Big-endian value of a byte string. -/
def toNat : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat * 256 ^ bs.length + toNat bs

/-- The `n`-bit integer at bit offset `off` of `d`, most significant bit first. -/
def bitsAt (d : Bytes) (off n : Nat) : Nat := toNat d / 2 ^ (8 * d.length - off - n) % 2 ^ n

/-- Bit `i` of `d`, most significant bit first (0 past the end). -/
def bit (d : Bytes) (i : Nat) : Nat := (d.getD (i / 8) 0).toNat / 2 ^ (7 - i % 8) % 2

/-- Big-endian value of a list of bits. -/
def ofBits : List Nat → Nat
  | [] => 0
  | b :: bs => b * 2 ^ bs.length + ofBits bs

/-- `len` bytes from position `start`. -/
def slice (x : Bytes) (start len : Nat) : Bytes := (x.drop start).take len

/-- Interpretation of the hash function: SHA-256 for the scheme, any function for the theorems. -/
class HashModel where
  sha256 : Bytes → Vector UInt8 32

/-- A value with the inputs of the hash evaluations that computed it, in order. -/
structure Traced (α : Type) where
  val : α
  log : List Bytes

instance : Monad Traced where
  pure a := ⟨a, []⟩
  bind x f := let y := f x.val; ⟨y.val, x.log ++ y.log⟩

namespace Traced

@[simp] theorem val_pure {α} (a : α) : (pure a : Traced α).val = a := rfl
@[simp] theorem log_pure {α} (a : α) : (pure a : Traced α).log = [] := rfl
@[simp] theorem val_bind {α β} (x : Traced α) (f : α → Traced β) : (x >>= f).val = (f x.val).val := rfl
@[simp] theorem log_bind {α β} (x : Traced α) (f : α → Traced β) :
    (x >>= f).log = x.log ++ (f x.val).log := rfl
@[simp] theorem val_map {α β} (f : α → β) (x : Traced α) : (f <$> x).val = f x.val := rfl
@[simp] theorem log_map {α β} (f : α → β) (x : Traced α) : (f <$> x).log = x.log := by
  show x.log ++ [] = x.log
  simp

theorem ext {α} {x y : Traced α} (hv : x.val = y.val) (hl : x.log = y.log) : x = y := by
  cases x; cases y; simp_all

/-- Runs `f` on every element of a list, in order. -/
def forList {α β} (f : α → Traced β) : List α → Traced (List β)
  | [] => pure []
  | x :: xs => do
    let y ← f x
    let ys ← forList f xs
    pure (y :: ys)

end Traced

variable [HashModel]

/-- One SHA-256 evaluation. -/
def hash (x : Bytes) : Traced Bytes := ⟨(HashModel.sha256 x).toList, [x]⟩

/-- `Trunc16`: the first 16 bytes of the hash of `x`. -/
def trunc (x : Bytes) : Bytes := (HashModel.sha256 x).toList.take 16

/-- `x` and `y` are distinct and their hashes agree on the first 16 bytes. -/
def Collision (x y : Bytes) : Prop := x ≠ y ∧ trunc x = trunc y

/-- Two transcripts hold, at the same position, two inputs that collide. -/
def CollidesIn (xs ys : List Bytes) : Prop := ∃ x y, (x, y) ∈ xs.zip ys ∧ Collision x y

end BSlhDsa128
