import BSlhDsa128.Loop.Buffer
import BSlhDsa128.Spec.Wots
import BSlhDsa128.Theorems.Merkle

/-! # Loop-shaped specification: the WOTS chain

`chainLoop` and `chainFn` model a WOTS chain walk over two 60-byte buffers `u`, `v` with the same 24-byte
prefix, the value in bytes 28..44 of one of them, one `hashTo` per step from that buffer into the other
one, the buffer chosen by the parity of the step. `chainFn_eq` proves that the walk is `BSlhDsa128.chain`: same
value, same hash inputs in the same order. The verifier's own chain code (`chain_into`, `chain_w16`) uses
another buffer layout; `BSlhDsa128.Refine.Wots` proves it against `BSlhDsa128.chain` directly, with `chainPre` from here. -/

namespace BSlhDsa128.Loop

/-- The buffer that holds the value at position `p` of a loop started at `c`. -/
def cur (c p : Nat) (u v : Bytes) : Bytes := if (p - c) % 2 = 0 then u else v

/-- The first 24 bytes of a buffer of chain `i` of WOTS key `(j, g)`: `PK.seed′`, ADRS type 0 to byte 7. -/
def chainPre (seed : Bytes) (j g i : Nat) : Bytes := seed ++ be 0 1 ++ be j 1 ++ be g 5 ++ be i 1

/-- What both buffers keep through the loop: 60 bytes, and the first 24 are `pre`. -/
def Inv (pre u v : Bytes) : Prop := u.length = 60 ∧ v.length = 60 ∧ u.take 24 = pre ∧ v.take 24 = pre

theorem setB8_length (a : Bytes) (p : Nat) (ha : 28 ≤ a.length) : (setB8 a p).length = a.length :=
  writeAt_length _ _ _ (by rw [be_length]; omega)

theorem setB8_take24 (a : Bytes) (p : Nat) (ha : 24 ≤ a.length) : (setB8 a p).take 24 = a.take 24 :=
  take_writeAt _ _ _ _ (Nat.le_refl _) ha

theorem setB8_take44 (a : Bytes) (p : Nat) (ha : 28 ≤ a.length) :
    (setB8 a p).take 44 = a.take 24 ++ be p 4 ++ slice a 28 16 := by
  have h28 : (writeAt a 24 (be p 4)).take 28 = a.take 24 ++ be p 4 := by
    have := take_writeAt_end a (be p 4) 24 (by omega)
    rwa [be_length] at this
  rw [show (44 : Nat) = 28 + 16 from rfl, take_add_slice, setB8, h28,
    slice_writeAt_after _ _ _ _ _ (by rw [be_length]; omega) (by omega)]

theorem chainPre_input (seed x : Bytes) (j g i p : Nat) :
    chainPre seed j g i ++ be p 4 ++ x = tweakInput seed (.wotsHash j g i p) x := by
  simp [chainPre, tweakInput, Adrs.encode, Adrs.fields]

variable [HashModel]

/-- Positions `p, p + 1, …` (`s` steps) of the chain loop started at position `c`: at an even step the
value is in `u` and its hash goes to `v`, at an odd step the other way round. -/
def chainLoop (c : Nat) : Nat → Bytes → Bytes → Nat → Traced (Bytes × Bytes)
  | 0, u, v, _ => pure (u, v)
  | s + 1, u, v, p =>
    if (p - c) % 2 = 0 then do
      let u := setB8 u p
      let v ← hashTo (u.take 44) v 28
      chainLoop c s u v (p + 1)
    else do
      let v := setB8 v p
      let u ← hashTo (v.take 44) u 28
      chainLoop c s u v (p + 1)

/-- `chain` of the verifier: chain `i`, value `x` at position `c`, walked to position `w1`. `u` and `v`
come with the 23-byte prefix of the layer's WOTS key (`set_adrs` to type 0). -/
def chainFn (u v x : Bytes) (i c w1 : Nat) : Traced Bytes := do
  let u := writeAt (setB7 u i) 28 x
  let v := setB7 v i
  let r ← chainLoop c (w1 - c) u v c
  pure (slice (cur c w1 r.1 r.2) 28 16)

/-- The hash of `x` written at byte 28 of a 60-byte buffer `b`. -/
theorem hashTo_buf (x b : Bytes) (hb : b.length = 60) :
    (hashTo x b 28).val.length = 60 ∧ (hashTo x b 28).val.take 24 = b.take 24 ∧
      slice (hashTo x b 28).val 28 16 = trunc x := by
  have hd : (HashModel.sha256 x).toList.length = 32 := by simp
  rw [hashTo_val]
  exact ⟨by rw [writeAt_length _ _ _ (by omega), hb], take_writeAt _ _ _ _ (by omega) (by omega),
    slice_writeAt _ _ _ _ (by omega) (by omega)⟩

theorem chainLoop_spec (seed : Bytes) (j g i c : Nat) : ∀ s p (u v : Bytes), c ≤ p →
    Inv (chainPre seed j g i) u v →
    Inv (chainPre seed j g i) (chainLoop c s u v p).val.1 (chainLoop c s u v p).val.2 ∧
    slice (cur c (p + s) (chainLoop c s u v p).val.1 (chainLoop c s u v p).val.2) 28 16 =
      (chain seed j g i (slice (cur c p u v) 28 16) p s).val ∧
    (chainLoop c s u v p).log = (chain seed j g i (slice (cur c p u v) 28 16) p s).log := by
  intro s
  induction s with
  | zero => intro p u v _ hi; exact ⟨hi, rfl, rfl⟩
  | succ s ih =>
    intro p u v hp ⟨hu, hv, hpu, hpv⟩
    rw [show p + (s + 1) = p + 1 + s by omega]
    by_cases hpar : (p - c) % 2 = 0
    · have hc0 : cur c p u v = u := ite_eq_left hpar
      have hc1 : ∀ a b : Bytes, cur c (p + 1) a b = b := fun a b => ite_eq_right (by omega)
      have h44 := setB8_take44 u p (by omega)
      rw [hpu, chainPre_input] at h44
      obtain ⟨hbl, hbp, hbs⟩ := hashTo_buf ((setB8 u p).take 44) v hv
      have ih' := ih (p + 1) (setB8 u p) (hashTo ((setB8 u p).take 44) v 28).val (by omega)
        ⟨by rw [setB8_length _ _ (by omega), hu], hbl, by rw [setB8_take24 _ _ (by omega), hpu], by rw [hbp, hpv]⟩
      rw [hc1, hbs, h44] at ih'
      rw [hc0]
      simp only [chainLoop, ite_eq_left hpar, chain, Traced.val_bind, Traced.log_bind, th_val, th_log,
        hashTo_log, h44]
      exact ⟨ih'.1, ih'.2.1, by rw [ih'.2.2]⟩
    · have hc0 : cur c p u v = v := ite_eq_right hpar
      have hc1 : ∀ a b : Bytes, cur c (p + 1) a b = a := fun a b => ite_eq_left (by omega)
      have h44 := setB8_take44 v p (by omega)
      rw [hpv, chainPre_input] at h44
      obtain ⟨hbl, hbp, hbs⟩ := hashTo_buf ((setB8 v p).take 44) u hu
      have ih' := ih (p + 1) (hashTo ((setB8 v p).take 44) u 28).val (setB8 v p) (by omega)
        ⟨hbl, by rw [setB8_length _ _ (by omega), hv], by rw [hbp, hpu], by rw [setB8_take24 _ _ (by omega), hpv]⟩
      rw [hc1, hbs, h44] at ih'
      rw [hc0]
      simp only [chainLoop, ite_eq_right hpar, chain, Traced.val_bind, Traced.log_bind, th_val, th_log,
        hashTo_log, h44]
      exact ⟨ih'.1, ih'.2.1, by rw [ih'.2.2]⟩

/-- The chain of the verifier is the chain of the specification, in value and in hash inputs. -/
theorem chainFn_eq (seed u v x : Bytes) (j g i c w1 : Nat) (hu : u.length = 60) (hv : v.length = 60)
    (hx : x.length = 16) (hpu : u.take 23 = seed ++ be 0 1 ++ be j 1 ++ be g 5)
    (hpv : v.take 23 = seed ++ be 0 1 ++ be j 1 ++ be g 5) :
    chainFn u v x i c w1 = chain seed j g i x c (w1 - c) := by
  have h7 : ∀ a : Bytes, a.length = 60 → a.take 23 = seed ++ be 0 1 ++ be j 1 ++ be g 5 →
      (setB7 a i).length = 60 ∧ (setB7 a i).take 24 = chainPre seed j g i := by
    intro a ha hpa
    have h24 : (writeAt a 23 (be i 1)).take 24 = a.take 23 ++ be i 1 := by
      have := take_writeAt_end a (be i 1) 23 (by omega)
      rwa [be_length] at this
    exact ⟨by rw [setB7, writeAt_length _ _ _ (by rw [be_length]; omega), ha], by rw [setB7, h24, hpa, chainPre]⟩
  obtain ⟨hul, hup⟩ := h7 u hu hpu
  obtain ⟨hvl, hvp⟩ := h7 v hv hpv
  have hu0l : (writeAt (setB7 u i) 28 x).length = 60 := by rw [writeAt_length _ _ _ (by omega), hul]
  have hu0p : (writeAt (setB7 u i) 28 x).take 24 = chainPre seed j g i := by
    rw [take_writeAt _ _ _ _ (by omega) (by omega), hup]
  have hu0x : slice (writeAt (setB7 u i) 28 x) 28 16 = x := by
    rw [slice_writeAt _ _ _ _ (by omega) (by omega), List.take_of_length_le (by omega)]
  obtain ⟨-, hval, hlog⟩ :=
    chainLoop_spec seed j g i c (w1 - c) c _ _ (Nat.le_refl c) ⟨hu0l, hvl, hu0p, hvp⟩
  have hc : cur c c (writeAt (setB7 u i) 28 x) (setB7 v i) = writeAt (setB7 u i) 28 x := ite_eq_left (by simp)
  have hw : ∀ a b : Bytes, cur c (c + (w1 - c)) a b = cur c w1 a b := by intro a b; simp [cur]
  rw [hc, hu0x, hw] at hval
  rw [hc, hu0x] at hlog
  apply Traced.ext
  · simp only [chainFn, Traced.val_bind, Traced.val_pure]; exact hval
  · simp only [chainFn, Traced.log_bind, Traced.log_pure, List.append_nil]; exact hlog

end BSlhDsa128.Loop
