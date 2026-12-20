import BSlhDsa128.Security.ForsBound

/-! # Finite discrete probability distributions (`Dist`)

A lightweight, pure Lean 4 core probability monad over finite uniform draws (`pure`, `unif`, `bind`)
with exact nonnegative rational (`NNQ`) expectations and event probabilities. Provides:

- Expectation algebra (linearity, monotonicity, Fubini / swapping independent draws);
- Event probability laws (monotonicity, binary and four-way union bounds, law of total probability);
- Uniform 32-byte digests (`unifDigestVec`) and 16-byte secrets (`unifSecret`), with exact probabilities
  for `Trunc16` target collisions (`≤ 2^(−128)`), secret guesses (`≤ 2^(−128)`), and fixed-transcript
  FORS+C subset hits (`fixedTranscriptProb p opened`);
- Uniform `q`-signature FORS transcripts (`unifTranscript`), proving that the expected fixed-transcript
  hit probability equals `epsBin q p.h p.a p.k p.z`. -/

namespace BSlhDsa128
namespace Security

open NNQ

/-- A finite discrete probability distribution built from deterministic values, uniform draws on
`Fin n` (`0 < n`), and sequential composition. -/
inductive Dist : Type → Type 1 where
  | pure {α : Type} : α → Dist α
  | unif (n : Nat) (hn : 0 < n) : Dist (Fin n)
  | bind {α β : Type} : Dist α → (α → Dist β) → Dist β

namespace Dist

/-- Exact expectation of a nonnegative rational function `f : α → NNQ` under `d : Dist α`. -/
noncomputable def expect {α : Type} : Dist α → (α → NNQ) → NNQ
  | .pure a, f => f a
  | .unif n hn, f =>
    divNat (sumFin n fun i => if h : i < n then f ⟨i, h⟩ else 0) n hn
  | .bind d g, f => expect d fun a => expect (g a) f

/-- Exact probability of an event `E : α → Prop` under `d : Dist α`. -/
noncomputable def prob {α : Type} (d : Dist α) (E : α → Prop) : NNQ :=
  expect d fun a => @ite NNQ (E a) (Classical.propDecidable (E a)) 1 0

theorem expect_pure {α : Type} (a : α) (f : α → NNQ) : expect (.pure a) f = f a := rfl

theorem expect_bind {α β : Type} (d : Dist α) (g : α → Dist β) (f : β → NNQ) :
    expect (.bind d g) f = expect d fun a => expect (g a) f := rfl

theorem expect_congr {α : Type} (d : Dist α) {f g : α → NNQ} (h : ∀ a, f a = g a) :
    expect d f = expect d g := by
  induction d with
  | pure a => exact h a
  | unif n hn =>
    simp only [expect]
    congr 1
    refine sumFin_congr fun i hi => ?_
    simp only [dite_eq_left hi, h]
  | bind d k ihd ihk =>
    simp only [expect]
    exact ihd fun a => ihk a h

theorem expect_const {α : Type} (d : Dist α) (c : NNQ) : expect d (fun _ => c) = c := by
  induction d with
  | pure _ => rfl
  | unif n hn =>
    simp only [expect]
    have hsum : sumFin n (fun i => if _ : i < n then c else 0) = sumFin n (fun _ => c) :=
      sumFin_congr fun i hi => by simp only [dite_eq_left hi]
    rw [hsum, sumFin_const, divNat_ofNat_cancel]
  | bind d k ihd ihk =>
    simp only [expect]
    have h1 : (fun a => expect (k a) (fun _ => c)) = fun _ => c := funext fun a => ihk a
    rw [h1, ihd]

theorem expect_zero {α : Type} (d : Dist α) : expect d (fun _ => 0) = 0 := expect_const d 0

theorem expect_add {α : Type} (d : Dist α) (f g : α → NNQ) :
    expect d (fun a => f a + g a) = expect d f + expect d g := by
  induction d with
  | pure _ => rfl
  | unif n hn =>
    simp only [expect, ← divNat_add, ← sumFin_add]
    congr 1
    refine sumFin_congr fun i hi => by simp only [dite_eq_left hi]
  | bind d k ihd ihk =>
    simp only [expect]
    have h1 : (fun a => expect (k a) (fun b => f b + g b)) =
        fun a => expect (k a) f + expect (k a) g := funext fun a => ihk a f g
    rw [h1, ihd]

theorem expect_mul_left {α : Type} (d : Dist α) (c : NNQ) (f : α → NNQ) :
    expect d (fun a => c * f a) = c * expect d f := by
  induction d with
  | pure _ => rfl
  | unif n hn =>
    simp only [expect, ← divNat_mul_left, ← sumFin_mul_left]
    congr 1
    refine sumFin_congr fun i hi => by simp only [dite_eq_left hi]
  | bind d k ihd ihk =>
    simp only [expect]
    have h1 : (fun a => expect (k a) (fun b => c * f b)) = fun a => c * expect (k a) f :=
      funext fun a => ihk a f
    rw [h1, ihd]

theorem expect_mul_right {α : Type} (d : Dist α) (c : NNQ) (f : α → NNQ) :
    expect d (fun a => f a * c) = expect d f * c := by
  have h1 : (fun a => f a * c) = fun a => c * f a := funext fun a => mul_comm ..
  rw [h1, expect_mul_left, mul_comm]

theorem expect_le {α : Type} (d : Dist α) {f g : α → NNQ} (h : ∀ a, f a ≤ g a) :
    expect d f ≤ expect d g := by
  induction d with
  | pure a => exact h a
  | unif n hn =>
    simp only [expect]
    refine divNat_le n hn (sumFin_le fun i hi => ?_)
    simp only [dite_eq_left hi]
    exact h ⟨i, hi⟩
  | bind d k ihd ihk =>
    simp only [expect]
    exact ihd fun a => ihk a h

/-- Fubini's theorem: swapping two independent distributions preserves expectation. -/
theorem expect_swap {α β : Type} (d1 : Dist α) (d2 : Dist β) (f : α → β → NNQ) :
    expect d1 (fun a => expect d2 (fun b => f a b)) =
      expect d2 (fun b => expect d1 (fun a => f a b)) := by
  induction d1 generalizing d2 with
  | pure a => rfl
  | unif n hn =>
    induction d2 with
    | pure b => rfl
    | unif m hm =>
      simp only [expect]
      have hL : sumFin n (fun i => if hi : i < n then
            divNat (sumFin m fun j => if hj : j < m then f ⟨i, hi⟩ ⟨j, hj⟩ else 0) m hm else 0) =
          divNat (sumFin n fun i => sumFin m fun j =>
            if hi : i < n then if hj : j < m then f ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0) m hm := by
        unfold divNat
        rw [← sumFin_mul_right]
        refine sumFin_congr fun i hi => ?_
        simp only [dite_eq_left hi]
      have hR : sumFin m (fun j => if hj : j < m then
            divNat (sumFin n fun i => if hi : i < n then f ⟨i, hi⟩ ⟨j, hj⟩ else 0) n hn else 0) =
          divNat (sumFin m fun j => sumFin n fun i =>
            if hi : i < n then if hj : j < m then f ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0) n hn := by
        unfold divNat
        rw [← sumFin_mul_right]
        refine sumFin_congr fun j hj => ?_
        simp only [dite_eq_left hj]
      rw [hL, hR, sumFin_swap]
      unfold divNat
      rw [mul_assoc, mul_comm (ofFrac 1 m hm), ← mul_assoc]
    | bind d2 k2 ih2 ihk2 =>
      have h1 : (fun a => expect (.bind d2 k2) (fun b => f a b)) =
          fun a => expect d2 (fun b => expect (k2 b) (fun c => f a c)) := rfl
      rw [h1, ih2 (fun a b => expect (k2 b) (fun c => f a c)), expect_bind]
      exact expect_congr d2 fun b => ihk2 b (fun a c => f a c)
  | bind d1 k1 ih1 ihk1 =>
    simp only [expect]
    have h1 : (fun a => expect (k1 a) (fun b => expect d2 (fun c => f b c))) =
        fun a => expect d2 (fun c => expect (k1 a) (fun b => f b c)) :=
      funext fun a => ihk1 a d2 f
    rw [h1, ih1 d2 (fun a c => expect (k1 a) (fun b => f b c))]

theorem prob_pure {α : Type} (a : α) (E : α → Prop) :
    prob (.pure a) E = @ite NNQ (E a) (Classical.propDecidable (E a)) 1 0 := rfl

theorem prob_bind {α β : Type} (d : Dist α) (g : α → Dist β) (E : β → Prop) :
    prob (.bind d g) E = expect d fun a => prob (g a) E := rfl

theorem prob_le_one {α : Type} (d : Dist α) (E : α → Prop) : prob d E ≤ 1 := by
  rw [← expect_const d 1]
  refine expect_le d fun a => ?_
  by_cases h : E a
  · simp only [ite_eq_left h]; exact le_refl 1
  · simp only [ite_eq_right h]; exact zero_le 1

theorem prob_mono {α : Type} (d : Dist α) {E1 E2 : α → Prop} (h : ∀ a, E1 a → E2 a) :
    prob d E1 ≤ prob d E2 := by
  refine expect_le d fun a => ?_
  by_cases h1 : E1 a
  · simp only [ite_eq_left h1, ite_eq_left (h a h1)]; exact le_refl 1
  · simp only [ite_eq_right h1]; exact zero_le _

theorem prob_or_le {α : Type} (d : Dist α) (E1 E2 : α → Prop) :
    prob d (fun a => E1 a ∨ E2 a) ≤ prob d E1 + prob d E2 := by
  unfold prob
  rw [← expect_add]
  refine expect_le d fun a => ?_
  by_cases h1 : E1 a
  · by_cases h2 : E2 a
    · simp only [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_left h2]
      exact le_add_right 1 1
    · simp only [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right h2, add_zero]
      exact le_refl 1
  · by_cases h2 : E2 a
    · simp only [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, zero_add]
      exact le_refl 1
    · have h12 : ¬ (E1 a ∨ E2 a) := fun hc => hc.elim h1 h2
      simp only [ite_eq_right h12, ite_eq_right h1, ite_eq_right h2, add_zero]
      exact le_refl 0

theorem prob_or4_le {α : Type} (d : Dist α) (E1 E2 E3 E4 : α → Prop) :
    prob d (fun a => E1 a ∨ E2 a ∨ E3 a ∨ E4 a) ≤
      prob d E1 + prob d E2 + prob d E3 + prob d E4 := by
  have h1 := prob_or_le d E1 (fun a => E2 a ∨ E3 a ∨ E4 a)
  have h2 := prob_or_le d E2 (fun a => E3 a ∨ E4 a)
  have h3 := prob_or_le d E3 E4
  calc prob d (fun a => E1 a ∨ E2 a ∨ E3 a ∨ E4 a)
      ≤ prob d E1 + prob d (fun a => E2 a ∨ E3 a ∨ E4 a) := h1
    _ ≤ prob d E1 + (prob d E2 + prob d (fun a => E3 a ∨ E4 a)) := add_le_add (le_refl _) h2
    _ ≤ prob d E1 + (prob d E2 + (prob d E3 + prob d E4)) :=
        add_le_add (le_refl _) (add_le_add (le_refl _) h3)
    _ = prob d E1 + prob d E2 + prob d E3 + prob d E4 := by rw [add_assoc, add_assoc]

theorem prob_congr {α : Type} (d : Dist α) {E1 E2 : α → Prop} (h : ∀ a, E1 a ↔ E2 a) :
    prob d E1 = prob d E2 := by
  unfold prob
  refine expect_congr d fun a => ?_
  by_cases h1 : E1 a
  · simp only [ite_eq_left h1, ite_eq_left ((h a).mp h1)]
  · simp only [ite_eq_right h1, ite_eq_right (fun h2 => h1 ((h a).mpr h2))]

theorem prob_eq_zero {α : Type} (d : Dist α) {E : α → Prop} (h : ∀ a, ¬ E a) :
    prob d E = 0 := by
  unfold prob
  calc expect d (fun a => @ite NNQ (E a) (Classical.propDecidable (E a)) 1 0)
      = expect d (fun _ => 0) := expect_congr d fun a => by simp only [ite_eq_right (h a)]
    _ = 0 := expect_zero d

theorem prob_bind_pure {α β : Type} (d : Dist α) (f : α → β) (E : β → Prop) :
    prob (.bind d fun a => .pure (f a)) E = prob d (fun a => E (f a)) := rfl

theorem prob_bind_le {α β : Type} (d : Dist α) (g : α → Dist β) (E : β → Prop) (B : NNQ)
    (h : ∀ a, prob (g a) E ≤ B) : prob (.bind d g) E ≤ B := by
  rw [prob_bind, ← expect_const d B]
  exact expect_le d h

theorem prob_unif_eq {n : Nat} (hn : 0 < n) (P : Nat → Bool) :
    prob (.unif n hn) (fun i => P i.val = true) =
      ofFrac (natSum n fun i => if P i then 1 else 0) n hn := by
  unfold prob expect
  have hsum : sumFin n (fun i => if h : i < n then
        @ite NNQ (P (Fin.mk i h).val = true) (Classical.propDecidable _) 1 0 else 0) =
      sumFin n (fun i => ofFrac (if P i then 1 else 0) 1 (by decide)) := by
    refine sumFin_congr fun i hi => ?_
    simp only [dite_eq_left hi]
    cases hp : P i
    · have hf : ¬ (false = true) := by decide
      simp only [ite_eq_right hf]; rfl
    · simp only [↓reduceIte]; rfl
  rw [hsum, sumFin_ofFrac, divNat_ofFrac, eq_iff]
  grind

theorem prob_unif_map_eq {α : Type} {n : Nat} (hn : 0 < n) (f : Fin n → α)
    (E : α → Prop) (P : Nat → Bool) (hiff : ∀ i : Fin n, E (f i) ↔ P i.val = true) :
    prob (.bind (.unif n hn) fun i => .pure (f i)) E =
      ofFrac (natSum n fun i => if P i then 1 else 0) n hn := by
  rw [prob_bind_pure, prob_congr _ hiff, prob_unif_eq]

/-- Exact union bound over a list of events. -/
theorem prob_exists_list_le {α β : Type} (d : Dist α) (xs : List β) (P : β → α → Prop) (B : NNQ)
    (h : ∀ x ∈ xs, prob d (P x) ≤ B) :
    prob d (fun a => ∃ x ∈ xs, P x a) ≤ ofNat xs.length * B := by
  induction xs with
  | nil =>
    have hz : prob d (fun a => ∃ x ∈ ([] : List β), P x a) = 0 := by
      unfold prob
      calc expect d (fun a => @ite NNQ (∃ x ∈ ([] : List β), P x a) (Classical.propDecidable _) 1 0)
          = expect d (fun _ => 0) := expect_congr d fun a => by
              have hnot : ¬ (∃ x ∈ ([] : List β), P x a) := by simp
              simp only [ite_eq_right hnot]
        _ = 0 := expect_zero d
    rw [hz]
    exact zero_le _
  | cons x xs ih =>
    have hsplit : prob d (fun a => ∃ y ∈ x :: xs, P y a) ≤
        prob d (P x) + prob d (fun a => ∃ y ∈ xs, P y a) := by
      have hmono : prob d (fun a => ∃ y ∈ x :: xs, P y a) ≤
          prob d (fun a => P x a ∨ ∃ y ∈ xs, P y a) :=
        prob_mono d fun a ⟨y, hy, hpy⟩ => by
          rcases List.mem_cons.mp hy with rfl | hmem
          · exact Or.inl hpy
          · exact Or.inr ⟨y, hmem, hpy⟩
      exact le_trans hmono (prob_or_le d _ _)
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    calc prob d (fun a => ∃ y ∈ x :: xs, P y a)
        ≤ prob d (P x) + prob d (fun a => ∃ y ∈ xs, P y a) := hsplit
      _ ≤ B + ofNat xs.length * B := add_le_add hx hxs
      _ = ofNat (xs.length + 1) * B := by
          rw [ofNat_add, right_distrib]
          change B + ofNat xs.length * B = ofNat xs.length * B + 1 * B
          rw [one_mul, add_comm]

/-! ## Uniform cryptographic objects: 32-byte digests, 16-byte secrets, FORS transcripts -/

/-- Convert a natural number `< 2^256` to a 32-byte `Vector UInt8 32`. -/
def beVec32 (N : Nat) : Vector UInt8 32 :=
  ⟨(be N 32).toArray, by simp [be_length]⟩

theorem beVec32_toList (N : Nat) : (beVec32 N).toList = be N 32 := by
  simp [beVec32]

/-- Uniform distribution over all `2^256` 32-byte hash digests (`Vector UInt8 32`). -/
def unifDigestVec : Dist (Vector UInt8 32) :=
  .bind (.unif (2 ^ 256) (Nat.two_pow_pos 256)) fun N => .pure (beVec32 N.val)

/-- Uniform distribution over all `2^128` 16-byte secret values (`Bytes`). -/
def unifSecret : Dist Bytes :=
  .bind (.unif (2 ^ 128) (Nat.two_pow_pos 128)) fun N => .pure (be N.val 16)

private theorem pow256_16 : (256 : Nat) ^ 16 = 2 ^ 128 := by
  rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]

private theorem pow256_32 : (256 : Nat) ^ 32 = 2 ^ 256 := by
  rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]

private theorem pow2_256_split : (2 : Nat) ^ 256 = 2 ^ 128 * 2 ^ 128 := by
  rw [← Nat.pow_add]

private theorem toNat_inj' : ∀ {xs ys : Bytes}, xs.length = ys.length → toNat xs = toNat ys → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => absurd hl (by simp)
  | _ :: _, [], hl, _ => absurd hl (by simp)
  | a :: xs, b :: ys, hl, hteq => by
    have hl' : xs.length = ys.length := by simpa using hl
    simp only [toNat, hl'] at hteq
    have hxs := toNat_lt xs
    have hys := toNat_lt ys
    have hpos : 0 < 256 ^ ys.length := Nat.pow_pos (by decide)
    have hxy : a.toNat = b.toNat := by
      have ha : (a.toNat * 256 ^ ys.length + toNat xs) / 256 ^ ys.length = a.toNat := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (hl' ▸ hxs), Nat.zero_add]
      have hb : (b.toNat * 256 ^ ys.length + toNat ys) / 256 ^ ys.length = b.toNat := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hys, Nat.zero_add]
      rw [← ha, hteq, hb]
    have hbyte : a = b := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hxy)
    subst hbyte
    rw [toNat_inj' hl' (by omega)]

private theorem be_take16_eq_iff (N : Nat) (hN : N < 2 ^ 256) (t : Bytes) (ht : t.length = 16) :
    (be N 32).take 16 = t ↔ N / 2 ^ 128 = toNat t := by
  have hsplit : be N 32 = (be N 32).take 16 ++ (be N 32).drop 16 := (List.take_append_drop 16 _).symm
  have hlen32 : (be N 32).length = 32 := be_length N 32
  have hdlen : ((be N 32).drop 16).length = 16 := by simp [hlen32]
  have htlen : ((be N 32).take 16).length = 16 := by simp [hlen32]
  have htoN : toNat (be N 32) = N := by rw [toNat_be, pow256_32, Nat.mod_eq_of_lt hN]
  have hdiv : N / 2 ^ 128 = toNat ((be N 32).take 16) := by
    have h1 : N = toNat ((be N 32).take 16) * 2 ^ 128 + toNat ((be N 32).drop 16) := by
      calc N = toNat (be N 32) := htoN.symm
        _ = toNat ((be N 32).take 16 ++ (be N 32).drop 16) := by rw [← hsplit]
        _ = toNat ((be N 32).take 16) * 256 ^ ((be N 32).drop 16).length + toNat ((be N 32).drop 16) := toNat_append ..
        _ = toNat ((be N 32).take 16) * 2 ^ 128 + toNat ((be N 32).drop 16) := by rw [hdlen, pow256_16]
    have hlt_drop : toNat ((be N 32).drop 16) < 2 ^ 128 := by
      have := toNat_lt ((be N 32).drop 16); rwa [hdlen, pow256_16] at this
    conv => lhs; rw [h1]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 128), Nat.div_eq_of_lt hlt_drop,
      Nat.zero_add]
  rw [hdiv]
  constructor
  · intro heq; rw [heq]
  · intro hto
    exact toNat_inj' (htlen.trans ht.symm) hto

/-- **Per-query Trunc16 target collision bound**: a uniform 32-byte digest matches any fixed 16-byte
target `t` on its first 16 bytes with probability at most `2^(−128)` (exact equality when `t.length = 16`). -/
theorem prob_unifDigestVec_trunc_le (t : Bytes) :
    prob unifDigestVec (fun v => v.toList.take 16 = t) ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) := by
  by_cases ht : t.length = 16
  · have hiff : ∀ N : Fin (2 ^ 256),
        (beVec32 N.val).toList.take 16 = t ↔ (N.val / 2 ^ 128 == toNat t) = true := fun N => by
      rw [beVec32_toList, beq_iff_eq]
      exact be_take16_eq_iff N.val N.isLt t ht
    have hprob : prob unifDigestVec (fun v => v.toList.take 16 = t) =
        ofFrac (natSum (2 ^ 256) fun N => if N / 2 ^ 128 == toNat t then 1 else 0)
          (2 ^ 256) (Nat.two_pow_pos 256) := by
      unfold unifDigestVec
      exact prob_unif_map_eq (Nat.two_pow_pos 256) (fun N => beVec32 N.val) _ _ hiff
    rw [hprob]
    have hcnt : natSum (2 ^ 256) (fun N => if N / 2 ^ 128 == toNat t then 1 else 0) = 2 ^ 128 := by
      rw [pow2_256_split, natSum_mul_split]
      have hto_lt : toNat t < 2 ^ 128 := by
        have h1 := toNat_lt t
        rwa [ht, pow256_16] at h1
      have hinner : ∀ q < 2 ^ 128,
          natSum (2 ^ 128) (fun r => if (q * 2 ^ 128 + r) / 2 ^ 128 == toNat t then 1 else 0) =
          if q = toNat t then 2 ^ 128 else 0 := by
        intro q _
        have hrew : natSum (2 ^ 128) (fun r => if (q * 2 ^ 128 + r) / 2 ^ 128 == toNat t then 1 else 0) =
            natSum (2 ^ 128) (fun _ => if q = toNat t then 1 else 0) := by
          refine natSum_congr fun r hr => ?_
          have hdiv : (q * 2 ^ 128 + r) / 2 ^ 128 = q := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 128), Nat.div_eq_of_lt hr, Nat.zero_add]
          rw [hdiv]
          by_cases hq : q = toNat t
          · rw [ite_eq_left hq, hq, beq_self_eq_true, ite_eq_left rfl]
          · rw [ite_eq_right hq, beq_false_of_ne hq, ite_eq_right (by decide)]
        rw [hrew, natSum_const]
        by_cases hq : q = toNat t
        · rw [ite_eq_left hq, ite_eq_left hq, Nat.mul_one]
        · rw [ite_eq_right hq, ite_eq_right hq, Nat.mul_zero]
      rw [natSum_congr hinner]
      have hsingle : ∀ n, toNat t < n → natSum n (fun q => if q = toNat t then 2 ^ 128 else 0) = 2 ^ 128 := by
        intro n
        induction n with
        | zero => intro h; omega
        | succ n ihn =>
          intro h
          simp only [natSum]
          by_cases hn : n = toNat t
          · rw [hn]
            have hz : natSum (toNat t) (fun q => if q = toNat t then 2 ^ 128 else 0) =
                natSum (toNat t) (fun _ => 0) :=
              natSum_congr fun q hq => ite_eq_right (Nat.ne_of_lt hq)
            rw [hz, natSum_const, Nat.mul_zero, Nat.zero_add, ite_eq_left rfl]
          · rw [ite_eq_right hn, Nat.add_zero, ihn (by omega)]
      exact hsingle (2 ^ 128) hto_lt
    rw [hcnt, le_iff, Nat.one_mul, pow2_256_split]
    exact Nat.le_refl _
  · have hzero : prob unifDigestVec (fun v => v.toList.take 16 = t) = 0 := by
      unfold unifDigestVec
      rw [prob_bind_pure]
      refine prob_eq_zero _ fun N heq => ?_
      rw [beVec32_toList] at heq
      have hlen := congrArg List.length heq
      simp only [List.length_take, be_length] at hlen
      exact ht hlen.symm
    rw [hzero]
    exact zero_le _

/-- **Per-query secret-guessing bound**: a uniform 16-byte secret equals any fixed `x : Bytes` with
probability at most `2^(−128)`. -/
theorem prob_unifSecret_eq_le (x : Bytes) :
    prob unifSecret (fun s => s = x) ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) := by
  by_cases hx : x.length = 16
  · have hto_lt : toNat x < 2 ^ 128 := by
      have := toNat_lt x; rwa [hx, pow256_16] at this
    have hiff : ∀ N : Fin (2 ^ 128), be N.val 16 = x ↔ (N.val == toNat x) = true := fun N => by
      have hN_lt : N.val < 256 ^ 16 := Nat.lt_of_lt_of_eq N.isLt pow256_16.symm
      rw [beq_iff_eq]
      constructor
      · intro heq
        have h1 := congrArg toNat heq
        rwa [toNat_be, Nat.mod_eq_of_lt hN_lt] at h1
      · intro hval
        have h1 := be_length N.val 16
        have h2 : toNat (be N.val 16) = toNat x := by
          rw [toNat_be, Nat.mod_eq_of_lt hN_lt, hval]
        exact toNat_inj' (h1.trans hx.symm) h2
    have hprob : prob unifSecret (fun s => s = x) =
        ofFrac (natSum (2 ^ 128) fun i => if i == toNat x then 1 else 0)
          (2 ^ 128) (Nat.two_pow_pos 128) := by
      unfold unifSecret
      exact prob_unif_map_eq (Nat.two_pow_pos 128) (fun N => be N.val 16) _ _ hiff
    rw [hprob]
    have hsingle : ∀ n, toNat x < n → natSum n (fun i => if i == toNat x then 1 else 0) = 1 := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ihn =>
        intro h
        simp only [natSum]
        by_cases hn : n = toNat x
        · rw [hn]
          have hz : natSum (toNat x) (fun i => if i == toNat x then 1 else 0) =
              natSum (toNat x) (fun _ => 0) :=
            natSum_congr fun i hi => by rw [beq_false_of_ne (Nat.ne_of_lt hi)]; rfl
          rw [hz, natSum_const, Nat.mul_zero, Nat.zero_add, beq_self_eq_true]
          rfl
        · rw [beq_false_of_ne hn]
          exact ihn (by omega)
    rw [hsingle (2 ^ 128) hto_lt]
    exact le_refl _
  · have hzero : prob unifSecret (fun s => s = x) = 0 := by
      unfold unifSecret
      rw [prob_bind_pure]
      refine prob_eq_zero _ fun N heq => ?_
      have hlen := congrArg List.length heq
      rw [be_length] at hlen
      exact hx hlen.symm
    rw [hzero]
    exact zero_le _

/-- **Per-query Event (d) probability**: a fresh uniform 32-byte digest satisfies `digestHit p opened`
with exact probability `fixedTranscriptProb p opened`. -/
theorem prob_unifDigestVec_digestHit {p : Params} (hv : p.Valid)
    (opened : Nat → Nat → Nat → Bool) :
    prob unifDigestVec (fun v => digestHit p opened v.toList = true) =
      fixedTranscriptProb p opened := by
  unfold unifDigestVec
  rw [prob_unif_map_eq (Nat.two_pow_pos 256) (fun N => beVec32 N.val) _
      (fun N => digestHit p opened (be N 32))
      (fun N => by rw [beVec32_toList])]
  exact fors_fixed_transcript_prob hv opened

/-- Uniform distribution over `k`-tuples of `a`-bit FORS indices (`Nat → Nat` supported on `0 .. k-1`). -/
def unifTuple (T : Nat) (hT : 0 < T) : (k : Nat) → Dist (Nat → Nat)
  | 0 => .pure (fun _ => 0)
  | k + 1 =>
    .bind (unifTuple T hT k) fun xs =>
    .bind (.unif T hT) fun x =>
    .pure (fun i => if i = k then x.val else xs i)

/-- Uniform distribution over `q` independent uniform `(leaf, forsIndices)` signature digest tuples. -/
def unifTranscript (M T : Nat) (hM : 0 < M) (hT : 0 < T) (k : Nat) :
    (q : Nat) → Dist (List (Nat × (Nat → Nat)))
  | 0 => .pure []
  | q + 1 =>
    .bind (.unif M hM) fun ℓ =>
    .bind (unifTuple T hT k) fun xs =>
    .bind (unifTranscript M T hM hT k q) fun tr =>
    .pure ((ℓ.val, xs) :: tr)

private theorem expect_unifTuple_ofFrac (T : Nat) (hT : 0 < T) (d : Nat) (hd : 0 < d) :
    ∀ (k : Nat) (f : (Nat → Nat) → Nat),
      expect (unifTuple T hT k) (fun xs => ofFrac (f xs) d hd) =
        ofFrac (sumTuple T k f) (d * T ^ k) (Nat.mul_pos hd (Nat.pow_pos hT))
  | 0, f => by
    simp only [unifTuple, expect_pure, sumTuple, Nat.pow_zero, Nat.mul_one]
  | k + 1, f => by
    simp only [unifTuple, expect_bind, expect_pure]
    have hinner : ∀ xs : Nat → Nat,
        expect (.unif T hT) (fun x => ofFrac (f (fun i => if i = k then x.val else xs i)) d hd) =
        ofFrac (natSum T fun x => f (fun i => if i = k then x else xs i)) (d * T) (Nat.mul_pos hd hT) := by
      intro xs
      simp only [expect]
      have hcongr : sumFin T (fun i => if h : i < T then
            ofFrac (f (fun j => if j = k then (Fin.mk i h).val else xs j)) d hd else 0) =
          sumFin T (fun i => ofFrac (f (fun j => if j = k then i else xs j)) d hd) :=
        sumFin_congr fun i hi => by simp only [dite_eq_left hi]
      rw [hcongr, sumFin_ofFrac, divNat_ofFrac]
    simp only [hinner, expect_unifTuple_ofFrac T hT (d * T) (Nat.mul_pos hd hT) k]
    rw [eq_iff]
    simp only [sumTuple, Nat.pow_succ]
    grind

private theorem expect_unifTranscript_ofFrac (M T : Nat) (hM : 0 < M) (hT : 0 < T) (k d : Nat) (hd : 0 < d) :
    ∀ (q : Nat) (f : List (Nat × (Nat → Nat)) → Nat),
      expect (unifTranscript M T hM hT k q) (fun tr => ofFrac (f tr) d hd) =
        ofFrac (sumTranscripts M T k q f) (d * (M * T ^ k) ^ q)
          (Nat.mul_pos hd (Nat.pow_pos (Nat.mul_pos hM (Nat.pow_pos hT))))
  | 0, f => by
    simp only [unifTranscript, expect_pure, sumTranscripts, Nat.pow_zero, Nat.mul_one]
  | q + 1, f => by
    simp only [unifTranscript, expect_bind, expect_pure]
    have hstep1 : ∀ (ℓ : Fin M) (xs : Nat → Nat),
        expect (unifTranscript M T hM hT k q) (fun tr => ofFrac (f ((ℓ.val, xs) :: tr)) d hd) =
        ofFrac (sumTranscripts M T k q fun tr => f ((ℓ.val, xs) :: tr)) (d * (M * T ^ k) ^ q)
          (Nat.mul_pos hd (Nat.pow_pos (Nat.mul_pos hM (Nat.pow_pos hT)))) :=
      fun ℓ xs => expect_unifTranscript_ofFrac M T hM hT k d hd q (fun tr => f ((ℓ.val, xs) :: tr))
    simp only [hstep1, expect_unifTuple_ofFrac T hT _ _ k]
    simp only [expect]
    have hcongr : sumFin M (fun i => if h : i < M then
          ofFrac (sumTuple T k fun xs => sumTranscripts M T k q fun tr => f (((Fin.mk i h).val, xs) :: tr))
            (d * (M * T ^ k) ^ q * T ^ k)
            (Nat.mul_pos (Nat.mul_pos hd (Nat.pow_pos (Nat.mul_pos hM (Nat.pow_pos hT)))) (Nat.pow_pos hT)) else 0) =
        sumFin M (fun i =>
          ofFrac (sumTuple T k fun xs => sumTranscripts M T k q fun tr => f ((i, xs) :: tr))
            (d * (M * T ^ k) ^ q * T ^ k)
            (Nat.mul_pos (Nat.mul_pos hd (Nat.pow_pos (Nat.mul_pos hM (Nat.pow_pos hT)))) (Nat.pow_pos hT))) :=
      sumFin_congr fun i hi => by simp only [dite_eq_left hi]
    rw [hcongr, sumFin_ofFrac, divNat_ofFrac, eq_iff]
    simp only [sumTranscripts, Nat.pow_succ]
    grind

/-- **Expected fixed-transcript FORS+C probability over `q` uniform independent signatures** equals
`epsBin q p.h p.a p.k p.z`. -/
theorem expect_unifTranscript_fixedProb (p : Params) (q : Nat) :
    expect (unifTranscript (2 ^ p.h) (2 ^ p.a) (Nat.two_pow_pos p.h) (Nat.two_pow_pos p.a) p.k q)
        (fun tr => fixedTranscriptProb p (trOpened tr)) =
      epsBin q p.h p.a p.k p.z := by
  have h1 : (fun tr => fixedTranscriptProb p (trOpened tr)) =
      fun tr => ofFrac (hitCount (2 ^ p.h) (2 ^ p.a) p.k (trOpened tr))
        (2 ^ (p.k * p.a + p.h + p.z)) (Nat.two_pow_pos _) :=
    funext fun tr => fixedTranscriptProb_eq_hitCount p (trOpened tr)
  rw [h1, expect_unifTranscript_ofFrac]
  rw [← fors_avg_binomial p q, eq_iff]
  grind

end Dist
end Security
end BSlhDsa128
