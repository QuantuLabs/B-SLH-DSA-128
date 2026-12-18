import Fv.Security.Extraction
import Fv.Security.Rat

/-! # Counting bound for FORS+C subset hits (Item 2)

For a fixed signing transcript, the fraction of 32-byte digests (equivalently, `(k·a + h + z)`-bit
digest prefixes read by `Fv.verify`) satisfying Event (d) — `zeroOK` and every FORS index `x_i` already
opened in tree `i` at hypertree leaf `idx` — is exact:

    Σ_{ℓ < 2^h} 2^(−h) · (∏_{i < k} |S_{ℓ, i}| / 2^a) · 2^(−z).

Averaged uniformly over all `(2^(k·a + h))^q` transcripts of `q` independent uniform signatures, this
fraction equals the exact Binomial formula:

    epsBin(q, h, a, k, z) = 2^(−z) · Σ_{g = 0}^q C(q, g) · (2^(−h))^g · (1 − 2^(−h))^(q − g)
                                     · (1 − (1 − 2^(−a))^g)^k.

The Poisson approximation of `docs/SECURITY.md` and `tools/params.py` is NOT a universal upper bound on
`epsBin` (proved by the counterexample `q = 2, h = 1, a = 1, k = 1, z = 0`, where `epsBin = 7/16 > 19/48 >
1 − e^(−1/2) = epsPois`). Instead, we prove an unconditional, exact algebraic upper bound via Stirling
numbers of the second kind `S(k, j)` (the Touchard polynomial `E_{Z ~ Pois(q/2^h)}[Z^k]`):

    epsBin(q, h, a, k, z) ≤ epsTouchard(q, h, a, k, z)
                          = 2^(−z − k·a) · Σ_{j = 0}^k S(k, j) · (q / 2^h)^j.

This bound holds for all parameters with no side conditions, agrees within 0.0007 bits on all seven
production parameter sets of `verify/src/sets.rs`, and is decidable in the Lean kernel. -/

namespace Fv
namespace Security

open NNQ

/-! ## Elementary combinatorics: binomial coefficients, falling factorials, Stirling numbers -/

/-- Binomial coefficient `C(n, k)`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, 0, h => absurd h (by omega)
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => absurd h (by omega)
  | n + 1, k + 1, h => by
    simp only [choose, choose_eq_zero_of_lt (by omega : n < k),
      choose_eq_zero_of_lt (by omega : n < k + 1)]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [choose, choose_self n, choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.add_zero]

theorem choose_succ_mul : ∀ (n k : Nat), choose (n + 1) (k + 1) * (k + 1) = (n + 1) * choose n k
  | 0, 0 => by decide
  | 0, k + 1 => by simp [choose]
  | n + 1, 0 => by
    simp only [choose, choose_zero_right]
    induction n with
    | zero => decide
    | succ n ih =>
      simp only [choose, choose_zero_right] at ih ⊢
      omega
  | n + 1, k + 1 => by
    have h1 := choose_succ_mul n k
    have h2 := choose_succ_mul n (k + 1)
    have hrec1 : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
    have hrec2 : choose (n + 2) (k + 2) = choose (n + 1) (k + 1) + choose (n + 1) (k + 2) := rfl
    calc choose (n + 2) (k + 2) * (k + 2)
        = choose (n + 1) (k + 1) * (k + 2) + choose (n + 1) (k + 2) * (k + 2) := by
            rw [hrec2, Nat.add_mul]
      _ = choose (n + 1) (k + 1) * (k + 1) + choose (n + 1) (k + 1) +
            choose (n + 1) (k + 2) * (k + 2) := by
            rw [Nat.mul_succ]
      _ = (n + 1) * choose n k + (choose n k + choose n (k + 1)) +
            (n + 1) * choose n (k + 1) := by
            rw [h1, h2, hrec1]
      _ = (n + 2) * choose (n + 1) (k + 1) := by
            rw [hrec1]; grind

/-- Falling factorial `fall n j = n · (n − 1) · … · (n − j + 1)`. -/
def fall : Nat → Nat → Nat
  | _, 0 => 1
  | n, j + 1 => (n - j) * fall n j

theorem fall_eq_zero_of_lt : ∀ {n j : Nat}, n < j → fall n j = 0
  | _, 0, h => absurd h (by omega)
  | n, j + 1, h => by
    by_cases he : n ≤ j
    · simp [fall, Nat.sub_eq_zero_of_le he]
    · simp [fall, fall_eq_zero_of_lt (by omega : n < j)]

theorem fall_succ_left : ∀ (n j : Nat), fall (n + 1) (j + 1) = (n + 1) * fall n j
  | _, 0 => by simp [fall]
  | n, j + 1 => by
    have ih := fall_succ_left n j
    show (n + 1 - (j + 1)) * fall (n + 1) (j + 1) = (n + 1) * ((n - j) * fall n j)
    rw [ih, show n + 1 - (j + 1) = n - j by omega]
    grind

theorem mul_fall (g j : Nat) : g * fall g j = fall g (j + 1) + j * fall g j := by
  by_cases h : j ≤ g
  · simp only [fall]
    rw [← Nat.add_mul, Nat.sub_add_cancel h]
  · have hlt : g < j := by omega
    rw [fall_eq_zero_of_lt hlt, fall_eq_zero_of_lt (by omega : g < j + 1)]
    simp

theorem fall_le_pow (q : Nat) : ∀ j : Nat, fall q j ≤ q ^ j
  | 0 => Nat.le_refl 1
  | j + 1 => by
    simp only [fall, Nat.pow_succ]
    rw [Nat.mul_comm (q ^ j) q]
    exact Nat.mul_le_mul (Nat.sub_le q j) (fall_le_pow q j)

theorem choose_mul_fall : ∀ (j q g : Nat), j ≤ g → g ≤ q →
    choose q g * fall g j = fall q j * choose (q - j) (g - j)
  | 0, q, g, _, _ => by simp [fall]
  | j + 1, 0, g, hjg, hgq => by omega
  | j + 1, q + 1, 0, hjg, _ => by omega
  | j + 1, q + 1, g + 1, hjg, hgq => by
    have h1 := choose_succ_mul q g
    have h2 := choose_mul_fall j q g (by omega) (by omega)
    have h3 : fall (g + 1) (j + 1) = (g + 1) * fall g j := fall_succ_left g j
    have h4 : fall (q + 1) (j + 1) = (q + 1) * fall q j := fall_succ_left q j
    have h5 : q + 1 - (j + 1) = q - j := by omega
    have h6 : g + 1 - (j + 1) = g - j := by omega
    rw [h3, h4, h5, h6, ← Nat.mul_assoc, h1, Nat.mul_assoc, h2, Nat.mul_assoc]

/-- Stirling numbers of the second kind `S(n, j)`. -/
def stirling2 : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, j + 1 => (j + 1) * stirling2 n (j + 1) + stirling2 n j

theorem stirling2_eq_zero_of_lt : ∀ {n j : Nat}, n < j → stirling2 n j = 0
  | 0, 0, h => absurd h (by omega)
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => absurd h (by omega)
  | n + 1, j + 1, h => by
    simp only [stirling2, stirling2_eq_zero_of_lt (by omega : n < j + 1),
      stirling2_eq_zero_of_lt (by omega : n < j), Nat.mul_zero, Nat.add_zero]

private theorem natSum_succ_shift (n : Nat) (f : Nat → Nat) :
    natSum (n + 1) f = f 0 + natSum n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [natSum]
  | succ n ih =>
    rw [natSum, ih, natSum, Nat.add_assoc]

/-- Power-to-falling-factorial expansion: `g^k = ∑_{j=0}^k S(k, j) · fall(g, j)`. -/
theorem pow_eq_stirling2_fall (g : Nat) : ∀ k : Nat,
    g ^ k = natSum (k + 1) (fun j => stirling2 k j * fall g j)
  | 0 => by simp [natSum, stirling2, fall]
  | k + 1 => by
    have ih := pow_eq_stirling2_fall g k
    rw [Nat.pow_succ, Nat.mul_comm (g ^ k) g, ih, ← natSum_mul_left]
    have hstep : natSum (k + 1) (fun j => g * (stirling2 k j * fall g j)) =
        natSum (k + 1) (fun j => stirling2 k j * fall g (j + 1)) +
        natSum (k + 1) (fun j => j * stirling2 k j * fall g j) := by
      rw [← natSum_add]
      refine natSum_congr fun j _ => ?_
      have hmf := mul_fall g j
      calc g * (stirling2 k j * fall g j)
          = stirling2 k j * (g * fall g j) := by grind
        _ = stirling2 k j * (fall g (j + 1) + j * fall g j) := by rw [hmf]
        _ = stirling2 k j * fall g (j + 1) + j * stirling2 k j * fall g j := by grind
    rw [hstep]
    rw [natSum_succ_shift (k + 1) (fun j => stirling2 (k + 1) j * fall g j)]
    simp only [stirling2, Nat.zero_mul, Nat.zero_add]
    have hsplit : natSum (k + 1) (fun i => ((i + 1) * stirling2 k (i + 1) + stirling2 k i) * fall g (i + 1)) =
        natSum (k + 1) (fun i => (i + 1) * stirling2 k (i + 1) * fall g (i + 1)) +
        natSum (k + 1) (fun i => stirling2 k i * fall g (i + 1)) := by
      rw [← natSum_add]
      refine natSum_congr fun i _ => Nat.add_mul ..
    rw [hsplit, Nat.add_comm]
    congr 1
    have hshift2 : natSum (k + 1) (fun j => j * stirling2 k j * fall g j) =
        natSum k (fun i => (i + 1) * stirling2 k (i + 1) * fall g (i + 1)) := by
      rw [natSum_succ_shift]
      simp
    rw [hshift2]
    simp only [natSum, stirling2_eq_zero_of_lt (Nat.lt_succ_self k), Nat.mul_zero, Nat.zero_mul,
      Nat.add_zero]

/-- Binomial theorem for `(1 + (M - 1))^n = M^n` when `1 ≤ M`. -/
theorem binom_sum_one_add (M : Nat) (hM : 1 ≤ M) : ∀ n : Nat,
    natSum (n + 1) (fun g => choose n g * (M - 1) ^ (n - g)) = M ^ n
  | 0 => by simp [natSum, choose]
  | n + 1 => by
    have ih := binom_sum_one_add M hM n
    have hMmul : M ^ n * M = M ^ n + M ^ n * (M - 1) := by
      calc M ^ n * M = M ^ n * (1 + (M - 1)) := by rw [Nat.add_sub_of_le hM]
        _ = M ^ n + M ^ n * (M - 1) := by rw [Nat.mul_add, Nat.mul_one]
    rw [Nat.pow_succ, hMmul, ← ih, ← natSum_mul_right]
    rw [natSum_succ_shift (n + 1)]
    simp only [choose_zero_right, Nat.sub_zero, Nat.one_mul]
    have htail : natSum (n + 1) (fun i => choose (n + 1) (i + 1) * (M - 1) ^ (n + 1 - (i + 1))) =
        natSum (n + 1) (fun i => choose n i * (M - 1) ^ (n - i)) +
        natSum (n + 1) (fun i => choose n (i + 1) * (M - 1) ^ (n - i)) := by
      rw [← natSum_add]
      refine natSum_congr fun i _ => by
        simp only [choose, show n + 1 - (i + 1) = n - i by omega, Nat.add_mul]
    rw [htail]
    have htail2 : (M - 1) ^ (n + 1) + natSum (n + 1) (fun i => choose n (i + 1) * (M - 1) ^ (n - i)) =
        natSum (n + 1) (fun g => choose n g * (M - 1) ^ (n - g) * (M - 1)) := by
      rw [natSum_succ_shift n (fun g => choose n g * (M - 1) ^ (n - g) * (M - 1))]
      simp only [choose_zero_right, Nat.sub_zero, Nat.one_mul, ← Nat.pow_succ]
      congr 1
      simp only [natSum, choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.zero_mul, Nat.add_zero]
      refine natSum_congr fun i hi => ?_
      have hsub : n - i = (n - (i + 1)) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_assoc]
    omega

/-- Exact `j`-th falling-factorial moment of `Bin(q, 1/M)` cleared of denominators. -/
theorem binom_fall_moment (M : Nat) (hM : 1 ≤ M) (q j : Nat) :
    natSum (q + 1) (fun g => choose q g * (M - 1) ^ (q - g) * fall g j) =
      fall q j * M ^ (q - j) := by
  by_cases hj : j ≤ q
  · have hsplit : ∀ m : Nat, m ≤ q + 1 →
        natSum m (fun g => choose q g * (M - 1) ^ (q - g) * fall g j) =
        if m ≤ j then 0
        else natSum (m - j) (fun r => choose q (r + j) * (M - 1) ^ (q - (r + j)) * fall (r + j) j) := by
      intro m
      induction m with
      | zero => intro _; simp [natSum]
      | succ m ih =>
        intro hm
        have ih' := ih (by omega)
        simp only [natSum, ih']
        by_cases hmj : m + 1 ≤ j
        · rw [ite_eq_left (by omega : m ≤ j), ite_eq_left hmj, Nat.zero_add,
            fall_eq_zero_of_lt (by omega : m < j), Nat.mul_zero]
        · by_cases hm_eq : m = j
          · subst hm_eq
            rw [ite_eq_left (Nat.le_refl m), ite_eq_right (by omega), Nat.zero_add]
            have hsub : m + 1 - m = 1 := by omega
            rw [hsub]
            simp [natSum]
          · rw [ite_eq_right (by omega), ite_eq_right hmj]
            have hsub : m + 1 - j = (m - j) + 1 := by omega
            have hadd : m - j + j = m := by omega
            rw [hsub, natSum, hadd]
    have hq := hsplit (q + 1) (Nat.le_refl _)
    rw [ite_eq_right (by omega : ¬ q + 1 ≤ j)] at hq
    rw [hq, show q + 1 - j = (q - j) + 1 by omega]
    have hrew : natSum (q - j + 1) (fun r => choose q (r + j) * (M - 1) ^ (q - (r + j)) * fall (r + j) j) =
        natSum (q - j + 1) (fun r => fall q j * (choose (q - j) r * (M - 1) ^ (q - j - r))) := by
      refine natSum_congr fun r hr => ?_
      have hcf := choose_mul_fall j q (r + j) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hcf
      have hsub : q - (r + j) = q - j - r := by omega
      rw [hsub]
      calc choose q (r + j) * (M - 1) ^ (q - j - r) * fall (r + j) j
          = (choose q (r + j) * fall (r + j) j) * (M - 1) ^ (q - j - r) := by grind
        _ = (fall q j * choose (q - j) r) * (M - 1) ^ (q - j - r) := by rw [hcf]
        _ = fall q j * (choose (q - j) r * (M - 1) ^ (q - j - r)) := by grind
    rw [hrew, natSum_mul_left, binom_sum_one_add M hM (q - j)]
  · have hlt : q < j := by omega
    rw [fall_eq_zero_of_lt hlt, Nat.zero_mul]
    have hz : natSum (q + 1) (fun g => choose q g * (M - 1) ^ (q - g) * fall g j) =
        natSum (q + 1) (fun _ => 0) :=
      natSum_congr fun g hg => by rw [fall_eq_zero_of_lt (by omega : g < j), Nat.mul_zero]
    rw [hz, natSum_const, Nat.mul_zero]

/-- Elementary Bernoulli inequality in `Nat`: `T · (T^g − (T − 1)^g) ≤ g · T^g` for `1 ≤ T`. -/
theorem bernoulli_pow_sub (T : Nat) (hT : 1 ≤ T) : ∀ g : Nat,
    T * (T ^ g - (T - 1) ^ g) ≤ g * T ^ g
  | 0 => by simp
  | g + 1 => by
    have ih := bernoulli_pow_sub T hT g
    have hpow_le : (T - 1) ^ g ≤ T ^ g := Nat.pow_le_pow_left (Nat.sub_le T 1) g
    have hstep : T ^ (g + 1) - (T - 1) ^ (g + 1) =
        T * (T ^ g - (T - 1) ^ g) + (T - 1) ^ g := by
      have hle2 : (T - 1) ^ (g + 1) ≤ T ^ (g + 1) := Nat.pow_le_pow_left (Nat.sub_le T 1) (g + 1)
      have h1 : T ^ (g + 1) = T * T ^ g := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2 : (T - 1) ^ (g + 1) = (T - 1) * (T - 1) ^ g := by rw [Nat.pow_succ, Nat.mul_comm]
      have h3 : T * (T - 1) ^ g = (T - 1) * (T - 1) ^ g + (T - 1) ^ g := by
        calc T * (T - 1) ^ g = ((T - 1) + 1) * (T - 1) ^ g := by rw [Nat.sub_add_cancel hT]
          _ = (T - 1) * (T - 1) ^ g + (T - 1) ^ g := by rw [Nat.add_mul, Nat.one_mul]
      have h4 : T * (T ^ g - (T - 1) ^ g) + T * (T - 1) ^ g = T * T ^ g := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hpow_le]
      omega
    rw [hstep, Nat.mul_add, Nat.pow_succ]
    have h1 : T * (T * (T ^ g - (T - 1) ^ g)) ≤ T * (g * T ^ g) := Nat.mul_le_mul_left T ih
    have h2 : T * (T - 1) ^ g ≤ T * T ^ g := Nat.mul_le_mul_left T hpow_le
    have h3 : T * (g * T ^ g) + T * T ^ g = (g + 1) * (T ^ g * T) := by grind
    omega

/-! ## Part 2A: Exact fixed-transcript FORS+C counting on 32-byte digests -/

/-- Cardinality `|S_{ℓ, i}|` of the opened FORS leaf set in tree `i` at hypertree leaf `ℓ`. -/
def openedCard (T : Nat) (opened : Nat → Nat → Nat → Bool) (ℓ i : Nat) : Nat :=
  natSum T fun x => if opened ℓ i x then 1 else 0

/-- Exact count of `(x_0, ..., x_{k-1}, ℓ)` tuples hitting the opened sets:
`Σ_{ℓ < M} ∏_{i < k} |S_{ℓ, i}|`. -/
def hitCount (M T k : Nat) (opened : Nat → Nat → Nat → Bool) : Nat :=
  natSum M fun ℓ => natProd k fun i => openedCard T opened ℓ i

/-- Fixed-transcript Event (d) predicate on a 32-byte digest `dg`: `zeroOK` holds and every FORS index
`x_i` is in the opened set at `leafIndex p dg`. -/
def digestHit (p : Params) (opened : Nat → Nat → Nat → Bool) (dg : Bytes) : Bool :=
  zeroOK p dg && (List.range p.k).all fun i => opened (leafIndex p dg) i (forsIndex p dg i)

/-- The opened-set indicator induced by a concrete signing transcript `qs`. -/
def openedOfTranscript [HashModel] (p : Params) (seed skSeed : Bytes) (qs : List SignRecord)
    (ℓ i x : Nat) : Bool :=
  qs.any fun e => e.leaf p seed skSeed == ℓ && forsIndex p (e.digest p seed skSeed) i == x

theorem openedOfTranscript_iff [HashModel] (p : Params) (seed skSeed : Bytes) (qs : List SignRecord)
    (ℓ i x : Nat) :
    openedOfTranscript p seed skSeed qs ℓ i x = true ↔ ForsOpened p seed skSeed qs ℓ i x := by
  simp [openedOfTranscript, ForsOpened]

theorem digestHit_iff [HashModel] (p : Params) (seed skSeed : Bytes) (qs : List SignRecord) (dg : Bytes) :
    digestHit p (openedOfTranscript p seed skSeed qs) dg = true ↔
      zeroOK p dg = true ∧ ∀ i < p.k, ForsOpened p seed skSeed qs (leafIndex p dg) i (forsIndex p dg i) := by
  simp only [digestHit, Bool.and_eq_true, List.all_eq_true, List.mem_range, openedOfTranscript_iff]

/-- Exact fixed-transcript probability in `NNQ`:
`Σ_{ℓ < 2^h} 2^(−h) · (∏_{i < k} |S_{ℓ, i}| / 2^a) · 2^(−z)`. -/
def fixedTranscriptProb (p : Params) (opened : Nat → Nat → Nat → Bool) : NNQ :=
  sumFin (2 ^ p.h) fun ℓ =>
    ofFrac 1 (2 ^ p.h) (Nat.two_pow_pos _) *
      (prodFin p.k fun i => ofFrac (openedCard (2 ^ p.a) opened ℓ i) (2 ^ p.a) (Nat.two_pow_pos _)) *
      ofFrac 1 (2 ^ p.z) (Nat.two_pow_pos _)

theorem fixedTranscriptProb_eq_hitCount (p : Params) (opened : Nat → Nat → Nat → Bool) :
    fixedTranscriptProb p opened =
      ofFrac (hitCount (2 ^ p.h) (2 ^ p.a) p.k opened) (2 ^ (p.k * p.a + p.h + p.z)) (Nat.two_pow_pos _) := by
  unfold fixedTranscriptProb hitCount
  have hterm : ∀ ℓ < 2 ^ p.h,
      ofFrac 1 (2 ^ p.h) (Nat.two_pow_pos _) *
        (prodFin p.k fun i => ofFrac (openedCard (2 ^ p.a) opened ℓ i) (2 ^ p.a) (Nat.two_pow_pos _)) *
        ofFrac 1 (2 ^ p.z) (Nat.two_pow_pos _) =
      ofFrac (natProd p.k fun i => openedCard (2 ^ p.a) opened ℓ i)
        (2 ^ (p.k * p.a + p.h + p.z)) (Nat.two_pow_pos _) := by
    intro ℓ _
    rw [prodFin_ofFrac, mul_ofFrac, mul_ofFrac, eq_iff]
    have hpow : (2 ^ p.a) ^ p.k = 2 ^ (p.k * p.a) := by rw [← Nat.pow_mul, Nat.mul_comm]
    rw [hpow, Nat.pow_add, Nat.pow_add]
    grind
  rw [sumFin_congr hterm, sumFin_ofFrac]

/-- Decomposition of `natSum (A * B)` into nested sums over quotient and remainder. -/
theorem natSum_mul_split (A B : Nat) (f : Nat → Nat) :
    natSum (A * B) f = natSum A fun q => natSum B fun r => f (q * B + r) := by
  induction A with
  | zero => simp [natSum]
  | succ A ih =>
    rw [Nat.succ_mul]
    have hadd : ∀ m n : Nat, natSum (m + n) f = natSum m f + natSum n (fun r => f (m + r)) := by
      intro m n
      induction n with
      | zero => simp [natSum]
      | succ n ihn => rw [Nat.add_succ, natSum, ihn, natSum, Nat.add_assoc]
    rw [hadd, ih, natSum]

private theorem natSum_zero_mod (A B : Nat) (hB : 0 < B) (f : Nat → Nat) :
    natSum (A * B) (fun u => if u % B = 0 then f (u / B) else 0) = natSum A f := by
  rw [natSum_mul_split]
  refine natSum_congr fun q _ => ?_
  cases B with
  | zero => omega
  | succ B' =>
    rw [natSum_succ_shift]
    have h0 : (q * (B' + 1) + 0) % (B' + 1) = 0 := by simp
    have hd0 : (q * (B' + 1) + 0) / (B' + 1) = q := by
      rw [Nat.add_zero, Nat.mul_div_cancel _ (Nat.succ_pos B')]
    rw [ite_eq_left h0, hd0]
    have hrest : natSum B' (fun i => if (q * (B' + 1) + (i + 1)) % (B' + 1) = 0 then
        f ((q * (B' + 1) + (i + 1)) / (B' + 1)) else 0) = natSum B' (fun _ => 0) := by
      refine natSum_congr fun i hi => ?_
      have hmod : (q * (B' + 1) + (i + 1)) % (B' + 1) = i + 1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [ite_eq_right (by omega)]
    rw [hrest, natSum_const, Nat.mul_zero, Nat.add_zero]

private theorem list_all_congr {α} {p q : α → Bool} : ∀ {l : List α},
    (∀ a ∈ l, p a = q a) → l.all p = l.all q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.all_cons, h a (List.mem_cons_self ..),
      list_all_congr (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- Counting base-`T` `k`-tuples whose digits satisfy `P i d_i`. -/
private theorem count_base_T_tuples (T : Nat) (hT : 0 < T) (P : Nat → Nat → Bool) :
    ∀ k : Nat,
      natSum (T ^ k) (fun c =>
        if (List.range k).all (fun i => P i (c / T ^ (k - 1 - i) % T)) then 1 else 0) =
      natProd k (fun i => natSum T (fun x => if P i x then 1 else 0))
  | 0 => by simp [natSum, natProd]
  | k + 1 => by
    have ih := count_base_T_tuples T hT P k
    rw [Nat.pow_succ, natSum_mul_split, natProd, ← ih, ← natSum_mul_right]
    refine natSum_congr fun q _ => ?_
    rw [← natSum_mul_left]
    refine natSum_congr fun r hr => ?_
    have hall : (List.range (k + 1)).all (fun i => P i ((q * T + r) / T ^ (k - i) % T)) =
        ((List.range k).all (fun i => P i (q / T ^ (k - 1 - i) % T)) && P k r) := by
      rw [List.range_succ, List.all_append]
      simp only [List.all_cons, List.all_nil, Bool.and_true, Nat.sub_self, Nat.pow_zero, Nat.div_one]
      have hlast : (q * T + r) % T = r := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
      rw [hlast]
      refine congrArg (· && P k r) (list_all_congr fun i hi => ?_)
      rw [List.mem_range] at hi
      have hexp : k - i = 1 + (k - 1 - i) := by omega
      rw [hexp, Nat.pow_add, Nat.pow_one, ← Nat.div_div_eq_div_mul]
      have hdiv : (q * T + r) / T = q := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hT, Nat.div_eq_of_lt hr, Nat.zero_add]
      rw [hdiv]
    simp only [Nat.add_sub_cancel, hall]
    cases (List.range k).all (fun i => P i (q / T ^ (k - 1 - i) % T)) <;> cases P k r <;> simp

/-- **Exact fixed-transcript counting theorem over all `2^256` 32-byte digests**:
for any valid `p` and any opened-leaf table `opened`, the exact count of 32-byte digests `be N 32`
(`N < 2^256`) satisfying `digestHit p opened (be N 32) = true` is
`2^(256 − (k·a + h + z)) · Σ_{ℓ < 2^h} ∏_{i < k} |S_{ℓ, i}|`. -/
theorem fors_fixed_transcript_count_32 {p : Params} (hv : p.Valid)
    (opened : Nat → Nat → Nat → Bool) :
    natSum (2 ^ 256) (fun N => if digestHit p opened (be N 32) then 1 else 0) =
      2 ^ (256 - (p.k * p.a + p.h + p.z)) * hitCount (2 ^ p.h) (2 ^ p.a) p.k opened := by
  have hbits := hv.bits_le
  let m := p.k * p.a + p.h + p.z
  change natSum (2 ^ 256) _ = 2 ^ (256 - m) * hitCount (2 ^ p.h) (2 ^ p.a) p.k opened
  have h256 : 2 ^ 256 = 2 ^ m * 2 ^ (256 - m) := by rw [← Nat.pow_add, Nat.add_sub_of_le hbits]
  have hpow256 : (256 : Nat) ^ 32 = 2 ^ 256 := by decide
  rw [h256, natSum_mul_split]
  have hfiber : ∀ u < 2 ^ m, ∀ r < 2 ^ (256 - m),
      digestHit p opened (be (u * 2 ^ (256 - m) + r) 32) =
      ((u % 2 ^ p.z == 0) &&
        (List.range p.k).all fun i =>
          opened (u / 2 ^ p.z % 2 ^ p.h) i
            (u / 2 ^ (p.h + p.z) / (2 ^ p.a) ^ (p.k - 1 - i) % 2 ^ p.a)) := by
    intro u hu r hr
    have hNlt : u * 2 ^ (256 - m) + r < 2 ^ 256 := by
      have h1 : u * 2 ^ (256 - m) + r < (u + 1) * 2 ^ (256 - m) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (u + 1) * 2 ^ (256 - m) ≤ 2 ^ m * 2 ^ (256 - m) :=
        Nat.mul_le_mul_right _ hu
      omega
    have htoNat : toNat (be (u * 2 ^ (256 - m) + r) 32) = u * 2 ^ (256 - m) + r := by
      rw [toNat_be, hpow256, Nat.mod_eq_of_lt hNlt]
    have hlen : (be (u * 2 ^ (256 - m) + r) 32).length = 32 := be_length _ 32
    have hbits_u : bitsAt (be (u * 2 ^ (256 - m) + r) 32) 0 m = u := by
      unfold bitsAt
      rw [hlen, htoNat, show 8 * 32 - 0 - m = 256 - m by omega,
        Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hr, Nat.zero_add, Nat.mod_eq_of_lt hu]
    have hzero : zeroOK p (be (u * 2 ^ (256 - m) + r) 32) = (u % 2 ^ p.z == 0) := by
      unfold zeroOK
      have hw := bitsAt_window (be (u * 2 ^ (256 - m) + r) 32) 0 m 0 p.z (by omega) (by rw [hlen]; omega)
      rw [hbits_u, Nat.pow_zero, Nat.div_one, show 0 + m - 0 - p.z = p.k * p.a + p.h by omega] at hw
      rw [← hw]
    have hleaf : leafIndex p (be (u * 2 ^ (256 - m) + r) 32) = u / 2 ^ p.z % 2 ^ p.h := by
      unfold leafIndex
      have hw := bitsAt_window (be (u * 2 ^ (256 - m) + r) 32) 0 m p.z p.h (by omega) (by rw [hlen]; omega)
      rw [hbits_u, show 0 + m - p.z - p.h = p.k * p.a by omega] at hw
      exact hw.symm
    unfold digestHit
    rw [hzero, hleaf]
    refine congrArg ((u % 2 ^ p.z == 0) && ·) (list_all_congr fun i hi => ?_)
    rw [List.mem_range] at hi
    have hfi : forsIndex p (be (u * 2 ^ (256 - m) + r) 32) i =
        u / 2 ^ (p.h + p.z) / (2 ^ p.a) ^ (p.k - 1 - i) % 2 ^ p.a := by
      unfold forsIndex
      have hmul_le : (i + 1) * p.a ≤ p.k * p.a := Nat.mul_le_mul_right _ hi
      have hk_split : (p.k - 1 - i) * p.a + p.a + i * p.a = p.k * p.a := by
        have hk : p.k = (p.k - 1 - i) + 1 + i := by omega
        conv => rhs; rw [hk]
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have hw := bitsAt_window (be (u * 2 ^ (256 - m) + r) 32) 0 m
        ((p.k - 1 - i) * p.a + (p.h + p.z)) p.a (by omega) (by rw [hlen]; omega)
      rw [hbits_u, show 0 + m - ((p.k - 1 - i) * p.a + (p.h + p.z)) - p.a = i * p.a by omega,
        Nat.add_comm ((p.k - 1 - i) * p.a) (p.h + p.z), Nat.pow_add, ← Nat.div_div_eq_div_mul,
        Nat.mul_comm (p.k - 1 - i) p.a, Nat.pow_mul] at hw
      exact hw.symm
    rw [hfi]
  have hconst : natSum (2 ^ m) (fun u => natSum (2 ^ (256 - m)) (fun r =>
      if digestHit p opened (be (u * 2 ^ (256 - m) + r) 32) then 1 else 0)) =
      2 ^ (256 - m) * natSum (2 ^ m) (fun u =>
        if ((u % 2 ^ p.z == 0) &&
            (List.range p.k).all fun i =>
              opened (u / 2 ^ p.z % 2 ^ p.h) i
                (u / 2 ^ (p.h + p.z) / (2 ^ p.a) ^ (p.k - 1 - i) % 2 ^ p.a)) then 1 else 0) := by
    rw [← natSum_mul_left]
    refine natSum_congr fun u hu => ?_
    have hin : natSum (2 ^ (256 - m)) (fun r =>
        if digestHit p opened (be (u * 2 ^ (256 - m) + r) 32) then 1 else 0) =
        natSum (2 ^ (256 - m)) (fun _ =>
          if ((u % 2 ^ p.z == 0) &&
            (List.range p.k).all fun i =>
              opened (u / 2 ^ p.z % 2 ^ p.h) i
                (u / 2 ^ (p.h + p.z) / (2 ^ p.a) ^ (p.k - 1 - i) % 2 ^ p.a)) then 1 else 0) :=
      natSum_congr fun r hr => by rw [hfiber u hu r hr]
    rw [hin, natSum_const]
  rw [hconst]
  congr 1
  -- Strip the z zero bits
  have hm_split : 2 ^ m = 2 ^ (p.k * p.a + p.h) * 2 ^ p.z := by
    dsimp only [m]; rw [Nat.pow_add]
  rw [hm_split]
  have hzero_rew : natSum (2 ^ (p.k * p.a + p.h) * 2 ^ p.z) (fun u =>
      if ((u % 2 ^ p.z == 0) &&
          (List.range p.k).all fun i =>
            opened (u / 2 ^ p.z % 2 ^ p.h) i
              (u / 2 ^ (p.h + p.z) / (2 ^ p.a) ^ (p.k - 1 - i) % 2 ^ p.a)) then 1 else 0) =
      natSum (2 ^ (p.k * p.a + p.h) * 2 ^ p.z) (fun u =>
        if u % 2 ^ p.z = 0 then
          (if (List.range p.k).all (fun i =>
              opened (u / 2 ^ p.z % 2 ^ p.h) i
                (u / 2 ^ p.z / 2 ^ p.h / (2 ^ p.a) ^ (p.k - 1 - i) % 2 ^ p.a)) then 1 else 0)
        else 0) := by
    refine natSum_congr fun u _ => ?_
    rw [Nat.pow_add, Nat.mul_comm (2 ^ p.h) (2 ^ p.z), ← Nat.div_div_eq_div_mul]
    by_cases hz : u % 2 ^ p.z = 0
    · simp [hz]
    · simp [hz]
  rw [hzero_rew, natSum_zero_mod (2 ^ (p.k * p.a + p.h)) (2 ^ p.z) (Nat.two_pow_pos p.z)
    (fun v => if (List.range p.k).all (fun i =>
      opened (v % 2 ^ p.h) i (v / 2 ^ p.h / (2 ^ p.a) ^ (p.k - 1 - i) % 2 ^ p.a)) then 1 else 0)]
  -- Split off leaf idx < 2^h and the k FORS indices
  rw [Nat.pow_add, natSum_mul_split, natSum_swap]
  unfold hitCount
  refine natSum_congr fun ℓ hℓ => ?_
  have hrew2 : natSum (2 ^ (p.k * p.a)) (fun c =>
      if (List.range p.k).all (fun i =>
          opened ((c * 2 ^ p.h + ℓ) % 2 ^ p.h) i
            ((c * 2 ^ p.h + ℓ) / 2 ^ p.h / (2 ^ p.a) ^ (p.k - 1 - i) % 2 ^ p.a)) then 1 else 0) =
      natSum ((2 ^ p.a) ^ p.k) (fun c =>
        if (List.range p.k).all (fun i =>
            opened ℓ i (c / (2 ^ p.a) ^ (p.k - 1 - i) % 2 ^ p.a)) then 1 else 0) := by
    have hpk : 2 ^ (p.k * p.a) = (2 ^ p.a) ^ p.k := by rw [← Nat.pow_mul, Nat.mul_comm]
    rw [hpk]
    refine natSum_congr fun c _ => ?_
    have hmod : (c * 2 ^ p.h + ℓ) % 2 ^ p.h = ℓ := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hℓ]
    have hdiv : (c * 2 ^ p.h + ℓ) / 2 ^ p.h = c := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos p.h),
        Nat.div_eq_of_lt hℓ, Nat.zero_add]
    rw [hmod, hdiv]
  rw [hrew2, count_base_T_tuples (2 ^ p.a) (Nat.two_pow_pos p.a) (opened ℓ) p.k]
  rfl

/-- **Exact fixed-transcript probability theorem (Item 2, part 1)**:
over all `2^256` 32-byte digests, the exact fraction satisfying Event (d) equals
`Σ_{ℓ < 2^h} 2^(−h) · (∏_{i < k} |S_{ℓ, i}| / 2^a) · 2^(−z)`. -/
theorem fors_fixed_transcript_prob {p : Params} (hv : p.Valid)
    (opened : Nat → Nat → Nat → Bool) :
    ofFrac (natSum (2 ^ 256) (fun N => if digestHit p opened (be N 32) then 1 else 0))
        (2 ^ 256) (Nat.two_pow_pos _) =
      fixedTranscriptProb p opened := by
  rw [fors_fixed_transcript_count_32 hv opened, fixedTranscriptProb_eq_hitCount, eq_iff]
  have h256 : 2 ^ 256 = 2 ^ (p.k * p.a + p.h + p.z) * 2 ^ (256 - (p.k * p.a + p.h + p.z)) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hv.bits_le]
  conv => rhs; rw [h256]
  grind

/-! ## Part 2B: Exact Binomial average over `q` uniform independent signatures -/

/-- Sum `f` over all `T ^ k` functions `xs : Nat → Nat` supported on `0 .. k - 1` with values `< T`. -/
def sumTuple (T : Nat) : (k : Nat) → ((Nat → Nat) → Nat) → Nat
  | 0, f => f (fun _ => 0)
  | k + 1, f => sumTuple T k fun xs => natSum T fun x => f (fun i => if i = k then x else xs i)

theorem sumTuple_const (T : Nat) : ∀ k c : Nat, sumTuple T k (fun _ => c) = T ^ k * c
  | 0, c => by simp [sumTuple]
  | k + 1, c => by
    simp only [sumTuple, natSum_const, sumTuple_const T k, Nat.pow_succ]
    grind

theorem sumTuple_mul_left (T : Nat) : ∀ (k c : Nat) (f : (Nat → Nat) → Nat),
    sumTuple T k (fun xs => c * f xs) = c * sumTuple T k f
  | 0, _, _ => rfl
  | k + 1, c, f => by
    simp only [sumTuple, natSum_mul_left, sumTuple_mul_left T k]

theorem sumTuple_mul_right (T : Nat) : ∀ (k c : Nat) (f : (Nat → Nat) → Nat),
    sumTuple T k (fun xs => f xs * c) = sumTuple T k f * c
  | 0, _, _ => rfl
  | k + 1, c, f => by
    simp only [sumTuple, natSum_mul_right, sumTuple_mul_right T k]

theorem sumTuple_congr (T : Nat) : ∀ {k : Nat} {f g : (Nat → Nat) → Nat},
    (∀ xs, (∀ i < k, xs i < T) → f xs = g xs) → sumTuple T k f = sumTuple T k g
  | 0, _, _, h => h (fun _ => 0) (fun _ hi => absurd hi (by omega))
  | k + 1, f, g, h => by
    simp only [sumTuple]
    refine sumTuple_congr T fun xs hxs => natSum_congr fun x hx => ?_
    refine h _ fun i hi => ?_
    by_cases hik : i = k
    · simp [hik, hx]
    · simp [hik, hxs i (by omega)]

theorem natProd_natSum_eq_sumTuple (T : Nat) (F : Nat → Nat → Nat) : ∀ k : Nat,
    natProd k (fun i => natSum T (fun x => F i x)) =
      sumTuple T k (fun xs => natProd k (fun i => F i (xs i)))
  | 0 => rfl
  | k + 1 => by
    simp only [natProd, natProd_natSum_eq_sumTuple T F k, sumTuple, ← sumTuple_mul_right]
    refine sumTuple_congr T fun xs _ => ?_
    rw [← natSum_mul_left]
    refine natSum_congr fun x _ => ?_
    have hhead : natProd k (fun i => F i (if i = k then x else xs i)) =
        natProd k (fun i => F i (xs i)) :=
      natProd_congr fun i hi => by simp [Nat.ne_of_lt hi]
    rw [hhead]
    simp

/-- Opened-leaf indicator for an abstract transcript of `(leaf, forsIndices)` draws. -/
def trOpened (tr : List (Nat × (Nat → Nat))) (ℓ i x : Nat) : Bool :=
  tr.any fun e => e.1 == ℓ && e.2 i == x

/-- Sum `f` over all `(M * T ^ k) ^ q` uniform independent transcripts of length `q`. -/
def sumTranscripts (M T k : Nat) : (q : Nat) → (List (Nat × (Nat → Nat)) → Nat) → Nat
  | 0, f => f []
  | q + 1, f => natSum M fun ℓ => sumTuple T k fun xs =>
      sumTranscripts M T k q fun tr => f ((ℓ, xs) :: tr)

/-- Sum `f` over all `M ^ q` leaf sequences of length `q`. -/
def sumLeaves (M : Nat) : (q : Nat) → (List Nat → Nat) → Nat
  | 0, f => f []
  | q + 1, f => natSum M fun ℓ => sumLeaves M q fun ls => f (ℓ :: ls)

/-- Given fixed leaves `ls`, sum `f` over all `(T ^ k) ^ ls.length` FORS index sequences. -/
def sumForsForLeaves (T k : Nat) : (ls : List Nat) → (List (Nat × (Nat → Nat)) → Nat) → Nat
  | [], f => f []
  | ℓ :: ls, f => sumTuple T k fun xs => sumForsForLeaves T k ls fun tr => f ((ℓ, xs) :: tr)

/-- Given fixed leaves `ls`, sum `f` over all `T ^ ls.length` single-tree FORS index sequences. -/
def sumCol (T : Nat) : (ls : List Nat) → (List (Nat × Nat) → Nat) → Nat
  | [], f => f []
  | ℓ :: ls, f => natSum T fun x => sumCol T ls fun col => f ((ℓ, x) :: col)

theorem sumTranscripts_eq_leaves_fors (M T k : Nat) : ∀ (q : Nat) (f : List (Nat × (Nat → Nat)) → Nat),
    sumTranscripts M T k q f = sumLeaves M q (fun ls => sumForsForLeaves T k ls f)
  | 0, _ => rfl
  | q + 1, f => by
    simp only [sumTranscripts, sumLeaves, sumForsForLeaves]
    refine natSum_congr fun ℓ _ => ?_
    have hswap : ∀ (m : Nat) (g : (Nat → Nat) → List Nat → Nat),
        sumTuple T m (fun xs => sumLeaves M q (fun ls => g xs ls)) =
        sumLeaves M q (fun ls => sumTuple T m (fun xs => g xs ls)) := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro g
        simp only [sumTuple]
        have hnat : ∀ (h : Nat → List Nat → Nat),
            natSum T (fun x => sumLeaves M q (fun ls => h x ls)) =
            sumLeaves M q (fun ls => natSum T (fun x => h x ls)) := by
          intro h
          clear ihm
          induction q generalizing h with
          | zero => rfl
          | succ q' ihq =>
            simp only [sumLeaves]
            rw [natSum_swap]
            refine natSum_congr fun a _ => ihq (fun x ls => h x (a :: ls))
        have hstep : (fun xs : Nat → Nat => natSum T (fun x => sumLeaves M q (fun ls => g (fun i => if i = m then x else xs i) ls))) =
            (fun xs : Nat → Nat => sumLeaves M q (fun ls => natSum T (fun x => g (fun i => if i = m then x else xs i) ls))) := by
          funext xs
          exact hnat _
        rw [hstep, ihm]
    have ih_eq : ∀ xs, sumTranscripts M T k q (fun tr => f ((ℓ, xs) :: tr)) =
        sumLeaves M q (fun ls => sumForsForLeaves T k ls (fun tr => f ((ℓ, xs) :: tr))) :=
      fun xs => sumTranscripts_eq_leaves_fors M T k q (fun tr => f ((ℓ, xs) :: tr))
    simp only [ih_eq]
    exact hswap k (fun xs ls => sumForsForLeaves T k ls (fun tr => f ((ℓ, xs) :: tr)))

private theorem sumForsForLeaves_natSum (T k : Nat) (ls : List Nat) (n : Nat)
    (f : Nat → List (Nat × (Nat → Nat)) → Nat) :
    sumForsForLeaves T k ls (fun tr => natSum n (fun i => f i tr)) =
      natSum n (fun i => sumForsForLeaves T k ls (fun tr => f i tr)) := by
  induction n with
  | zero =>
    simp only [natSum]
    clear f
    induction ls with
    | nil => rfl
    | cons a ls ih =>
      simp only [sumForsForLeaves] at ih ⊢
      have hz : sumForsForLeaves T k ls (fun _ => 0) = 0 := ih
      simp only [hz, sumTuple_const, Nat.mul_zero]
  | succ n ihn =>
    have hadd : ∀ (g1 g2 : List (Nat × (Nat → Nat)) → Nat),
        sumForsForLeaves T k ls (fun tr => g1 tr + g2 tr) =
        sumForsForLeaves T k ls g1 + sumForsForLeaves T k ls g2 := by
      intro g1 g2
      clear ihn
      induction ls generalizing g1 g2 with
      | nil => rfl
      | cons a ls ih =>
        simp only [sumForsForLeaves]
        have h1 : ∀ xs, sumForsForLeaves T k ls (fun tr => g1 ((a, xs) :: tr) + g2 ((a, xs) :: tr)) =
            sumForsForLeaves T k ls (fun tr => g1 ((a, xs) :: tr)) +
            sumForsForLeaves T k ls (fun tr => g2 ((a, xs) :: tr)) := fun xs => ih ..
        simp only [h1]
        have hta : ∀ m (u v : (Nat → Nat) → Nat),
            sumTuple T m (fun xs => u xs + v xs) = sumTuple T m u + sumTuple T m v := by
          intro m
          induction m with
          | zero => intro _ _; rfl
          | succ m ihm =>
            intro u v
            simp only [sumTuple, natSum_add, ihm]
        exact hta k _ _
    simp only [natSum, hadd, ihn]

private theorem sumForsForLeaves_sumTuple (T k : Nat) (ls : List Nat) :
    ∀ (m : Nat) (f : (Nat → Nat) → List (Nat × (Nat → Nat)) → Nat),
      sumForsForLeaves T k ls (fun tr => sumTuple T m (fun xs => f xs tr)) =
        sumTuple T m (fun xs => sumForsForLeaves T k ls (fun tr => f xs tr))
  | 0, _ => rfl
  | m + 1, f => by
    simp only [sumTuple]
    rw [sumForsForLeaves_sumTuple T k ls m]
    refine sumTuple_congr T fun xs _ => sumForsForLeaves_natSum T k ls T _

private theorem sumCol_const (T : Nat) : ∀ (ls : List Nat) (c : Nat),
    sumCol T ls (fun _ => c) = T ^ ls.length * c
  | [], c => by simp [sumCol]
  | _ :: ls, c => by
    simp only [sumCol, sumCol_const T ls, natSum_const, List.length_cons, Nat.pow_succ]
    grind

private theorem sumCol_add (T : Nat) : ∀ (ls : List Nat) (f g : List (Nat × Nat) → Nat),
    sumCol T ls (fun col => f col + g col) = sumCol T ls f + sumCol T ls g
  | [], _, _ => rfl
  | a :: ls, f, g => by
    simp only [sumCol, sumCol_add T ls, natSum_add]

private theorem col_miss_count (T ℓ tx : Nat) (hT : 1 ≤ T) (htx : tx < T) :
    ∀ ls : List Nat,
      sumCol T ls (fun col => if col.any (fun e => e.1 == ℓ && e.2 == tx) then 0 else 1) =
        (T - 1) ^ (ls.count ℓ) * T ^ (ls.length - ls.count ℓ)
  | [] => by simp [sumCol]
  | a :: ls => by
    have ih := col_miss_count T ℓ tx hT htx ls
    have hcount_le : ls.count ℓ ≤ ls.length := List.count_le_length
    simp only [sumCol, List.count_cons, List.length_cons]
    by_cases ha : a = ℓ
    · subst ha
      have h1 : natSum T (fun x => sumCol T ls (fun col =>
          if ((a, x) :: col).any (fun e => e.1 == a && e.2 == tx) then 0 else 1)) =
          natSum T (fun x => if x = tx then 0 else
            (T - 1) ^ (ls.count a) * T ^ (ls.length - ls.count a)) := by
        refine natSum_congr fun x _ => ?_
        by_cases hxt : x = tx
        · subst hxt
          have hfn : (fun col : List (Nat × Nat) =>
              if ((a, x) :: col).any (fun e => e.1 == a && e.2 == x) then 0 else 1) = (fun _ => 0) := by
            funext col; simp
          rw [hfn, sumCol_const, Nat.mul_zero, ite_eq_left rfl]
        · have hfn : (fun col : List (Nat × Nat) =>
              if ((a, x) :: col).any (fun e => e.1 == a && e.2 == tx) then 0 else 1) =
              (fun col : List (Nat × Nat) =>
                if col.any (fun e => e.1 == a && e.2 == tx) then 0 else 1) := by
            funext col; simp [beq_false_of_ne hxt]
          rw [hfn, ih, ite_eq_right hxt]
      rw [h1]
      have hsum_ne : natSum T (fun x => if x = tx then 0 else
          (T - 1) ^ (ls.count a) * T ^ (ls.length - ls.count a)) =
          (T - 1) * ((T - 1) ^ (ls.count a) * T ^ (ls.length - ls.count a)) := by
        have hadd := natSum_add T
          (fun x => if x = tx then 0 else (T - 1) ^ (ls.count a) * T ^ (ls.length - ls.count a))
          (fun x => if x = tx then (T - 1) ^ (ls.count a) * T ^ (ls.length - ls.count a) else 0)
        have htot : natSum T (fun x =>
            (if x = tx then 0 else (T - 1) ^ (ls.count a) * T ^ (ls.length - ls.count a)) +
            (if x = tx then (T - 1) ^ (ls.count a) * T ^ (ls.length - ls.count a) else 0)) =
            T * ((T - 1) ^ (ls.count a) * T ^ (ls.length - ls.count a)) := by
          rw [← natSum_const T ((T - 1) ^ (ls.count a) * T ^ (ls.length - ls.count a))]
          exact natSum_congr fun x _ => by by_cases h : x = tx <;> simp [h]
        have hsingle : ∀ n c, tx < n → natSum n (fun x => if x = tx then c else 0) = c := by
          intro n c
          induction n with
          | zero => intro h; omega
          | succ n ihn =>
            intro h
            simp only [natSum]
            by_cases hn : n = tx
            · subst hn
              have hz : natSum n (fun x => if x = n then c else 0) = natSum n (fun _ => 0) :=
                natSum_congr fun x hx => by simp [Nat.ne_of_lt hx]
              rw [hz, natSum_const, Nat.mul_zero, Nat.zero_add, ite_eq_left rfl]
            · rw [ite_eq_right hn, Nat.add_zero, ihn (by omega)]
        rw [htot, hsingle T _ htx] at hadd
        have hT1 : T * ((T - 1) ^ (ls.count a) * T ^ (ls.length - ls.count a)) =
            (T - 1) * ((T - 1) ^ (ls.count a) * T ^ (ls.length - ls.count a)) +
            (T - 1) ^ (ls.count a) * T ^ (ls.length - ls.count a) := by
          calc T * _ = ((T - 1) + 1) * _ := by rw [Nat.sub_add_cancel hT]
            _ = _ := by rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [hsum_ne]
      simp only [beq_self_eq_true, ↓reduceIte, show ls.length + 1 - (ls.count a + 1) = ls.length - ls.count a by omega,
        Nat.pow_succ]
      grind
    · have hbeq : (a == ℓ) = false := beq_false_of_ne ha
      have h1 : natSum T (fun x => sumCol T ls (fun col =>
          if ((a, x) :: col).any (fun e => e.1 == ℓ && e.2 == tx) then 0 else 1)) =
          natSum T (fun _ => (T - 1) ^ (ls.count ℓ) * T ^ (ls.length - ls.count ℓ)) := by
        refine natSum_congr fun x _ => ?_
        have hfn : (fun col : List (Nat × Nat) =>
            if ((a, x) :: col).any (fun e => e.1 == ℓ && e.2 == tx) then 0 else 1) =
            (fun col : List (Nat × Nat) =>
              if col.any (fun e => e.1 == ℓ && e.2 == tx) then 0 else 1) := by
          funext col; simp [hbeq]
        rw [hfn, ih]
      rw [h1, natSum_const, hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        show ls.length + 1 - ls.count ℓ = (ls.length - ls.count ℓ) + 1 by omega, Nat.pow_succ]
      grind

private theorem col_hit_count (T ℓ tx : Nat) (hT : 1 ≤ T) (htx : tx < T) (ls : List Nat) :
    sumCol T ls (fun col => if col.any (fun e => e.1 == ℓ && e.2 == tx) then 1 else 0) =
      (T ^ (ls.count ℓ) - (T - 1) ^ (ls.count ℓ)) * T ^ (ls.length - ls.count ℓ) := by
  have hmiss := col_miss_count T ℓ tx hT htx ls
  have hsum := sumCol_add T ls
    (fun col => if col.any (fun e => e.1 == ℓ && e.2 == tx) then 1 else 0)
    (fun col => if col.any (fun e => e.1 == ℓ && e.2 == tx) then 0 else 1)
  have htot : sumCol T ls (fun col =>
      (if col.any (fun e => e.1 == ℓ && e.2 == tx) then 1 else 0) +
      (if col.any (fun e => e.1 == ℓ && e.2 == tx) then 0 else 1)) = T ^ ls.length := by
    have h1 : (fun col : List (Nat × Nat) =>
        (if col.any (fun e => e.1 == ℓ && e.2 == tx) then 1 else 0) +
        (if col.any (fun e => e.1 == ℓ && e.2 == tx) then 0 else 1)) = (fun _ => 1) := by
      funext col; cases col.any (fun e => e.1 == ℓ && e.2 == tx) <;> rfl
    rw [h1, sumCol_const, Nat.mul_one]
  rw [htot, hmiss] at hsum
  have hcount_le : ls.count ℓ ≤ ls.length := List.count_le_length
  have hpow : T ^ ls.length = T ^ (ls.count ℓ) * T ^ (ls.length - ls.count ℓ) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hcount_le]
  have hle : (T - 1) ^ (ls.count ℓ) ≤ T ^ (ls.count ℓ) := Nat.pow_le_pow_left (Nat.sub_le T 1) _
  rw [Nat.sub_mul, ← hpow]
  omega

/-- Independence factorization across the `k` FORS trees for fixed leaf sequence `ls`. -/
private theorem sumForsForLeaves_factor_step (T k ℓ : Nat) (target : Nat → Nat) :
    ∀ (ls : List Nat) (hits : Nat → Bool),
      sumForsForLeaves T (k + 1) ls (fun tr =>
        natProd (k + 1) (fun i => if hits i || trOpened tr ℓ i (target i) then 1 else 0)) =
      sumForsForLeaves T k ls (fun tr =>
        natProd k (fun i => if hits i || trOpened tr ℓ i (target i) then 1 else 0)) *
      sumCol T ls (fun col =>
        if hits k || col.any (fun e => e.1 == ℓ && e.2 == target k) then 1 else 0)
  | [], hits => by
    simp [sumForsForLeaves, sumCol, trOpened, natProd]
  | a :: ls, hits => by
    simp only [sumForsForLeaves, sumCol, sumTuple, ← sumTuple_mul_right]
    refine sumTuple_congr T fun xs _ => ?_
    have hinner : ∀ x : Nat,
        sumForsForLeaves T (k + 1) ls (fun tr =>
          natProd (k + 1) (fun i =>
            if hits i || trOpened ((a, fun j => if j = k then x else xs j) :: tr) ℓ i (target i)
            then 1 else 0)) =
        sumForsForLeaves T k ls (fun tr =>
          natProd k (fun i =>
            if (hits i || (a == ℓ && xs i == target i)) || trOpened tr ℓ i (target i) then 1 else 0)) *
        sumCol T ls (fun col =>
          if (hits k || (a == ℓ && x == target k)) || col.any (fun e => e.1 == ℓ && e.2 == target k)
          then 1 else 0) := by
      intro x
      let hits' : Nat → Bool := fun i =>
        hits i || (a == ℓ && (if i = k then x else xs i) == target i)
      have hrew : (fun tr => natProd (k + 1) (fun i =>
            if hits i || trOpened ((a, fun j => if j = k then x else xs j) :: tr) ℓ i (target i)
            then 1 else 0)) =
          (fun tr => natProd (k + 1) (fun i =>
            if hits' i || trOpened tr ℓ i (target i) then 1 else 0)) := by
        funext tr
        refine natProd_congr fun i _ => ?_
        exact congrArg (fun b : Bool => if b then 1 else 0) (by simp [trOpened, List.any_cons, hits', Bool.or_assoc])
      rw [hrew, sumForsForLeaves_factor_step T k ℓ target ls hits']
      congr 1
      · have hcongr : (fun tr => natProd k (fun i => if hits' i || trOpened tr ℓ i (target i) then 1 else 0)) =
            (fun tr => natProd k (fun i =>
              if (hits i || (a == ℓ && xs i == target i)) || trOpened tr ℓ i (target i) then 1 else 0)) := by
          funext tr
          refine natProd_congr fun i hi =>
            congrArg (fun b : Bool => if b then 1 else 0) (by simp [hits', Nat.ne_of_lt hi])
        rw [hcongr]
      · simp [hits']
    simp only [hinner, natSum_mul_left]
    congr 1
    · have hcongr : (fun tr => natProd k (fun i =>
          if (hits i || (a == ℓ && xs i == target i)) || trOpened tr ℓ i (target i) then 1 else 0)) =
        (fun tr => natProd k (fun i =>
          if hits i || trOpened ((a, xs) :: tr) ℓ i (target i) then 1 else 0)) := by
        funext tr
        refine natProd_congr fun i _ =>
          congrArg (fun b : Bool => if b then 1 else 0) (by simp [trOpened, List.any_cons, Bool.or_assoc])
      rw [hcongr]
    · refine natSum_congr fun x _ => ?_
      have hcongr : (fun col : List (Nat × Nat) =>
          if (hits k || (a == ℓ && x == target k)) || col.any (fun e => e.1 == ℓ && e.2 == target k)
          then 1 else 0) =
        (fun col : List (Nat × Nat) =>
          if hits k || ((a, x) :: col).any (fun e => e.1 == ℓ && e.2 == target k) then 1 else 0) := by
        funext col
        exact congrArg (fun b : Bool => if b then 1 else 0) (by simp [List.any_cons, Bool.or_assoc])
      rw [hcongr]

private theorem sumForsForLeaves_hit (T ℓ : Nat) (hT : 1 ≤ T) (ls : List Nat) :
    ∀ (k : Nat) (target : Nat → Nat), (∀ i < k, target i < T) →
      sumForsForLeaves T k ls (fun tr =>
        natProd k (fun i => if trOpened tr ℓ i (target i) then 1 else 0)) =
      T ^ (k * (ls.length - ls.count ℓ)) * (T ^ (ls.count ℓ) - (T - 1) ^ (ls.count ℓ)) ^ k
  | 0, _, _ => by
    simp only [natProd, Nat.zero_mul, Nat.pow_zero, Nat.mul_one]
    induction ls with
    | nil => rfl
    | cons _ ls ih => simp [sumForsForLeaves, sumTuple, ih]
  | k + 1, target, htarget => by
    have hstep := sumForsForLeaves_factor_step T k ℓ target ls (fun _ => false)
    simp only [Bool.false_or] at hstep
    rw [hstep, sumForsForLeaves_hit T ℓ hT ls k target (fun i hi => htarget i (Nat.lt_succ_of_lt hi)),
      col_hit_count T ℓ (target k) hT (htarget k (Nat.lt_succ_self k)) ls]
    rw [Nat.succ_mul, Nat.pow_add, Nat.pow_succ]
    grind

/-- Grouping `sumLeaves M q` by the exact multiplicity `g = ls.count ℓ`. -/
theorem sumLeaves_count (M ℓ : Nat) (hM : 1 ≤ M) (hℓ : ℓ < M) :
    ∀ (q : Nat) (F : Nat → Nat),
      sumLeaves M q (fun ls => F (ls.count ℓ)) =
        natSum (q + 1) (fun g => choose q g * (M - 1) ^ (q - g) * F g)
  | 0, F => by simp [sumLeaves, natSum, choose]
  | q + 1, F => by
    simp only [sumLeaves]
    have hsplit : natSum M (fun a => sumLeaves M q (fun ls => F ((a :: ls).count ℓ))) =
        natSum M (fun a => if a = ℓ then
          sumLeaves M q (fun ls => F (ls.count ℓ + 1))
        else
          sumLeaves M q (fun ls => F (ls.count ℓ))) := by
      refine natSum_congr fun a _ => ?_
      by_cases ha : a = ℓ
      · subst ha; simp
      · simp [ha]
    rw [hsplit]
    -- Evaluate sum over a < M of (if a = ℓ then X else Y) = X + (M - 1) * Y
    have hX_Y : ∀ (n X Y : Nat), ℓ < n →
        natSum n (fun a => if a = ℓ then X else Y) = X + (n - 1) * Y := by
      intro n X Y
      induction n with
      | zero => intro h; omega
      | succ n ihn =>
        intro h
        simp only [natSum, Nat.add_sub_cancel]
        by_cases hn : n = ℓ
        · subst hn
          have hall : natSum n (fun a => if a = n then X else Y) = natSum n (fun _ => Y) :=
            natSum_congr fun a ha => by simp [Nat.ne_of_lt ha]
          rw [hall, natSum_const, ite_eq_left rfl]
          omega
        · rw [ite_eq_right hn, ihn (by omega)]
          have hmul : n * Y = (n - 1) * Y + Y := by
            calc n * Y = ((n - 1) + 1) * Y := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
              _ = (n - 1) * Y + Y := by rw [Nat.add_mul, Nat.one_mul]
          omega
    rw [hX_Y M _ _ hℓ,
      sumLeaves_count M ℓ hM hℓ q (fun g => F (g + 1)),
      sumLeaves_count M ℓ hM hℓ q F,
      ← natSum_mul_left]
    rw [natSum_succ_shift (q + 1)]
    simp only [choose_zero_right, Nat.sub_zero, Nat.one_mul]
    rw [natSum_succ_shift q (fun g => (M - 1) * (choose q g * (M - 1) ^ (q - g) * F g))]
    simp only [choose_zero_right, Nat.sub_zero, Nat.one_mul]
    have h0 : (M - 1) * ((M - 1) ^ q * F 0) = (M - 1) ^ (q + 1) * F 0 := by
      rw [Nat.pow_succ]; grind
    rw [h0]
    have htail : natSum (q + 1) (fun i => choose (q + 1) (i + 1) * (M - 1) ^ (q + 1 - (i + 1)) * F (i + 1)) =
        natSum (q + 1) (fun i => choose q i * (M - 1) ^ (q - i) * F (i + 1)) +
        natSum (q + 1) (fun i => choose q (i + 1) * (M - 1) ^ (q - i) * F (i + 1)) := by
      rw [← natSum_add]
      refine natSum_congr fun i _ => by
        simp only [choose, show q + 1 - (i + 1) = q - i by omega, Nat.add_mul]
    rw [htail]
    have htail2 : natSum (q + 1) (fun i => choose q (i + 1) * (M - 1) ^ (q - i) * F (i + 1)) =
        natSum q (fun i => (M - 1) * (choose q (i + 1) * (M - 1) ^ (q - (i + 1)) * F (i + 1))) := by
      simp only [natSum, choose_eq_zero_of_lt (Nat.lt_succ_self q), Nat.zero_mul, Nat.add_zero]
      refine natSum_congr fun i hi => ?_
      have hsub : q - i = (q - (i + 1)) + 1 := by omega
      rw [hsub, Nat.pow_succ]; grind
    rw [htail2]
    omega

/-- Numerator of the exact Binomial FORS subset hit probability:
`Σ_{g=0}^q C(q, g) · (M − 1)^(q − g) · T^(k·(q − g)) · (T^g − (T − 1)^g)^k`. -/
def epsBinNum (q M T k : Nat) : Nat :=
  natSum (q + 1) fun g => choose q g * (M - 1) ^ (q - g) * T ^ (k * (q - g)) * (T ^ g - (T - 1) ^ g) ^ k

/-- Exact Binomial FORS+C subset hit probability per fresh digest query after `q` uniform independent
signatures, in `NNQ`:
`2^(−z) · Σ_{g=0}^q C(q, g) · (2^(−h))^g · (1 − 2^(−h))^(q − g) · (1 − (1 − 2^(−a))^g)^k`. -/
def epsBin (q h a k z : Nat) : NNQ :=
  ofFrac (epsBinNum q (2 ^ h) (2 ^ a) k) ((2 ^ h) ^ q * (2 ^ a) ^ (k * q) * 2 ^ z)
    (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos h)) (Nat.pow_pos (Nat.two_pow_pos a)))
      (Nat.two_pow_pos z))

/-- **Exact `Nat` Binomial average theorem**: summing `hitCount` over all `(M · T^k)^q` transcripts of
`q` independent uniform signatures equals `M · T^k · epsBinNum q M T k`. -/
theorem fors_avg_binomial_nat (M T k q : Nat) (hM : 1 ≤ M) (hT : 1 ≤ T) :
    sumTranscripts M T k q (fun tr => hitCount M T k (trOpened tr)) =
      M * T ^ k * epsBinNum q M T k := by
  rw [sumTranscripts_eq_leaves_fors]
  have hleaves_sum : ∀ (m : Nat) (G : List Nat → Nat → Nat),
      sumLeaves M q (fun ls => natSum m (fun i => G ls i)) =
      natSum m (fun i => sumLeaves M q (fun ls => G ls i)) := by
    intro m G
    induction m with
    | zero =>
      simp only [natSum]
      clear G
      induction q with
      | zero => rfl
      | succ q' ihq =>
        simp only [sumLeaves] at ihq ⊢
        rw [natSum_congr (fun _ _ => ihq), natSum_const, Nat.mul_zero]
    | succ m ihm =>
      have hadd : ∀ (g1 g2 : List Nat → Nat),
          sumLeaves M q (fun ls => g1 ls + g2 ls) = sumLeaves M q g1 + sumLeaves M q g2 := by
        intro g1 g2
        clear ihm
        induction q generalizing g1 g2 with
        | zero => rfl
        | succ q' ihq =>
          simp only [sumLeaves]
          have h1 : ∀ a, sumLeaves M q' (fun ls => g1 (a :: ls) + g2 (a :: ls)) =
              sumLeaves M q' (fun ls => g1 (a :: ls)) + sumLeaves M q' (fun ls => g2 (a :: ls)) :=
            fun a => ihq ..
          simp only [h1, natSum_add]
      simp only [natSum, hadd, ihm]
  have hinner : ∀ ls : List Nat, ls.length = q →
      sumForsForLeaves T k ls (fun tr => hitCount M T k (trOpened tr)) =
      natSum M (fun ℓ => T ^ k * (T ^ (k * (q - ls.count ℓ)) *
        (T ^ (ls.count ℓ) - (T - 1) ^ (ls.count ℓ)) ^ k)) := by
    intro ls hlen
    unfold hitCount
    rw [sumForsForLeaves_natSum]
    refine natSum_congr fun ℓ _ => ?_
    have hexp : ∀ tr, natProd k (fun i => openedCard T (trOpened tr) ℓ i) =
        sumTuple T k (fun target => natProd k (fun i => if trOpened tr ℓ i (target i) then 1 else 0)) :=
      fun tr => natProd_natSum_eq_sumTuple T (fun i x => if trOpened tr ℓ i x then 1 else 0) k
    simp only [hexp, sumForsForLeaves_sumTuple]
    have hconst : sumTuple T k (fun target => sumForsForLeaves T k ls (fun tr =>
        natProd k (fun i => if trOpened tr ℓ i (target i) then 1 else 0))) =
        sumTuple T k (fun _ => T ^ (k * (q - ls.count ℓ)) * (T ^ (ls.count ℓ) - (T - 1) ^ (ls.count ℓ)) ^ k) :=
      sumTuple_congr T fun target htarget => by
        rw [sumForsForLeaves_hit T ℓ hT ls k target htarget, hlen]
    rw [hconst, sumTuple_const]
  have hcongr_leaves : ∀ (n : Nat) (f g : List Nat → Nat),
      (∀ ls, ls.length = n → f ls = g ls) → sumLeaves M n f = sumLeaves M n g := by
    intro n
    induction n with
    | zero => intro f g h; exact h [] rfl
    | succ n ihn =>
      intro f g h
      simp only [sumLeaves]
      exact natSum_congr fun a _ => ihn _ _ fun ls hls => h (a :: ls) (by simp [hls])
  rw [hcongr_leaves q _ _ hinner, hleaves_sum]
  have hleaf_eq : ∀ ℓ < M,
      sumLeaves M q (fun ls => T ^ k * (T ^ (k * (q - ls.count ℓ)) *
        (T ^ (ls.count ℓ) - (T - 1) ^ (ls.count ℓ)) ^ k)) =
      T ^ k * epsBinNum q M T k := by
    intro ℓ hℓ
    rw [sumLeaves_count M ℓ hM hℓ q (fun g => T ^ k * (T ^ (k * (q - g)) * (T ^ g - (T - 1) ^ g) ^ k))]
    unfold epsBinNum
    rw [← natSum_mul_left]
    refine natSum_congr fun g _ => by grind
  rw [natSum_congr hleaf_eq, natSum_const, Nat.mul_assoc]

/-- **Exact Binomial average theorem (Item 2, part 2)** in `NNQ`:
averaged uniformly over all `(2^(k·a + h))^q` transcripts of `q` independent uniform signatures,
the fixed-transcript hit probability equals `epsBin q p.h p.a p.k p.z`. -/
theorem fors_avg_binomial (p : Params) (q : Nat) :
    ofFrac (sumTranscripts (2 ^ p.h) (2 ^ p.a) p.k q (fun tr => hitCount (2 ^ p.h) (2 ^ p.a) p.k (trOpened tr)))
        ((2 ^ p.h * (2 ^ p.a) ^ p.k) ^ q * 2 ^ (p.k * p.a + p.h + p.z))
        (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (Nat.two_pow_pos p.h) (Nat.pow_pos (Nat.two_pow_pos p.a))))
          (Nat.two_pow_pos _)) =
      epsBin q p.h p.a p.k p.z := by
  rw [fors_avg_binomial_nat (2 ^ p.h) (2 ^ p.a) p.k q (Nat.one_le_two_pow) (Nat.one_le_two_pow)]
  unfold epsBin
  rw [eq_iff]
  have h1 : (2 ^ p.h * (2 ^ p.a) ^ p.k) ^ q = (2 ^ p.h) ^ q * (2 ^ p.a) ^ (p.k * q) := by
    rw [Nat.mul_pow, ← Nat.pow_mul (2 ^ p.a) p.k q]
  have h2 : 2 ^ (p.k * p.a + p.h + p.z) = (2 ^ p.a) ^ p.k * 2 ^ p.h * 2 ^ p.z := by
    rw [Nat.pow_add, Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm p.a p.k]
  rw [h1, h2]
  grind

/-- Monotonicity of `epsBin` in the signature count `q`: more signatures can only open more FORS leaves. -/
theorem epsBin_mono {q1 q2 h a k z : Nat} (hq : q1 ≤ q2) :
    epsBin q1 h a k z ≤ epsBin q2 h a k z := by
  have hstep : ∀ q : Nat, epsBin q h a k z ≤ epsBin (q + 1) h a k z := by
    intro q
    let M := 2 ^ h
    let T := 2 ^ a
    have hM : 1 ≤ M := Nat.one_le_two_pow
    have hT : 1 ≤ T := Nat.one_le_two_pow
    have hmono_tr : ∀ tr a0 xs0, hitCount M T k (trOpened tr) ≤ hitCount M T k (trOpened ((a0, xs0) :: tr)) := by
      intro tr a0 xs0
      unfold hitCount openedCard
      refine natSum_le fun ℓ _ => natProd_le fun i _ => natSum_le fun x _ => ?_
      have hbool : ∀ b1 b2 : Bool, (if b2 = true then 1 else 0) ≤ (if (b1 || b2) = true then 1 else 0) := by
        intro b1 b2; cases b1 <;> cases b2 <;> decide
      have h1 : trOpened ((a0, xs0) :: tr) ℓ i x =
          ((a0 == ℓ && xs0 i == x) || trOpened tr ℓ i x) := rfl
      rw [h1]
      exact hbool _ _
    have hsum_le : M * T ^ k * sumTranscripts M T k q (fun tr => hitCount M T k (trOpened tr)) ≤
        sumTranscripts M T k (q + 1) (fun tr => hitCount M T k (trOpened tr)) := by
      simp only [sumTranscripts]
      have hl : M * T ^ k * sumTranscripts M T k q (fun tr => hitCount M T k (trOpened tr)) =
          natSum M (fun _ => sumTuple T k (fun _ =>
            sumTranscripts M T k q (fun tr => hitCount M T k (trOpened tr)))) := by
        rw [sumTuple_const, natSum_const, Nat.mul_assoc]
      rw [hl]
      refine natSum_le fun a0 _ => ?_
      have htuple_le : ∀ m (f g : (Nat → Nat) → Nat), (∀ xs, f xs ≤ g xs) →
          sumTuple T m f ≤ sumTuple T m g := by
        intro m
        induction m with
        | zero => intro f g hle; exact hle _
        | succ m ihm =>
          intro f g hle
          simp only [sumTuple]
          exact ihm _ _ fun xs => natSum_le fun x _ => hle _
      refine htuple_le k _ _ fun xs0 => ?_
      have htr_le : ∀ n (f g : List (Nat × (Nat → Nat)) → Nat), (∀ tr, f tr ≤ g tr) →
          sumTranscripts M T k n f ≤ sumTranscripts M T k n g := by
        intro n
        induction n with
        | zero => intro f g hle; exact hle _
        | succ n ihn =>
          intro f g hle
          simp only [sumTranscripts]
          exact natSum_le fun a1 _ => htuple_le k _ _ fun xs1 => ihn _ _ fun tr => hle _
      exact htr_le q _ _ fun tr => hmono_tr tr a0 xs0
    rw [fors_avg_binomial_nat M T k q hM hT, fors_avg_binomial_nat M T k (q + 1) hM hT] at hsum_le
    unfold epsBin
    rw [le_iff]
    have hpos : 0 < M * T ^ k := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have hcancel : M * T ^ k * epsBinNum q M T k ≤ epsBinNum (q + 1) M T k :=
      Nat.le_of_mul_le_mul_left (by grind) hpos
    have hmul : epsBinNum q M T k * (M ^ (q + 1) * T ^ (k * (q + 1)) * 2 ^ z) =
        (M * T ^ k * epsBinNum q M T k) * (M ^ q * T ^ (k * q) * 2 ^ z) := by
      rw [Nat.pow_succ, Nat.mul_succ, Nat.pow_add]
      grind
    rw [hmul]
    exact Nat.mul_le_mul_right _ hcancel
  induction hq with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (hstep _)

/-! ## Part 2C: Unconditional Touchard / Stirling polynomial upper bound -/

/-- Numerator of the Touchard/Stirling polynomial upper bound:
`Σ_{j=0}^k S(k, j) · q^j · M^(k − j)`. -/
def touchardNum (q M k : Nat) : Nat :=
  natSum (k + 1) fun j => stirling2 k j * q ^ j * M ^ (k - j)

/-- Exact Touchard/Stirling upper bound in `NNQ`:
`2^(−z − k·a) · Σ_{j=0}^k S(k, j) · (q / 2^h)^j = touchardNum(q, 2^h, k) / 2^(k·h + k·a + z)`. -/
def epsTouchard (q h a k z : Nat) : NNQ :=
  ofFrac (touchardNum q (2 ^ h) k) (2 ^ (k * h + k * a + z)) (Nat.two_pow_pos _)

/-- **Exact `Nat` Touchard/Stirling upper bound on `epsBinNum`**:
for all `M ≥ 1`, `T ≥ 1`, `q`, `k`:
`epsBinNum(q, M, T, k) · T^k · M^k ≤ touchardNum(q, M, k) · M^q · T^(k·q)`. -/
theorem fors_binomial_le_touchard_nat (q M T k : Nat) (hM : 1 ≤ M) (hT : 1 ≤ T) :
    epsBinNum q M T k * (T ^ k * M ^ k) ≤ touchardNum q M k * (M ^ q * T ^ (k * q)) := by
  unfold epsBinNum
  -- Step 1: Bernoulli bound T^k * (T^g - (T-1)^g)^k ≤ g^k * T^(k*g)
  have hbern : epsBinNum q M T k * T ^ k ≤
      T ^ (k * q) * natSum (q + 1) (fun g => choose q g * (M - 1) ^ (q - g) * g ^ k) := by
    unfold epsBinNum
    rw [← natSum_mul_right, ← natSum_mul_left]
    refine natSum_le fun g hg => ?_
    have hb : T ^ k * (T ^ g - (T - 1) ^ g) ^ k ≤ g ^ k * T ^ (k * g) := by
      have h1 := Nat.pow_le_pow_left (bernoulli_pow_sub T hT g) k
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm g k] at h1
      exact h1
    have hpow_q : T ^ (k * (q - g)) * T ^ (k * g) = T ^ (k * q) := by
      rw [← Nat.pow_add, ← Nat.mul_add, Nat.sub_add_cancel (by omega : g ≤ q)]
    calc choose q g * (M - 1) ^ (q - g) * T ^ (k * (q - g)) * (T ^ g - (T - 1) ^ g) ^ k * T ^ k
        = choose q g * (M - 1) ^ (q - g) * T ^ (k * (q - g)) * (T ^ k * (T ^ g - (T - 1) ^ g) ^ k) := by grind
      _ ≤ choose q g * (M - 1) ^ (q - g) * T ^ (k * (q - g)) * (g ^ k * T ^ (k * g)) :=
          Nat.mul_le_mul_left _ hb
      _ = T ^ (k * q) * (choose q g * (M - 1) ^ (q - g) * g ^ k) := by
          rw [← hpow_q]; grind
  -- Step 2: Expand g^k into Stirling numbers and evaluate binomial falling-factorial moments
  have hmom : M ^ k * natSum (q + 1) (fun g => choose q g * (M - 1) ^ (q - g) * g ^ k) ≤
      M ^ q * touchardNum q M k := by
    have hexp : natSum (q + 1) (fun g => choose q g * (M - 1) ^ (q - g) * g ^ k) =
        natSum (k + 1) (fun j => stirling2 k j * (fall q j * M ^ (q - j))) := by
      have h1 : natSum (q + 1) (fun g => choose q g * (M - 1) ^ (q - g) * g ^ k) =
          natSum (q + 1) (fun g => natSum (k + 1) (fun j =>
            stirling2 k j * (choose q g * (M - 1) ^ (q - g) * fall g j))) := by
        refine natSum_congr fun g _ => ?_
        rw [pow_eq_stirling2_fall g k, ← natSum_mul_left]
        refine natSum_congr fun j _ => by grind
      rw [h1, natSum_swap]
      refine natSum_congr fun j _ => by
        rw [natSum_mul_left, binom_fall_moment M hM q j]
    rw [hexp, ← natSum_mul_left]
    unfold touchardNum
    rw [← natSum_mul_left]
    refine natSum_le fun j hj => ?_
    by_cases hjq : j ≤ q
    · have hpowM : M ^ k * M ^ (q - j) = M ^ q * M ^ (k - j) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1; omega
      have hfall : fall q j ≤ q ^ j := fall_le_pow q j
      calc M ^ k * (stirling2 k j * (fall q j * M ^ (q - j)))
          = stirling2 k j * (M ^ k * M ^ (q - j)) * fall q j := by grind
        _ = stirling2 k j * (M ^ q * M ^ (k - j)) * fall q j := by rw [hpowM]
        _ ≤ stirling2 k j * (M ^ q * M ^ (k - j)) * q ^ j := Nat.mul_le_mul_left _ hfall
        _ = M ^ q * (stirling2 k j * q ^ j * M ^ (k - j)) := by grind
    · rw [fall_eq_zero_of_lt (by omega : q < j)]
      simp
  calc epsBinNum q M T k * (T ^ k * M ^ k)
      = (epsBinNum q M T k * T ^ k) * M ^ k := by grind
    _ ≤ (T ^ (k * q) * natSum (q + 1) (fun g => choose q g * (M - 1) ^ (q - g) * g ^ k)) * M ^ k :=
        Nat.mul_le_mul_right _ hbern
    _ = T ^ (k * q) * (M ^ k * natSum (q + 1) (fun g => choose q g * (M - 1) ^ (q - g) * g ^ k)) := by grind
    _ ≤ T ^ (k * q) * (M ^ q * touchardNum q M k) := Nat.mul_le_mul_left _ hmom
    _ = touchardNum q M k * (M ^ q * T ^ (k * q)) := by grind

/-- **Unconditional Touchard/Stirling upper bound (Item 2, part 3)** in `NNQ`:
for ALL `(q, h, a, k, z)`, `epsBin q h a k z ≤ epsTouchard q h a k z`. -/
theorem fors_binomial_le_touchard (q h a k z : Nat) :
    epsBin q h a k z ≤ epsTouchard q h a k z := by
  unfold epsBin epsTouchard
  rw [le_iff]
  have hnat := fors_binomial_le_touchard_nat q (2 ^ h) (2 ^ a) k Nat.one_le_two_pow Nat.one_le_two_pow
  have h1 : 2 ^ (k * h + k * a + z) = (2 ^ a) ^ k * (2 ^ h) ^ k * 2 ^ z := by
    rw [Nat.pow_add, Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm h k, Nat.mul_comm a k]
    grind
  rw [h1]
  have hmul := Nat.mul_le_mul_right (2 ^ z) hnat
  grind

theorem epsTouchard_mono {q1 q2 h a k z : Nat} (hq : q1 ≤ q2) :
    epsTouchard q1 h a k z ≤ epsTouchard q2 h a k z := by
  unfold epsTouchard touchardNum
  rw [le_iff]
  refine Nat.mul_le_mul_right _ (natSum_le fun j _ => ?_)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq j))

/-! ## Part 2D: Poisson is not a universal upper bound on the Binomial average -/

/-- Counterexample showing the Poisson approximation of `docs/SECURITY.md` and `tools/params.py` is
NOT a universal upper bound on the exact Binomial average `epsBin`:
for `q = 2, h = 1, a = 1, k = 1, z = 0`, `epsBin = 7/16 = 0.4375`, while
`epsPois = 1 − e^(−1/2) < 1/2 − 1/8 + 1/48 = 19/48 = 0.39583… < 7/16`. -/
theorem epsBin_gt_poisson_example :
    epsBin 2 1 1 1 0 = ofFrac 7 16 (by decide) ∧
    ofFrac 19 48 (by decide) < epsBin 2 1 1 1 0 := by
  have heq : epsBin 2 1 1 1 0 = ofFrac 7 16 (by decide) := by
    unfold epsBin
    rw [eq_iff]
    decide
  refine ⟨heq, ?_⟩
  rw [heq, lt_iff]
  decide

end Security
end Fv
