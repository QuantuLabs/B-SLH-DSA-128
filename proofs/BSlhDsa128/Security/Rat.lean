/-! # Exact nonnegative rationals (`NNQ`)

A lightweight, pure Lean core implementation of exact nonnegative rationals as a quotient of pairs
`(num, den)` with `0 < den` under cross-multiplication equivalence. Used to state exact finite
probabilities, counting bounds, and kernel-checked concrete security inequalities without Mathlib. -/

namespace BSlhDsa128
namespace Security

/-- Raw positive-denominator nonnegative fraction. -/
structure NNFrac where
  num : Nat
  den : Nat
  den_pos : 0 < den

/-- Equivalence of nonnegative fractions by cross-multiplication. -/
def NNFrac.equiv (a b : NNFrac) : Prop := a.num * b.den = b.num * a.den

theorem NNFrac.equiv_refl (a : NNFrac) : a.equiv a := rfl

theorem NNFrac.equiv_symm {a b : NNFrac} (h : a.equiv b) : b.equiv a := h.symm

theorem NNFrac.equiv_trans {a b c : NNFrac} (h1 : a.equiv b) (h2 : b.equiv c) : a.equiv c := by
  unfold equiv at h1 h2 ⊢
  have hmul : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = a.num * b.den * c.den := by rw [Nat.mul_right_comm]
      _ = b.num * a.den * c.den := by rw [h1]
      _ = b.num * c.den * a.den := by rw [Nat.mul_right_comm]
      _ = c.num * b.den * a.den := by rw [h2]
      _ = c.num * a.den * b.den := by rw [Nat.mul_right_comm]
  exact Nat.eq_of_mul_eq_mul_right b.den_pos hmul

instance NNFrac.setoid : Setoid NNFrac where
  r := NNFrac.equiv
  iseqv := ⟨NNFrac.equiv_refl, NNFrac.equiv_symm, NNFrac.equiv_trans⟩

/-- Exact nonnegative rationals. -/
def NNQ : Type := Quotient NNFrac.setoid

namespace NNQ

/-- Construct `n / d` for `0 < d`. -/
def ofFrac (n d : Nat) (hd : 0 < d) : NNQ := Quotient.mk _ ⟨n, d, hd⟩

/-- Embed a natural number into `NNQ`. -/
def ofNat (n : Nat) : NNQ := ofFrac n 1 (by decide)

instance : Zero NNQ := ⟨ofNat 0⟩
instance : One NNQ := ⟨ofNat 1⟩
instance (n : Nat) : OfNat NNQ n := ⟨ofNat n⟩

theorem eq_iff {n1 d1 n2 d2 : Nat} {h1 : 0 < d1} {h2 : 0 < d2} :
    ofFrac n1 d1 h1 = ofFrac n2 d2 h2 ↔ n1 * d2 = n2 * d1 := by
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

/-- Addition on `NNQ`. -/
def add : NNQ → NNQ → NNQ :=
  Quotient.lift₂
    (fun a b => ofFrac (a.num * b.den + b.num * a.den) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos))
    (fun a1 b1 a2 b2 ha hb => by
      apply Quotient.sound
      change (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den) =
             (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den)
      change a1.num * a2.den = a2.num * a1.den at ha
      change b1.num * b2.den = b2.num * b1.den at hb
      rw [Nat.add_mul, Nat.add_mul]
      have h1 : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) := by
        calc a1.num * b1.den * (a2.den * b2.den)
            = (a1.num * a2.den) * (b1.den * b2.den) := by grind
          _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
          _ = a2.num * b2.den * (a1.den * b1.den) := by grind
      have h2 : b1.num * a1.den * (a2.den * b2.den) = b2.num * a2.den * (a1.den * b1.den) := by
        calc b1.num * a1.den * (a2.den * b2.den)
            = (b1.num * b2.den) * (a1.den * a2.den) := by grind
          _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
          _ = b2.num * a2.den * (a1.den * b1.den) := by grind
      rw [h1, h2])

instance : Add NNQ := ⟨add⟩

/-- Multiplication on `NNQ`. -/
def mul : NNQ → NNQ → NNQ :=
  Quotient.lift₂
    (fun a b => ofFrac (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos))
    (fun a1 b1 a2 b2 ha hb => by
      apply Quotient.sound
      change a1.num * b1.num * (a2.den * b2.den) = a2.num * b2.num * (a1.den * b1.den)
      change a1.num * a2.den = a2.num * a1.den at ha
      change b1.num * b2.den = b2.num * b1.den at hb
      calc a1.num * b1.num * (a2.den * b2.den)
          = (a1.num * a2.den) * (b1.num * b2.den) := by grind
        _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
        _ = a2.num * b2.num * (a1.den * b1.den) := by grind)

instance : Mul NNQ := ⟨mul⟩

/-- Division by a positive natural number. -/
def divNat (x : NNQ) (k : Nat) (hk : 0 < k) : NNQ := x * ofFrac 1 k hk

/-- Raw order on `NNQ`. -/
private def leRaw : NNQ → NNQ → Prop :=
  Quotient.lift₂
    (fun a b => a.num * b.den ≤ b.num * a.den)
    (fun a1 b1 a2 b2 ha hb => by
      change a1.num * a2.den = a2.num * a1.den at ha
      change b1.num * b2.den = b2.num * b1.den at hb
      apply propext
      have hp1 : 0 < a2.den * b2.den := Nat.mul_pos a2.den_pos b2.den_pos
      have hp2 : 0 < a1.den * b1.den := Nat.mul_pos a1.den_pos b1.den_pos
      constructor
      · intro h
        have hmul : a1.num * b1.den * (a2.den * b2.den) ≤ b1.num * a1.den * (a2.den * b2.den) :=
          Nat.mul_le_mul_right _ h
        have hL : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) := by
          calc a1.num * b1.den * (a2.den * b2.den)
              = (a1.num * a2.den) * (b1.den * b2.den) := by grind
            _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
            _ = a2.num * b2.den * (a1.den * b1.den) := by grind
        have hR : b1.num * a1.den * (a2.den * b2.den) = b2.num * a2.den * (a1.den * b1.den) := by
          calc b1.num * a1.den * (a2.den * b2.den)
              = (b1.num * b2.den) * (a1.den * a2.den) := by grind
            _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
            _ = b2.num * a2.den * (a1.den * b1.den) := by grind
        rw [hL, hR] at hmul
        exact Nat.le_of_mul_le_mul_right hmul hp2
      · intro h
        have hmul : a2.num * b2.den * (a1.den * b1.den) ≤ b2.num * a2.den * (a1.den * b1.den) :=
          Nat.mul_le_mul_right _ h
        have hL : a2.num * b2.den * (a1.den * b1.den) = a1.num * b1.den * (a2.den * b2.den) := by
          calc a2.num * b2.den * (a1.den * b1.den)
              = (a2.num * a1.den) * (b2.den * b1.den) := by grind
            _ = (a1.num * a2.den) * (b2.den * b1.den) := by rw [← ha]
            _ = a1.num * b1.den * (a2.den * b2.den) := by grind
        have hR : b2.num * a2.den * (a1.den * b1.den) = b1.num * a1.den * (a2.den * b2.den) := by
          calc b2.num * a2.den * (a1.den * b1.den)
              = (b2.num * b1.den) * (a2.den * a1.den) := by grind
            _ = (b1.num * b2.den) * (a2.den * a1.den) := by rw [← hb]
            _ = b1.num * a1.den * (a2.den * b2.den) := by grind
        rw [hL, hR] at hmul
        exact Nat.le_of_mul_le_mul_right hmul hp1)

/-- Order on `NNQ` (wrapped as a `structure` so `whnf` does not reduce its arguments). -/
structure le (a b : NNQ) : Prop where
  val : leRaw a b

instance : LE NNQ := ⟨le⟩

def lt (a b : NNQ) : Prop := a ≤ b ∧ a ≠ b

instance : LT NNQ := ⟨lt⟩

theorem le_iff {n1 d1 n2 d2 : Nat} {h1 : 0 < d1} {h2 : 0 < d2} :
    ofFrac n1 d1 h1 ≤ ofFrac n2 d2 h2 ↔ n1 * d2 ≤ n2 * d1 :=
  ⟨fun h => h.val, fun h => ⟨h⟩⟩

theorem lt_iff {n1 d1 n2 d2 : Nat} {h1 : 0 < d1} {h2 : 0 < d2} :
    ofFrac n1 d1 h1 < ofFrac n2 d2 h2 ↔ n1 * d2 < n2 * d1 := by
  change (ofFrac n1 d1 h1 ≤ ofFrac n2 d2 h2 ∧ ofFrac n1 d1 h1 ≠ ofFrac n2 d2 h2) ↔ _
  rw [le_iff, ne_eq, eq_iff]
  omega

theorem add_ofFrac {n1 d1 n2 d2 : Nat} {h1 : 0 < d1} {h2 : 0 < d2} :
    ofFrac n1 d1 h1 + ofFrac n2 d2 h2 =
      ofFrac (n1 * d2 + n2 * d1) (d1 * d2) (Nat.mul_pos h1 h2) := rfl

theorem mul_ofFrac {n1 d1 n2 d2 : Nat} {h1 : 0 < d1} {h2 : 0 < d2} :
    ofFrac n1 d1 h1 * ofFrac n2 d2 h2 =
      ofFrac (n1 * n2) (d1 * d2) (Nat.mul_pos h1 h2) := rfl

theorem add_ofFrac_same {n1 n2 d : Nat} {hd : 0 < d} :
    ofFrac n1 d hd + ofFrac n2 d hd = ofFrac (n1 + n2) d hd := by
  rw [add_ofFrac, eq_iff]
  grind

theorem ofFrac_zero {d : Nat} (hd : 0 < d) : ofFrac 0 d hd = 0 := by
  change ofFrac 0 d hd = ofFrac 0 1 (by decide)
  rw [eq_iff]; simp

theorem ofFrac_self {d : Nat} (hd : 0 < d) : ofFrac d d hd = 1 := by
  change ofFrac d d hd = ofFrac 1 1 (by decide)
  rw [eq_iff]; simp

theorem ofFrac_mul_cancel {n d k : Nat} {hd : 0 < d} (hk : 0 < k) :
    ofFrac (n * k) (d * k) (Nat.mul_pos hd hk) = ofFrac n d hd := by
  rw [eq_iff]; grind

theorem zero_add (a : NNQ) : 0 + a = a := by
  refine Quotient.inductionOn a fun x => ?_
  change ofFrac (0 * x.den + x.num * 1) (1 * x.den) _ = ofFrac x.num x.den x.den_pos
  rw [eq_iff]; grind

theorem add_zero (a : NNQ) : a + 0 = a := by
  refine Quotient.inductionOn a fun x => ?_
  change ofFrac (x.num * 1 + 0 * x.den) (x.den * 1) _ = ofFrac x.num x.den x.den_pos
  rw [eq_iff]; grind

theorem add_comm (a b : NNQ) : a + b = b + a := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  change ofFrac (x.num * y.den + y.num * x.den) (x.den * y.den) _ =
         ofFrac (y.num * x.den + x.num * y.den) (y.den * x.den) _
  rw [eq_iff]; grind

theorem add_assoc (a b c : NNQ) : a + b + c = a + (b + c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => ?_
  change ofFrac _ _ _ = ofFrac _ _ _
  rw [eq_iff]; grind

theorem zero_mul (a : NNQ) : 0 * a = 0 := by
  refine Quotient.inductionOn a fun x => ?_
  change ofFrac (0 * x.num) (1 * x.den) _ = ofFrac 0 1 (by decide)
  rw [eq_iff]; simp

theorem mul_zero (a : NNQ) : a * 0 = 0 := by
  refine Quotient.inductionOn a fun x => ?_
  change ofFrac (x.num * 0) (x.den * 1) _ = ofFrac 0 1 (by decide)
  rw [eq_iff]; simp

theorem one_mul (a : NNQ) : 1 * a = a := by
  refine Quotient.inductionOn a fun x => ?_
  change ofFrac (1 * x.num) (1 * x.den) _ = ofFrac x.num x.den x.den_pos
  rw [eq_iff]; grind

theorem mul_one (a : NNQ) : a * 1 = a := by
  refine Quotient.inductionOn a fun x => ?_
  change ofFrac (x.num * 1) (x.den * 1) _ = ofFrac x.num x.den x.den_pos
  rw [eq_iff]; grind

theorem mul_comm (a b : NNQ) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  change ofFrac (x.num * y.num) (x.den * y.den) _ = ofFrac (y.num * x.num) (y.den * x.den) _
  rw [eq_iff]; grind

theorem mul_assoc (a b c : NNQ) : a * b * c = a * (b * c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => ?_
  change ofFrac _ _ _ = ofFrac _ _ _
  rw [eq_iff]; grind

theorem left_distrib (a b c : NNQ) : a * (b + c) = a * b + a * c := by
  refine Quotient.inductionOn₃ a b c fun x y z => ?_
  change ofFrac _ _ _ = ofFrac _ _ _
  rw [eq_iff]; grind

theorem right_distrib (a b c : NNQ) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem le_refl (a : NNQ) : a ≤ a :=
  ⟨Quotient.inductionOn a fun _ => Nat.le_refl _⟩

theorem le_trans {a b c : NNQ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  refine ⟨Quotient.inductionOn₃ a b c (fun x y z h1 h2 => ?_) h1.val h2.val⟩
  change x.num * y.den ≤ y.num * x.den at h1
  change y.num * z.den ≤ z.num * y.den at h2
  change x.num * z.den ≤ z.num * x.den
  have hmul : x.num * z.den * y.den ≤ z.num * x.den * y.den := by
    calc x.num * z.den * y.den
        = x.num * y.den * z.den := by rw [Nat.mul_right_comm]
      _ ≤ y.num * x.den * z.den := Nat.mul_le_mul_right _ h1
      _ = y.num * z.den * x.den := by rw [Nat.mul_right_comm]
      _ ≤ z.num * y.den * x.den := Nat.mul_le_mul_right _ h2
      _ = z.num * x.den * y.den := by rw [Nat.mul_right_comm]
  exact Nat.le_of_mul_le_mul_right hmul y.den_pos

instance : Trans (· ≤ · : NNQ → NNQ → Prop) (· ≤ ·) (· ≤ ·) := ⟨le_trans⟩

theorem zero_le (a : NNQ) : 0 ≤ a :=
  ⟨Quotient.inductionOn a fun x => by change 0 * x.den ≤ x.num * 1; simp⟩

theorem add_le_add {a b c d : NNQ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  refine ⟨Quotient.inductionOn₂ a b (fun w x => Quotient.inductionOn₂ c d (fun y z h1 h2 => ?_)) h1.val h2.val⟩
  change w.num * x.den ≤ x.num * w.den at h1
  change y.num * z.den ≤ z.num * y.den at h2
  change (w.num * y.den + y.num * w.den) * (x.den * z.den) ≤
         (x.num * z.den + z.num * x.den) * (w.den * y.den)
  rw [Nat.add_mul, Nat.add_mul]
  have p1 : w.num * y.den * (x.den * z.den) ≤ x.num * z.den * (w.den * y.den) := by
    have := Nat.mul_le_mul_right (y.den * z.den) h1
    grind
  have p2 : y.num * w.den * (x.den * z.den) ≤ z.num * x.den * (w.den * y.den) := by
    have := Nat.mul_le_mul_right (w.den * x.den) h2
    grind
  omega

theorem le_add_right (a b : NNQ) : a ≤ a + b := by
  have := add_le_add (le_refl a) (zero_le b)
  rwa [add_zero] at this

theorem le_add_left (a b : NNQ) : b ≤ a + b := by
  rw [add_comm]
  exact le_add_right b a

theorem mul_le_mul {a b c d : NNQ} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by
  refine ⟨Quotient.inductionOn₂ a b (fun w x => Quotient.inductionOn₂ c d (fun y z h1 h2 => ?_)) h1.val h2.val⟩
  change w.num * x.den ≤ x.num * w.den at h1
  change y.num * z.den ≤ z.num * y.den at h2
  change w.num * y.num * (x.den * z.den) ≤ x.num * z.num * (w.den * y.den)
  have := Nat.mul_le_mul h1 h2
  grind

theorem mul_le_mul_left (c : NNQ) {a b : NNQ} (h : a ≤ b) : c * a ≤ c * b :=
  mul_le_mul (le_refl c) h

theorem mul_le_mul_right (c : NNQ) {a b : NNQ} (h : a ≤ b) : a * c ≤ b * c :=
  mul_le_mul h (le_refl c)

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  change ofFrac (m + n) 1 _ = ofFrac (m * 1 + n * 1) (1 * 1) _
  rw [eq_iff]; grind

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := rfl

theorem ofNat_le {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n :=
  ⟨Nat.mul_le_mul_right 1 h⟩

/-- Finite sum `∑_{i=0}^{n-1} f i` in `NNQ`. -/
def sumFin : Nat → (Nat → NNQ) → NNQ
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

/-- Finite product `∏_{i=0}^{n-1} f i` in `NNQ`. -/
def prodFin : Nat → (Nat → NNQ) → NNQ
  | 0, _ => 1
  | n + 1, f => prodFin n f * f n

theorem sumFin_congr {n : Nat} {f g : Nat → NNQ} (h : ∀ i < n, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumFin_add (n : Nat) (f g : Nat → NNQ) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin, zero_add]
  | succ n ih =>
    simp only [sumFin, ih]
    rw [add_assoc, ← add_assoc (sumFin n g), add_comm (sumFin n g) (f n),
      add_assoc (f n), ← add_assoc]

theorem sumFin_mul_left (n : Nat) (c : NNQ) (f : Nat → NNQ) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin, mul_zero]
  | succ n ih => simp only [sumFin, ih, left_distrib]

theorem sumFin_mul_right (n : Nat) (c : NNQ) (f : Nat → NNQ) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin, zero_mul]
  | succ n ih => simp only [sumFin, ih, right_distrib]

theorem sumFin_const (n : Nat) (c : NNQ) : sumFin n (fun _ => c) = ofNat n * c := by
  induction n with
  | zero =>
    change 0 = 0 * c
    exact (zero_mul c).symm
  | succ n ih =>
    simp only [sumFin, ih]
    rw [ofNat_add, right_distrib]
    change ofNat n * c + c = ofNat n * c + 1 * c
    rw [one_mul]

theorem sumFin_le {n : Nat} {f g : Nat → NNQ} (h : ∀ i < n, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    exact add_le_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

theorem sumFin_swap (m n : Nat) (f : Nat → Nat → NNQ) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
      sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    induction n with
    | zero => rfl
    | succ n ih => simp only [sumFin, ← ih, add_zero]
  | succ m ih =>
    simp only [sumFin, ih, ← sumFin_add]

theorem prodFin_congr {n : Nat} {f g : Nat → NNQ} (h : ∀ i < n, f i = g i) :
    prodFin n f = prodFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prodFin]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem divNat_zero (k : Nat) (hk : 0 < k) : divNat 0 k hk = 0 := zero_mul _

theorem divNat_add (a b : NNQ) (k : Nat) (hk : 0 < k) :
    divNat (a + b) k hk = divNat a k hk + divNat b k hk := right_distrib ..

theorem divNat_mul_left (c a : NNQ) (k : Nat) (hk : 0 < k) :
    divNat (c * a) k hk = c * divNat a k hk := mul_assoc ..

theorem divNat_le {a b : NNQ} (k : Nat) (hk : 0 < k) (h : a ≤ b) :
    divNat a k hk ≤ divNat b k hk := mul_le_mul_right _ h

theorem divNat_ofFrac (n d k : Nat) (hd : 0 < d) (hk : 0 < k) :
    divNat (ofFrac n d hd) k hk = ofFrac n (d * k) (Nat.mul_pos hd hk) := by
  unfold divNat
  rw [mul_ofFrac, Nat.mul_one]

theorem divNat_ofNat_cancel (a : NNQ) (k : Nat) (hk : 0 < k) :
    divNat (ofNat k * a) k hk = a := by
  unfold divNat
  rw [mul_comm (ofNat k) a, mul_assoc]
  have h1 : ofNat k * ofFrac 1 k hk = 1 := by
    change ofFrac (k * 1) (1 * k) _ = ofFrac 1 1 (by decide)
    rw [eq_iff]; grind
  rw [h1, mul_one]

/-- Finite sum `∑_{i=0}^{n-1} f i` in `Nat`. -/
def natSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

/-- Finite product `∏_{i=0}^{n-1} f i` in `Nat`. -/
def natProd : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => natProd n f * f n

theorem natSum_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    natSum n f = natSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natSum, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem natSum_add (n : Nat) (f g : Nat → Nat) :
    natSum n (fun i => f i + g i) = natSum n f + natSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natSum, ih]; omega

theorem natSum_mul_left (n c : Nat) (f : Nat → Nat) :
    natSum n (fun i => c * f i) = c * natSum n f := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => simp only [natSum, ih, Nat.mul_add]

theorem natSum_mul_right (n c : Nat) (f : Nat → Nat) :
    natSum n (fun i => f i * c) = natSum n f * c := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => simp only [natSum, ih, Nat.add_mul]

theorem natSum_const (n c : Nat) : natSum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => simp only [natSum, ih, Nat.succ_mul]

theorem natSum_le {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i ≤ g i) :
    natSum n f ≤ natSum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    exact Nat.add_le_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

theorem natSum_swap (m n : Nat) (f : Nat → Nat → Nat) :
    natSum m (fun i => natSum n (fun j => f i j)) =
      natSum n (fun j => natSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [natSum]
    induction n with
    | zero => rfl
    | succ n ih => simp only [natSum, ← ih, Nat.add_zero]
  | succ m ih =>
    simp only [natSum, ih, ← natSum_add]

theorem natProd_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    natProd n f = natProd n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natProd, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem natProd_const (n c : Nat) : natProd n (fun _ => c) = c ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natProd, ih, Nat.pow_succ]

theorem natProd_mul (n : Nat) (f g : Nat → Nat) :
    natProd n (fun i => f i * g i) = natProd n f * natProd n g := by
  induction n with
  | zero => simp [natProd]
  | succ n ih => simp only [natProd, ih]; grind

theorem natProd_le {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i ≤ g i) :
    natProd n f ≤ natProd n g := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    exact Nat.mul_le_mul (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

theorem sumFin_ofFrac {n d : Nat} (hd : 0 < d) (f : Nat → Nat) :
    sumFin n (fun i => ofFrac (f i) d hd) = ofFrac (natSum n f) d hd := by
  induction n with
  | zero => exact (ofFrac_zero hd).symm
  | succ n ih =>
    simp only [sumFin, natSum, ih, add_ofFrac_same]

theorem prodFin_ofFrac {n d : Nat} (hd : 0 < d) (f : Nat → Nat) :
    prodFin n (fun i => ofFrac (f i) d hd) =
      ofFrac (natProd n f) (d ^ n) (Nat.pow_pos hd) := by
  induction n with
  | zero =>
    simp only [prodFin, natProd, Nat.pow_zero]
    rfl
  | succ n ih =>
    simp only [prodFin, natProd, ih, mul_ofFrac, Nat.pow_succ]

end NNQ
end Security
end BSlhDsa128
