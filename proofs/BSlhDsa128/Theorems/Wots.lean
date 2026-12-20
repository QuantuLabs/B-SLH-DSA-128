import BSlhDsa128.Theorems.Basic

/-! # WOTS+C

Codewords: two digit vectors with the same sum, one dominated by the other, are equal. The decoding:
its interface properties, and its dependence on the first `l·lgw` digest bits only. Chains: `s` steps
then `t` steps are `s + t` steps, and two chains that start apart and end together contain a collision. -/

namespace BSlhDsa128

/-- `xs` is dominated coordinatewise by `ys`, of the same length. -/
def Dominated (xs ys : List Nat) : Prop :=
  xs.length = ys.length ∧ ∀ i (hx : i < xs.length) (hy : i < ys.length), xs[i] ≤ ys[i]

theorem Dominated.tail {x y : Nat} {xs ys : List Nat} (h : Dominated (x :: xs) (y :: ys)) :
    x ≤ y ∧ Dominated xs ys := by
  obtain ⟨hl, hle⟩ := h
  exact ⟨hle 0 (by simp) (by simp), by simpa using hl,
    fun i hx hy => hle (i + 1) (by simpa using hx) (by simpa using hy)⟩

theorem sum_le_of_dominated : ∀ {xs ys : List Nat}, Dominated xs ys → xs.sum ≤ ys.sum
  | [], [], _ => by simp
  | [], _ :: _, h => absurd h.1 (by simp)
  | _ :: _, [], h => absurd h.1 (by simp)
  | _ :: _, _ :: _, h => by
    have ⟨h0, hr⟩ := h.tail
    have := sum_le_of_dominated hr
    simp only [List.sum_cons]; omega

/-- Two codewords with the same digit sum, the first dominated coordinatewise by the second, are equal. -/
theorem eq_of_dominated : ∀ {xs ys : List Nat}, Dominated xs ys → xs.sum = ys.sum → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => absurd h.1 (by simp)
  | _ :: _, [], h, _ => absurd h.1 (by simp)
  | x :: xs, y :: ys, h, hs => by
    have ⟨h0, hr⟩ := h.tail
    have := sum_le_of_dominated hr
    simp only [List.sum_cons] at hs
    rw [eq_of_dominated hr (by omega)]
    congr 1
    omega

theorem steps_add_sum (p : Params) (cs : List Nat) (h : ∀ c ∈ cs, c < p.w) :
    steps p cs + cs.sum = cs.length * (p.w - 1) := by
  induction cs with
  | nil => simp [steps]
  | cons c cs ih =>
    have hc := h c (List.mem_cons_self ..)
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [steps, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
    rw [Nat.succ_mul]
    omega

/-! ## The decoding interface -/

theorem digits_length {p : Params} {c : Bytes} {cs : List Nat} (h : digits p c = some cs) :
    cs.length = p.l := by
  simp only [digits] at h
  split at h <;> simp_all
  rw [← h]; simp [rawDigits]

theorem digits_lt {p : Params} {c : Bytes} {cs : List Nat} (h : digits p c = some cs) :
    ∀ x ∈ cs, x < p.w := by
  simp only [digits] at h
  split at h <;> simp_all
  rw [← h]
  simp only [rawDigits, List.mem_map, List.mem_range]
  rintro x ⟨i, -, rfl⟩
  exact bitsAt_lt _ _ _

theorem digits_steps {p : Params} {c : Bytes} {cs : List Nat} (h : digits p c = some cs) :
    steps p cs = p.T := by
  simp only [digits] at h
  split at h <;> simp_all

/-- Two accepted WOTS+C digit vectors, one dominated by the other, are equal: no forgery by moving up
the chains of a signed digest. -/
theorem digits_dominance {p : Params} {c c' : Bytes} {cs cs' : List Nat} (h : digits p c = some cs)
    (h' : digits p c' = some cs') (hle : Dominated cs cs') : cs = cs' := by
  apply eq_of_dominated hle
  have e1 := steps_add_sum p cs (digits_lt h)
  have e2 := steps_add_sum p cs' (digits_lt h')
  rw [digits_steps h, digits_length h] at e1
  rw [digits_steps h', digits_length h'] at e2
  omega

/-- Digit `i` is a window of the first `l·lgw` bits. -/
theorem rawDigit_window (p : Params) (c : Bytes) (i : Nat) (hi : i < p.l) (hb : p.l * p.lgw ≤ 8 * c.length) :
    bitsAt c (i * p.lgw) p.lgw = bitsAt c 0 (p.l * p.lgw) / 2 ^ ((p.l - 1 - i) * p.lgw) % 2 ^ p.lgw := by
  have hl : p.l = (p.l - 1 - i) + 1 + i := by omega
  have key : (p.l - 1 - i) * p.lgw + p.lgw + i * p.lgw = p.l * p.lgw := by
    conv => rhs; rw [hl]
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  rw [bitsAt_window c 0 (p.l * p.lgw) _ _ (by omega) (by omega)]
  congr 1
  omega

/-- The decoding depends on the first `l·lgw` bits of the digest only. -/
theorem digits_determined (p : Params) {c c' : Bytes} (hl : c.length = c'.length)
    (hb : p.l * p.lgw ≤ 8 * c.length) (h : bitsAt c 0 (p.l * p.lgw) = bitsAt c' 0 (p.l * p.lgw)) :
    digits p c = digits p c' := by
  have : rawDigits p c = rawDigits p c' := by
    unfold rawDigits
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [rawDigit_window p c i hi hb, rawDigit_window p c' i hi (hl ▸ hb), h]
  simp only [digits, this]

/-! ## Chains -/

variable [HashModel]

/-- `s` chain steps then `t` chain steps are `s + t` chain steps, hash inputs included. -/
theorem chain_add (seed : Bytes) (j g i : Nat) (x : Bytes) (start s t : Nat) :
    chain seed j g i x start (s + t) =
      (chain seed j g i x start s >>= fun y => chain seed j g i y (start + s) t) := by
  induction s generalizing x start with
  | zero => simp [chain, Traced.pure_bind]
  | succ s ih =>
    rw [Nat.add_right_comm, chain, chain, Traced.bind_assoc]
    congr 1
    funext y
    rw [ih, Nat.add_assoc, Nat.add_comm 1 s]

theorem chain_log_length (seed : Bytes) (j g i : Nat) (x : Bytes) (start s : Nat) :
    (chain seed j g i x start s).log.length = s := by
  induction s generalizing x start with
  | zero => simp [chain]
  | succ s ih => simp [chain, th, hash, ih]

/-- Two chains of the same steps from different values that end on the same value contain, at the same
step, two distinct inputs with the same truncated hash. -/
theorem chain_binding (seed : Bytes) (j g i : Nat) (x y : Bytes) (start s : Nat) (hxy : x ≠ y)
    (h : (chain seed j g i x start s).val = (chain seed j g i y start s).val) :
    CollidesIn (chain seed j g i x start s).log (chain seed j g i y start s).log := by
  induction s generalizing x y start with
  | zero => exact absurd h (by simpa [chain] using hxy)
  | succ s ih =>
    simp only [chain, th, hash, Traced.val_bind, Traced.log_bind, Traced.val_pure, Traced.log_pure,
      List.append_nil, List.cons_append, List.nil_append] at h ⊢
    by_cases ht : trunc (tweakInput seed (.wotsHash j g i start) x) =
        trunc (tweakInput seed (.wotsHash j g i start) y)
    · refine ⟨_, _, by simp, ?_, ht⟩
      intro he
      exact hxy (List.append_cancel_left he)
    · obtain ⟨u, v, hm, hc⟩ := ih _ _ _ ht h
      exact ⟨u, v, List.mem_cons_of_mem _ hm, hc⟩

end BSlhDsa128
