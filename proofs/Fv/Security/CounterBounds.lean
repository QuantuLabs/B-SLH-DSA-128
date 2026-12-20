import Fv.Security.UniformCorrectness
import Fv.Security.Concrete

/-! # Counter-search failure bounds and combined security bounds

Bounds the probability that a WOTS+C counter search fails below `maxWotsCtr` or a message-counter
search fails below `maxMsgCtr`, from the exact per-trial success probabilities, and states the
per-set SUF-CMA bounds so that a failed counter search is NOT silently counted as an adversary loss:

1. **Exact WOTS+C per-trial success probability** (`prob_unifDigestVec_wots_exact`,
   `digitSumCount_16_32_136`, `B34_37C_wots_trial_exact`, `B32_37_wots_trial_exact`):
   for every valid `p`, `Pr[v ← unifDigestVec : (digits p v).isSome] = digitSumCount p.w p.l p.T / p.w ^ p.l`.
   Kernel evaluation gives `digitSumCount 16 32 136 = 1380068283921956377946093925910180`, so for
   both `B34_37C` and `B32_37` the exact per-trial success probability is
   `1380068283921956377946093925910180 / 2^128 ≥ 1 / 2^18`.
2. **Exact message-counter per-trial success probability** (`prob_unifDigestVec_zeroOK`,
   `prob_sampleRejTrace_fail_exact`, `prob_sampleCtrTrace_fail_exact`):
   for every valid `p`, `Pr[v ← unifDigestVec : zeroOK p v] = 1 / 2^p.z`, and one bounded search of
   length `m` fails with exact probability `(1 − 2^(−p.z))^m`.
3. **Exponential tail bounds at `2^32` via Bernoulli's inequality** (`nnq_one_sub_inv_pow_le_half`):
   - `B34_37C_wots_search_fail_le`: `Pr[any WOTS+C search fails below 2^32] ≤ 1 / 2^16348`
     (over `2^35 + 2^22` keys, each failing with probability `≤ 1 / 2^16384`).
   - `B32_37_wots_search_fail_le`: `Pr[any WOTS+C search fails below 2^32] ≤ 1 / 2^16350`
     (over `2^33 + 2^21` keys).
   - `B34_37C_msg_ctr_one_fail_le` / `B32_37_msg_ctr_one_fail_le`: one message-counter search fails
     below `2^32` with probability `≤ 1 / 2^8192`.
   - `B34_37C_msg_search_fail_le` (`q ≤ 2^34`): `Pr[msgSearchFailed] ≤ Q / 2^128 + 1 / 2^8158`.
   - `B32_37_msg_search_fail_le` (`q ≤ 2^32`): `Pr[msgSearchFailed] ≤ Q / 2^128 + 1 / 2^8160`.
4. **Per-set SUF-CMA bounds accounting for counter-search failures**:
   - Counting ANY failed search as an adversary win (keeping the `13·Q` coefficient):
     `B34_37C_suf_cma_uniform_pub_or_fail_tight`: `Pr[win ∨ anySearchFailed] ≤ (13·Q + 3441) / 2^130 + 1 / 2^8157`;
     `B32_37_suf_cma_uniform_pub_or_fail_tight`: `Pr[win ∨ anySearchFailed] ≤ (13·Q + 3409) / 2^130 + 1 / 2^8159`.
   - Explicit sum form `Pr[win] + Pr[a search fails]`:
     `B34_37C_suf_cma_uniform_pub_add_wots_fail`: `Pr[win] + Pr[wotsSearchFailed] ≤ (13·Q + 3441) / 2^130 + 1 / 2^16348`;
     `B32_37_suf_cma_uniform_pub_add_wots_fail`: `Pr[win] + Pr[wotsSearchFailed] ≤ (13·Q + 3409) / 2^130 + 1 / 2^16350`;
     `B34_37C_suf_cma_uniform_pub_add_any_fail`: `Pr[win] + Pr[anySearchFailed] ≤ (17·Q + 3441) / 2^130 + 1 / 2^8157`;
     `B32_37_suf_cma_uniform_pub_add_any_fail`: `Pr[win] + Pr[anySearchFailed] ≤ (17·Q + 3409) / 2^130 + 1 / 2^8159`.
5. **Overwhelming replay acceptance at `2^32` for contexts of at most 255 bytes**:
   `B34_37C_replayAdv_uniformPub_verifies_ge`, `B32_37_replayAdv_uniformPub_verifies_ge`:
   `1 ≤ Pr[replayAdv verifies] + 1 / 2^8191`. -/

namespace Fv
namespace Security

open NNQ Dist Fv.Sets

/-! ## Section 1: Exact WOTS+C digit-sum count via polynomial DP -/

/-- Elementwise addition of two coefficient lists. -/
def listAdd : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: listAdd xs ys

private theorem listAdd_getD : ∀ (xs ys : List Nat) (s : Nat),
    (listAdd xs ys).getD s 0 = xs.getD s 0 + ys.getD s 0
  | [], ys, s => by simp [listAdd]
  | x :: xs, [], s => by simp [listAdd]
  | x :: xs, y :: ys, 0 => by simp [listAdd]
  | x :: xs, y :: ys, s + 1 => by simp only [listAdd, List.getD_cons_succ]; exact listAdd_getD xs ys s

private theorem list_take_getD : ∀ (xs : List Nat) (len s : Nat),
    (xs.take len).getD s 0 = if s < len then xs.getD s 0 else 0
  | [], _, _ => by simp
  | _, 0, _ => by simp
  | x :: xs, len + 1, 0 => by simp
  | x :: xs, len + 1, s + 1 => by
    simp only [List.take_succ_cons, List.getD_cons_succ]
    rw [list_take_getD xs len s]
    by_cases h : s < len
    · have h' : s + 1 < len + 1 := Nat.succ_lt_succ h
      simp [h, h']
    · have h' : ¬ (s + 1 < len + 1) := by omega
      simp [h, h']

/-- Multiply coefficient list `dp` (truncated to length `len`) by `1 + x + … + x^(w − 1)`. -/
def mulGeom : Nat → Nat → List Nat → List Nat
  | 0, _, _ => []
  | w + 1, len, dp =>
    if len = 0 then []
    else listAdd (dp.take len) (0 :: mulGeom w (len - 1) dp)

private theorem mulGeom_getD : ∀ (w len : Nat) (dp : List Nat) (s : Nat),
    (mulGeom w len dp).getD s 0 =
      if s < len then natSum w (fun d => if d ≤ s then dp.getD (s - d) 0 else 0) else 0
  | 0, len, _, s => by simp [mulGeom, natSum]
  | w + 1, 0, _, s => by simp [mulGeom]
  | w + 1, len + 1, dp, s => by
    simp only [mulGeom, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, listAdd_getD, list_take_getD]
    by_cases hs : s < len + 1
    · rw [ite_eq_left hs, ite_eq_left hs]
      cases s with
      | zero =>
        simp only [List.getD_cons_zero, Nat.add_zero]
        have hz : ∀ k, natSum k (fun d => if d + 1 ≤ 0 then dp.getD (0 - (d + 1)) 0 else 0) = 0 := by
          intro k; induction k with | zero => rfl | succ k ih => rw [natSum, ih]; rfl
        have hshift : natSum (w + 1) (fun d => if d ≤ 0 then dp.getD (0 - d) 0 else 0) =
            dp.getD 0 0 + natSum w (fun d => if d + 1 ≤ 0 then dp.getD (0 - (d + 1)) 0 else 0) := by
          clear hz hs
          induction w with
          | zero => simp [natSum]
          | succ w ih =>
            rw [natSum, ih, natSum, Nat.add_assoc]
        rw [hshift, hz, Nat.add_zero]
      | succ s' =>
        simp only [List.getD_cons_succ]
        rw [mulGeom_getD w len dp s', ite_eq_left (by omega : s' < len)]
        have hshift : ∀ k, natSum (k + 1) (fun d => if d ≤ s' + 1 then dp.getD (s' + 1 - d) 0 else 0) =
            dp.getD (s' + 1) 0 + natSum k (fun d => if d ≤ s' then dp.getD (s' - d) 0 else 0) := by
          intro k
          induction k with
          | zero => simp [natSum]
          | succ k ih =>
            rw [natSum, ih, natSum, Nat.add_assoc]
            congr 1
            have heq1 : (k + 1 ≤ s' + 1) ↔ (k ≤ s') := by omega
            by_cases hk : k ≤ s'
            · have hk1 : k + 1 ≤ s' + 1 := heq1.mpr hk
              rw [ite_eq_left hk1, ite_eq_left hk]
              have hsub : s' + 1 - (k + 1) = s' - k := by omega
              rw [hsub]
            · have hk1 : ¬ (k + 1 ≤ s' + 1) := fun h => hk (heq1.mp h)
              rw [ite_eq_right hk1, ite_eq_right hk]
        rw [hshift w]
    · rw [ite_eq_right hs, ite_eq_right hs, Nat.zero_add]
      cases s with
      | zero => omega
      | succ s' =>
        simp only [List.getD_cons_succ]
        rw [mulGeom_getD w len dp s', ite_eq_right (by omega : ¬ (s' < len))]

/-- Coefficient table of `(1 + x + … + x^(w − 1))^l` truncated at degree `maxS`. -/
def digitSumTable (w maxS : Nat) : Nat → List Nat
  | 0 => [1]
  | l + 1 => mulGeom w (maxS + 1) (digitSumTable w maxS l)

/-- Exact number of `l`-tuples `(c_0, …, c_{l−1}) ∈ {0, …, w − 1}^l` with `Σ c_i = s`. -/
def digitSumCount (w l s : Nat) : Nat := (digitSumTable w s l).getD s 0

/-- Exact kernel-checked count of 32-nibble WOTS+C vectors with step sum `T = 136`. -/
theorem digitSumCount_16_32_136 :
    digitSumCount 16 32 136 = 1380068283921956377946093925910180 := by
  decide

/-! ## Section 2: Linking `unifDigestVec` to `digitSumCount` -/

private theorem sumFin_add_split' (a b : Nat) (f : Nat → NNQ) :
    sumFin (a + b) f = sumFin a f + sumFin b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [sumFin, add_zero]
  | succ b ih => rw [← Nat.add_assoc, sumFin, sumFin, ih, add_assoc]

private theorem sumFin_mul_split' (a b : Nat) (f : Nat → NNQ) :
    sumFin (a * b) f = sumFin a (fun i => sumFin b (fun j => f (i * b + j))) := by
  induction a with
  | zero => simp [sumFin]
  | succ a ih => rw [Nat.succ_mul, sumFin_add_split', ih, sumFin]

private theorem expect_unif_mul_split' {A B : Nat} (hA : 0 < A) (hB : 0 < B) (f : Nat → NNQ) :
    expect (.unif (A * B) (Nat.mul_pos hA hB)) (fun N => f N.val) =
      expect (.unif A hA) (fun q => expect (.unif B hB) (fun r => f (q.val * B + r.val))) := by
  simp only [expect]
  have hL : sumFin (A * B) (fun i => if _ : i < A * B then f i else 0) =
      sumFin (A * B) f := sumFin_congr fun i hi => by simp only [dite_eq_left hi]
  have hR : sumFin A (fun i => if _ : i < A then
        divNat (sumFin B fun j => if _ : j < B then f (i * B + j) else 0) B hB else 0) =
      divNat (sumFin A fun i => sumFin B fun j => f (i * B + j)) B hB := by
    unfold divNat
    rw [← sumFin_mul_right]
    refine sumFin_congr fun i hi => ?_
    simp only [dite_eq_left hi]
    congr 1
    exact sumFin_congr fun j hj => by simp only [dite_eq_left hj]
  rw [hL, hR, sumFin_mul_split']
  unfold divNat
  rw [mul_assoc, mul_ofFrac, Nat.mul_one]
  congr 1
  rw [eq_iff]; grind

private theorem expect_unif_eq_of_eq' {m n : Nat} (hm : 0 < m) (hn : 0 < n) (heq : m = n)
    (f : Nat → NNQ) :
    expect (.unif m hm) (fun i => f i.val) = expect (.unif n hn) (fun i => f i.val) := by
  subst heq; rfl

private theorem expect_unif_pow_eq_tuple' (a : Nat) :
    ∀ (k : Nat) (f : Nat → NNQ),
      expect (.unif (2 ^ (k * a)) (Nat.two_pow_pos _)) (fun N => f N.val) =
        expect (unifTuple (2 ^ a) (Nat.two_pow_pos a) k) (fun xs => f (packFors a k xs))
  | 0, f => by
    simp only [Nat.zero_mul, Nat.pow_zero, unifTuple, expect_pure, packFors, expect, sumFin,
      zero_add, Nat.zero_lt_one, ↓reduceDIte]
    unfold divNat
    have h1 : ofFrac 1 1 (by decide) = 1 := rfl
    rw [h1, mul_one]
  | k + 1, f => by
    have hpow : 2 ^ ((k + 1) * a) = 2 ^ (k * a) * 2 ^ a := by
      rw [Nat.add_mul, Nat.one_mul, Nat.pow_add]
    have hrew := expect_unif_eq_of_eq' (Nat.two_pow_pos ((k + 1) * a))
      (Nat.mul_pos (Nat.two_pow_pos (k * a)) (Nat.two_pow_pos a)) hpow f
    rw [hrew, expect_unif_mul_split' (Nat.two_pow_pos _) (Nat.two_pow_pos a) f]
    rw [expect_unif_pow_eq_tuple' a k (fun q => expect (.unif (2 ^ a) (Nat.two_pow_pos a)) fun r => f (q * 2 ^ a + r.val))]
    simp only [unifTuple, expect_bind, expect_pure, packFors]
    refine expect_congr _ fun xs => expect_congr _ fun x => ?_
    have hpack : ∀ m, m ≤ k → packFors a m (fun i => if i = k then x.val else xs i) = packFors a m xs := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro hm
        have hne : m ≠ k := by omega
        simp only [packFors, ihm (by omega), ite_eq_right hne]
    rw [hpack k (Nat.le_refl k)]
    simp

private theorem packFors_lt'' (a : Nat) :
    ∀ (k : Nat) (xs : Nat → Nat), (∀ i < k, xs i < 2 ^ a) → packFors a k xs < 2 ^ (k * a)
  | 0, _, _ => by simp [packFors]
  | k + 1, xs, hxs => by
    have ih := packFors_lt'' a k xs (fun i hi => hxs i (Nat.lt_succ_of_lt hi))
    have hk := hxs k (Nat.lt_succ_self k)
    simp only [packFors, Nat.add_mul, Nat.one_mul, Nat.pow_add]
    have hmul : (packFors a k xs + 1) * 2 ^ a ≤ 2 ^ (k * a) * 2 ^ a := Nat.mul_le_mul_right _ ih
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

private theorem packFors_extract (lgw : Nat) :
    ∀ (l : Nat) (xs : Nat → Nat), (∀ i < l, xs i < 2 ^ lgw) →
      ∀ i < l, packFors lgw l xs / 2 ^ ((l - 1 - i) * lgw) % 2 ^ lgw = xs i
  | 0, _, _, _, hi => absurd hi (by omega)
  | l + 1, xs, hxs, i, hi => by
    simp only [packFors]
    by_cases heq : i = l
    · rw [heq]
      have hz : (l + 1 - 1 - l) * lgw = 0 := by
        rw [show l + 1 - 1 - l = 0 by omega, Nat.zero_mul]
      rw [hz, Nat.pow_zero, Nat.div_one, Nat.mul_add_mod_of_lt (hxs l (Nat.lt_succ_self l))]
    · have hlt : i < l := by omega
      have hpow : 2 ^ ((l + 1 - 1 - i) * lgw) = 2 ^ lgw * 2 ^ ((l - 1 - i) * lgw) := by
        rw [← Nat.pow_add]
        congr 1
        have h1 : l + 1 - 1 - i = (l - 1 - i) + 1 := by omega
        rw [h1, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hpow, ← Nat.div_div_eq_div_mul,
        Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos lgw),
        Nat.div_eq_of_lt (hxs l (Nat.lt_succ_self l)), Nat.zero_add]
      exact packFors_extract lgw l xs (fun j hj => hxs j (Nat.lt_succ_of_lt hj)) i hlt

private theorem sumFin_rev (n : Nat) (f : Nat → NNQ) :
    sumFin n (fun i => f (n - 1 - i)) = sumFin n f := by
  have key : ∀ k ≤ n, sumFin k (fun i => f (n - 1 - i)) = sumFin k (fun i => f (n - k + i)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hleft : sumFin (k + 1) (fun i => f (n - 1 - i)) =
          sumFin k (fun i => f (n - 1 - i)) + f (n - 1 - k) := rfl
      have hright : sumFin (k + 1) (fun i => f (n - (k + 1) + i)) =
          f (n - (k + 1)) + sumFin k (fun i => f (n - k + i)) := by
        have hsplit := sumFin_add_split' 1 k (fun i => f (n - (k + 1) + i))
        rw [Nat.add_comm 1 k] at hsplit
        rw [hsplit]
        simp only [sumFin, zero_add, Nat.add_zero]
        congr 1
        refine sumFin_congr fun j hj => ?_
        congr 1; omega
      rw [hleft, ih (by omega), hright, add_comm]
      congr 1; congr 1; omega
  have h := key n (Nat.le_refl n)
  simpa using h

private theorem expect_unif_rev (w : Nat) (hw : 0 < w) (f : Nat → NNQ) :
    expect (.unif w hw) (fun x => f (w - 1 - x.val)) = expect (.unif w hw) (fun x => f x.val) := by
  simp only [expect]
  congr 1
  have h1 : sumFin w (fun i => if _ : i < w then f (w - 1 - i) else 0) =
      sumFin w (fun i => f (w - 1 - i)) := sumFin_congr fun i hi => by simp only [dite_eq_left hi]
  have h2 : sumFin w (fun i => if _ : i < w then f i else 0) =
      sumFin w (fun i => f i) := sumFin_congr fun i hi => by simp only [dite_eq_left hi]
  rw [h1, h2, sumFin_rev]

private theorem prob_unifTuple_sum_eq (w : Nat) (hw : 0 < w) (maxS : Nat) :
    ∀ (l s : Nat), s ≤ maxS →
      prob (unifTuple w hw l) (fun xs => ((List.range l).map xs).sum = s) =
        ofFrac ((digitSumTable w maxS l).getD s 0) (w ^ l) (Nat.pow_pos hw)
  | 0, s, _ => by
    simp only [unifTuple, prob_pure, List.range_zero, List.map_nil, List.sum_nil, Nat.pow_zero, digitSumTable]
    cases s with
    | zero =>
      rw [ite_eq_left rfl]
      rfl
    | succ s' =>
      rw [ite_eq_right (by omega)]
      change ofFrac 0 1 (by decide) = ofFrac 0 1 (by decide)
      rfl
  | l + 1, s, hs => by
    simp only [unifTuple, prob_bind, prob_pure, digitSumTable]
    rw [mulGeom_getD w (maxS + 1) (digitSumTable w maxS l) s, ite_eq_left (by omega : s < maxS + 1)]
    have hsplit_sum : ∀ (xs : Nat → Nat) (x : Fin w),
        ((List.range (l + 1)).map (fun i => if i = l then x.val else xs i)).sum =
          ((List.range l).map xs).sum + x.val := by
      intro xs x
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton, ↓reduceIte]
      congr 1; congr 1
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      exact ite_eq_right (by omega)
    have hrew : expect (unifTuple w hw l) (fun xs => expect (.unif w hw) fun x =>
          @ite NNQ (((List.range (l + 1)).map (fun i => if i = l then x.val else xs i)).sum = s)
            (Classical.propDecidable _) 1 0) =
        expect (.unif w hw) fun x =>
          prob (unifTuple w hw l) (fun xs => ((List.range l).map xs).sum + x.val = s) := by
      rw [expect_swap]
      refine expect_congr (.unif w hw) fun x => ?_
      unfold prob
      refine expect_congr (unifTuple w hw l) fun xs => ?_
      rw [hsplit_sum xs x]
    rw [hrew]
    have hterm : ∀ x : Fin w,
        prob (unifTuple w hw l) (fun xs => ((List.range l).map xs).sum + x.val = s) =
          ofFrac (if x.val ≤ s then (digitSumTable w maxS l).getD (s - x.val) 0 else 0)
            (w ^ l) (Nat.pow_pos hw) := fun x => by
      by_cases hle : x.val ≤ s
      · rw [ite_eq_left hle]
        have hiff : ∀ xs : Nat → Nat, ((List.range l).map xs).sum + x.val = s ↔
            ((List.range l).map xs).sum = s - x.val := fun _ => by omega
        rw [prob_congr _ hiff]
        exact prob_unifTuple_sum_eq w hw maxS l (s - x.val) (by omega)
      · rw [ite_eq_right hle]
        have hfalse : ∀ xs : Nat → Nat, ¬ (((List.range l).map xs).sum + x.val = s) := fun _ => by omega
        unfold prob
        calc expect (unifTuple w hw l) _ = expect (unifTuple w hw l) (fun _ => 0) :=
              expect_congr _ fun xs => ite_eq_right (hfalse xs)
          _ = 0 := expect_zero _
          _ = ofFrac 0 (w ^ l) (Nat.pow_pos hw) := (ofFrac_zero _).symm
    rw [expect_congr (.unif w hw) hterm]
    simp only [expect]
    have hsum : sumFin w (fun i => if _ : i < w then
          ofFrac (if i ≤ s then (digitSumTable w maxS l).getD (s - i) 0 else 0) (w ^ l) (Nat.pow_pos hw) else 0) =
        ofFrac (natSum w fun d => if d ≤ s then (digitSumTable w maxS l).getD (s - d) 0 else 0)
          (w ^ l) (Nat.pow_pos hw) := by
      have key : ∀ k ≤ w,
          sumFin k (fun i => if _ : i < w then
            ofFrac (if i ≤ s then (digitSumTable w maxS l).getD (s - i) 0 else 0) (w ^ l) (Nat.pow_pos hw) else 0) =
          ofFrac (natSum k fun d => if d ≤ s then (digitSumTable w maxS l).getD (s - d) 0 else 0)
            (w ^ l) (Nat.pow_pos hw) := by
        intro k
        induction k with
        | zero => intro _; exact (ofFrac_zero _).symm
        | succ k ih =>
          intro hk
          rw [sumFin, natSum, ih (by omega), dite_eq_left (by omega : k < w), add_ofFrac_same]
      exact key w (Nat.le_refl w)
    rw [hsum]
    unfold divNat
    rw [mul_ofFrac, eq_iff]
    simp only [Nat.mul_one, Nat.pow_succ]

private theorem prob_unifTuple_steps_eq (w : Nat) (hw : 0 < w) (maxS : Nat) :
    ∀ (l s : Nat), s ≤ maxS →
      prob (unifTuple w hw l) (fun xs => ((List.range l).map fun i => w - 1 - xs i).sum = s) =
        prob (unifTuple w hw l) (fun xs => ((List.range l).map xs).sum = s)
  | 0, _, _ => by simp [unifTuple]
  | l + 1, s, hs => by
    simp only [unifTuple, prob_bind, prob_pure]
    have hsplit : ∀ (f : Nat → Nat) (xs : Nat → Nat) (x : Fin w),
        ((List.range (l + 1)).map fun i => f (if i = l then x.val else xs i)).sum =
          ((List.range l).map fun i => f (xs i)).sum + f x.val := by
      intro f xs x
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton, ↓reduceIte]
      congr 1; congr 1
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      rw [ite_eq_right (by omega)]
    rw [expect_swap (unifTuple w hw l) (.unif w hw), expect_swap (unifTuple w hw l) (.unif w hw)]
    have hrew1 : expect (.unif w hw) (fun x => expect (unifTuple w hw l) fun xs =>
          @ite NNQ (((List.range (l + 1)).map fun i => w - 1 - (if i = l then x.val else xs i)).sum = s)
            (Classical.propDecidable _) 1 0) =
        expect (.unif w hw) fun x =>
          prob (unifTuple w hw l) (fun xs => ((List.range l).map fun i => w - 1 - xs i).sum + (w - 1 - x.val) = s) :=
      expect_congr _ fun x => expect_congr _ fun xs => by rw [hsplit (fun v => w - 1 - v) xs x]
    have hrew2 : expect (.unif w hw) (fun x => expect (unifTuple w hw l) fun xs =>
          @ite NNQ (((List.range (l + 1)).map fun i => if i = l then x.val else xs i).sum = s)
            (Classical.propDecidable _) 1 0) =
        expect (.unif w hw) fun x =>
          prob (unifTuple w hw l) (fun xs => ((List.range l).map xs).sum + x.val = s) :=
      expect_congr _ fun x => expect_congr _ fun xs => by rw [hsplit (fun v => v) xs x]
    rw [hrew1, hrew2]
    rw [expect_unif_rev w hw (fun d => prob (unifTuple w hw l) (fun xs => ((List.range l).map fun i => w - 1 - xs i).sum + d = s))]
    refine expect_congr (.unif w hw) fun x => ?_
    by_cases hle : x.val ≤ s
    · have hiff1 : ∀ xs : Nat → Nat, ((List.range l).map fun i => w - 1 - xs i).sum + x.val = s ↔
          ((List.range l).map fun i => w - 1 - xs i).sum = s - x.val := fun _ => by omega
      have hiff2 : ∀ xs : Nat → Nat, ((List.range l).map xs).sum + x.val = s ↔
          ((List.range l).map xs).sum = s - x.val := fun _ => by omega
      rw [prob_congr _ hiff1, prob_congr _ hiff2]
      exact prob_unifTuple_steps_eq w hw maxS l (s - x.val) (by omega)
    · have hf1 : ∀ xs : Nat → Nat, ¬ (((List.range l).map fun i => w - 1 - xs i).sum + x.val = s) := fun _ => by omega
      have hf2 : ∀ xs : Nat → Nat, ¬ (((List.range l).map xs).sum + x.val = s) := fun _ => by omega
      unfold prob
      exact (expect_congr _ fun xs => by rw [ite_eq_right (hf1 xs), ite_eq_right (hf2 xs)])

private theorem unifTuple_support'' (T : Nat) (hT : 0 < T) :
    ∀ (k : Nat) (f g : (Nat → Nat) → NNQ),
      (∀ xs, (∀ i < k, xs i < T) → f xs = g xs) →
      expect (unifTuple T hT k) f = expect (unifTuple T hT k) g
  | 0, f, g, h => h _ (fun _ hi => absurd hi (by omega))
  | k + 1, f, g, h => by
    simp only [unifTuple, expect_bind, expect_pure]
    refine unifTuple_support'' T hT k _ _ fun xs hxs => ?_
    refine expect_congr _ fun x => ?_
    refine h _ fun i hi => ?_
    by_cases hik : i = k
    · subst hik; simp [x.isLt]
    · simp only [ite_eq_right hik]; exact hxs i (by omega)

private theorem w_pos (p : Params) : 0 < p.w := Nat.two_pow_pos p.lgw

/-- **Exact WOTS+C per-trial success probability**: for every valid parameter set `p`, a uniform
32-byte digest passes `digits p` with probability `digitSumCount p.w p.l p.T / p.w ^ p.l`. -/
theorem prob_unifDigestVec_wots_exact {p : Params} (hv : p.Valid) :
    prob unifDigestVec (fun v => (digits p v.toList).isSome = true) =
      ofFrac (digitSumCount p.w p.l p.T) (p.w ^ p.l) (Nat.pow_pos (w_pos p)) := by
  have hbits : p.l * p.lgw ≤ 256 := hv.l_lgw_le
  let rem := 256 - p.l * p.lgw
  have h256 : 2 ^ 256 = 2 ^ (p.l * p.lgw) * 2 ^ rem := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hbits]
  have hpow256 : (256 : Nat) ^ 32 = 2 ^ 256 := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
  unfold unifDigestVec prob
  simp only [expect_bind, expect_pure]
  have hrew1 := expect_unif_eq_of_eq' (Nat.two_pow_pos 256)
    (Nat.mul_pos (Nat.two_pow_pos (p.l * p.lgw)) (Nat.two_pow_pos rem)) h256
    (fun N => @ite NNQ ((digits p (beVec32 N).toList).isSome = true) (Classical.propDecidable _) 1 0)
  rw [hrew1, expect_unif_mul_split' (Nat.two_pow_pos (p.l * p.lgw)) (Nat.two_pow_pos rem)
    (fun N => @ite NNQ ((digits p (beVec32 N).toList).isSome = true) (Classical.propDecidable _) 1 0)]
  rw [expect_unif_pow_eq_tuple' p.lgw p.l
    (fun q => expect (.unif (2 ^ rem) (Nat.two_pow_pos rem)) fun r =>
      @ite NNQ ((digits p (beVec32 (q * 2 ^ rem + r.val)).toList).isSome = true) (Classical.propDecidable _) 1 0)]
  have hstep : expect (unifTuple (2 ^ p.lgw) (Nat.two_pow_pos p.lgw) p.l) (fun xs =>
        expect (.unif (2 ^ rem) (Nat.two_pow_pos rem)) fun tail =>
          @ite NNQ ((digits p (beVec32 (packFors p.lgw p.l xs * 2 ^ rem + tail.val)).toList).isSome = true)
            (Classical.propDecidable _) 1 0) =
      prob (unifTuple (2 ^ p.lgw) (Nat.two_pow_pos p.lgw) p.l)
        (fun xs => ((List.range p.l).map fun i => p.w - 1 - xs i).sum = p.T) := by
    unfold prob
    refine unifTuple_support'' (2 ^ p.lgw) (Nat.two_pow_pos p.lgw) p.l _ _ fun xs hxs => ?_
    have hconst : ∀ tail : Fin (2 ^ rem),
        (digits p (beVec32 (packFors p.lgw p.l xs * 2 ^ rem + tail.val)).toList).isSome = true ↔
        ((List.range p.l).map fun i => p.w - 1 - xs i).sum = p.T := fun tail => by
      have hp_lt := packFors_lt'' p.lgw p.l xs hxs
      have hN_lt : packFors p.lgw p.l xs * 2 ^ rem + tail.val < 2 ^ 256 := by
        rw [h256]
        have hmul : (packFors p.lgw p.l xs + 1) * 2 ^ rem ≤ 2 ^ (p.l * p.lgw) * 2 ^ rem :=
          Nat.mul_le_mul_right _ hp_lt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have := tail.isLt; omega
      have hraw : rawDigits p (beVec32 (packFors p.lgw p.l xs * 2 ^ rem + tail.val)).toList =
          (List.range p.l).map xs := by
        unfold rawDigits
        refine List.map_congr_left fun i hi => ?_
        rw [List.mem_range] at hi
        rw [beVec32_toList]
        unfold bitsAt
        rw [be_length, toNat_be, hpow256, Nat.mod_eq_of_lt hN_lt]
        have hsh : 8 * 32 - i * p.lgw - p.lgw = rem + (p.l - 1 - i) * p.lgw := by
          have : (p.l - 1 - i) * p.lgw + i * p.lgw + p.lgw = p.l * p.lgw := by
            have h1 : (p.l - 1 - i) + i + 1 = p.l := by omega
            calc (p.l - 1 - i) * p.lgw + i * p.lgw + p.lgw
                = ((p.l - 1 - i) + i + 1) * p.lgw := by
                  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
              _ = p.l * p.lgw := by rw [h1]
          omega
        rw [hsh, Nat.pow_add, ← Nat.div_div_eq_div_mul,
          Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos rem),
          Nat.div_eq_of_lt tail.isLt, Nat.zero_add]
        exact packFors_extract p.lgw p.l xs hxs i hi
      unfold digits steps
      rw [hraw]
      dsimp only
      rw [List.map_map]
      change (if ((List.range p.l).map fun i => p.w - 1 - xs i).sum = p.T then some _ else none).isSome = true ↔ _
      split <;> simp_all
    calc expect (.unif (2 ^ rem) (Nat.two_pow_pos rem)) _
        = expect (.unif (2 ^ rem) (Nat.two_pow_pos rem)) (fun _ =>
            @ite NNQ (((List.range p.l).map fun i => p.w - 1 - xs i).sum = p.T) (Classical.propDecidable _) 1 0) :=
          expect_congr _ fun tail => by
            by_cases h : ((List.range p.l).map fun i => p.w - 1 - xs i).sum = p.T
            · rw [ite_eq_left ((hconst tail).mpr h), ite_eq_left h]
            · rw [ite_eq_right (fun ht => h ((hconst tail).mp ht)), ite_eq_right h]
      _ = _ := expect_const _ _
  rw [hstep]
  change prob (unifTuple p.w (Nat.two_pow_pos p.lgw) p.l)
      (fun xs => ((List.range p.l).map fun i => p.w - 1 - xs i).sum = p.T) = _
  rw [prob_unifTuple_steps_eq p.w (Nat.two_pow_pos p.lgw) p.T p.l p.T (Nat.le_refl p.T),
    prob_unifTuple_sum_eq p.w (Nat.two_pow_pos p.lgw) p.T p.l p.T (Nat.le_refl p.T)]
  rfl

/-- Exact WOTS+C per-trial success probability for `B34_37C`:
`1380068283921956377946093925910180 / 2^128` (about `2^(−17.91)`). For this probability `p`,
the expected number of valid counters among `2^32` is `2^32 p` (about 17,419), as for `B32_37`. -/
theorem B34_37C_wots_trial_exact :
    prob unifDigestVec (fun v => (digits B34_37C v.toList).isSome = true) =
      ofFrac 1380068283921956377946093925910180 (2 ^ 128) (Nat.two_pow_pos 128) := by
  have h := prob_unifDigestVec_wots_exact ((Params.valid_iff B34_37C).mp (by decide))
  have hpow : B34_37C.w ^ B34_37C.l = 2 ^ 128 := by
    change (2 ^ 4) ^ 32 = 2 ^ 128; rw [← Nat.pow_mul]
  rw [h, eq_iff]
  change digitSumCount 16 32 136 * 2 ^ 128 = 1380068283921956377946093925910180 * (B34_37C.w ^ B34_37C.l)
  rw [digitSumCount_16_32_136, hpow]

/-- Exact WOTS+C per-trial success probability for `B32_37`:
`1380068283921956377946093925910180 / 2^128` (about `2^(−17.91)`). -/
theorem B32_37_wots_trial_exact :
    prob unifDigestVec (fun v => (digits B32_37 v.toList).isSome = true) =
      ofFrac 1380068283921956377946093925910180 (2 ^ 128) (Nat.two_pow_pos 128) := by
  have h := prob_unifDigestVec_wots_exact ((Params.valid_iff B32_37).mp (by decide))
  have hpow : B32_37.w ^ B32_37.l = 2 ^ 128 := by
    change (2 ^ 4) ^ 32 = 2 ^ 128; rw [← Nat.pow_mul]
  rw [h, eq_iff]
  change digitSumCount 16 32 136 * 2 ^ 128 = 1380068283921956377946093925910180 * (B32_37.w ^ B32_37.l)
  rw [digitSumCount_16_32_136, hpow]

private theorem nnq_add_left_cancel {a b c : NNQ} (h : a + b = a + c) : b = c := by
  refine Quotient.inductionOn₃ a b c (fun x y z hxyz => ?_) h
  change ofFrac x.num x.den x.den_pos + ofFrac y.num y.den y.den_pos =
    ofFrac x.num x.den x.den_pos + ofFrac z.num z.den z.den_pos at hxyz
  rw [add_ofFrac, add_ofFrac, eq_iff] at hxyz
  change ofFrac y.num y.den y.den_pos = ofFrac z.num z.den z.den_pos
  rw [eq_iff]
  have h1 : x.num * y.den * (x.den * z.den) + y.num * z.den * (x.den * x.den) =
      x.num * y.den * (x.den * z.den) + z.num * y.den * (x.den * x.den) := by
    have hL : (x.num * y.den + y.num * x.den) * (x.den * z.den) =
        x.num * y.den * (x.den * z.den) + y.num * z.den * (x.den * x.den) := by
      rw [Nat.add_mul]
      congr 1
      calc y.num * x.den * (x.den * z.den)
          = y.num * (x.den * (x.den * z.den)) := Nat.mul_assoc ..
        _ = y.num * ((x.den * x.den) * z.den) := by rw [← Nat.mul_assoc x.den x.den z.den]
        _ = y.num * (z.den * (x.den * x.den)) := by rw [Nat.mul_comm (x.den * x.den) z.den]
        _ = y.num * z.den * (x.den * x.den) := (Nat.mul_assoc ..).symm
    have hR : (x.num * z.den + z.num * x.den) * (x.den * y.den) =
        x.num * y.den * (x.den * z.den) + z.num * y.den * (x.den * x.den) := by
      rw [Nat.add_mul]
      congr 1
      · calc x.num * z.den * (x.den * y.den)
            = x.num * (z.den * (x.den * y.den)) := Nat.mul_assoc ..
          _ = x.num * (y.den * (x.den * z.den)) := by
              congr 1
              calc z.den * (x.den * y.den) = (z.den * x.den) * y.den := (Nat.mul_assoc ..).symm
                _ = y.den * (z.den * x.den) := Nat.mul_comm ..
                _ = y.den * (x.den * z.den) := by rw [Nat.mul_comm z.den x.den]
          _ = x.num * y.den * (x.den * z.den) := (Nat.mul_assoc ..).symm
      · calc z.num * x.den * (x.den * y.den)
            = z.num * (x.den * (x.den * y.den)) := Nat.mul_assoc ..
          _ = z.num * ((x.den * x.den) * y.den) := by rw [← Nat.mul_assoc x.den x.den y.den]
          _ = z.num * (y.den * (x.den * x.den)) := by rw [Nat.mul_comm (x.den * x.den) y.den]
          _ = z.num * y.den * (x.den * x.den) := (Nat.mul_assoc ..).symm
    rw [← hL, ← hR]; exact hxyz
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos x.den_pos x.den_pos) (Nat.add_left_cancel h1)

private theorem le_add_right (a b : NNQ) : a ≤ a + b := by
  have := add_le_add (le_refl a) (zero_le b)
  rwa [add_zero] at this

private theorem ofFrac_pow2_mul_le {a b c d : Nat} (h1 : a ≤ 2 ^ b) (h2 : b + c = d) :
    ofNat a * ofFrac 1 (2 ^ d) (Nat.two_pow_pos d) ≤ ofFrac 1 (2 ^ c) (Nat.two_pow_pos c) := by
  change ofFrac a 1 (by decide) * ofFrac 1 (2 ^ d) (Nat.two_pow_pos d) ≤ _
  rw [mul_ofFrac, NNQ.le_iff, Nat.mul_one, Nat.one_mul, Nat.one_mul, ← h2, Nat.pow_add]
  exact Nat.mul_le_mul_right (2 ^ c) h1

private theorem ofFrac_scale_pow2 {n k a b : Nat} (h : a + k = b) :
    ofFrac n (2 ^ a) (Nat.two_pow_pos a) = ofFrac (2 ^ k * n) (2 ^ b) (Nat.two_pow_pos b) := by
  rw [NNQ.eq_iff, ← h, Nat.pow_add, Nat.mul_comm (2 ^ a) (2 ^ k), ← Nat.mul_assoc, Nat.mul_comm n (2 ^ k)]

/-- For `B34_37C`, each WOTS+C counter trial fails with probability at most `(2^18 − 1) / 2^18`. -/
theorem B34_37C_wots_trial_fail_le :
    prob unifDigestVec (fun v => (digits B34_37C v.toList).isSome = false) ≤
      ofFrac (2 ^ 18 - 1) (2 ^ 18) (Nat.two_pow_pos 18) := by
  have hsum : prob unifDigestVec (fun v => (digits B34_37C v.toList).isSome = true) +
      prob unifDigestVec (fun v => (digits B34_37C v.toList).isSome = false) = 1 := by
    unfold prob
    rw [← expect_add]
    calc expect unifDigestVec _ = expect unifDigestVec (fun _ => 1) := expect_congr _ fun v => by
            cases h : digits B34_37C v.toList <;> simp [h, zero_add, add_zero]
      _ = 1 := expect_const _ 1
  rw [B34_37C_wots_trial_exact] at hsum
  have h1 : ofFrac 1380068283921956377946093925910180 (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (2 ^ 128 - 1380068283921956377946093925910180) (2 ^ 128) (Nat.two_pow_pos 128) = 1 := by
    rw [add_ofFrac_same]
    have hle : 1380068283921956377946093925910180 ≤ 2 ^ 128 := by decide
    rw [Nat.add_sub_of_le hle, ofFrac_self]
  have hcomp := nnq_add_left_cancel (hsum.trans h1.symm)
  rw [hcomp, NNQ.le_iff]
  decide

/-- For `B32_37`, each WOTS+C counter trial fails with probability at most `(2^18 − 1) / 2^18`. -/
theorem B32_37_wots_trial_fail_le :
    prob unifDigestVec (fun v => (digits B32_37 v.toList).isSome = false) ≤
      ofFrac (2 ^ 18 - 1) (2 ^ 18) (Nat.two_pow_pos 18) := by
  have heq : prob unifDigestVec (fun v => (digits B32_37 v.toList).isSome = false) =
      prob unifDigestVec (fun v => (digits B34_37C v.toList).isSome = false) := by
    refine prob_congr _ fun v => ?_
    simp only [digits, rawDigits, steps, B32_37, B34_37C, Params.w]
    exact Iff.rfl
  rw [heq]
  exact B34_37C_wots_trial_fail_le

/-! ## Section 3: Exact message-counter per-trial probability (`2^(−z)`) -/

/-- Exact message-counter per-trial success probability: `1 / 2^p.z` for every valid `p`. -/
theorem prob_unifDigestVec_zeroOK {p : Params} (hv : p.Valid) :
    prob unifDigestVec (fun v => zeroOK p v.toList = true) =
      ofFrac 1 (2 ^ p.z) (Nat.two_pow_pos p.z) := by
  unfold prob
  rw [expect_unifDigestVec_split_z hv]
  have hinner : ∀ zb : Fin (2 ^ p.z),
      expect (unifDigestFixedZ p zb.val)
        (fun v => @ite NNQ (zeroOK p v.toList = true) (Classical.propDecidable _) 1 0) =
        @ite NNQ (zb.val = 0) (Classical.propDecidable _) 1 0 := fun zb => by
    have hsup := expect_unifDigestFixedZ_support hv zb.isLt
      (fun v => @ite NNQ (zeroOK p v.toList = true) (Classical.propDecidable _) 1 0)
      (fun _ => @ite NNQ (zb.val = 0) (Classical.propDecidable _) 1 0)
      (fun v hvz => by rw [hvz]; by_cases h : zb.val = 0 <;> simp [h])
    exact hsup.trans (expect_const _ _)
  rw [expect_congr _ hinner]
  change prob (.unif (2 ^ p.z) (Nat.two_pow_pos p.z)) (fun zb => zb.val = 0) = _
  have hiff : ∀ i : Fin (2 ^ p.z), i.val = 0 ↔ (i.val == 0) = true := fun i => by simp
  rw [prob_congr _ hiff, prob_unif_eq (Nat.two_pow_pos p.z) (fun i => i == 0)]
  have hsum : ∀ m, 0 < m → natSum m (fun i => if (i == 0) then 1 else 0) = 1 := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro _
      rw [natSum]
      cases m with
      | zero => rfl
      | succ m' =>
        rw [ih (Nat.succ_pos m')]
        have hne : (m' + 1 == 0) = false := beq_false_of_ne (by omega)
        rw [hne]; rfl
  rw [hsum (2 ^ p.z) (Nat.two_pow_pos p.z)]

/-- Exact failure probability of `sampleRejTrace p m`: `(1 − 2^(−p.z))^m`. -/
theorem prob_sampleRejTrace_fail_exact (p : Params) :
    ∀ m : Nat,
      prob (sampleRejTrace p m) (fun r => r.2 = false) =
        nnqPow (ofFrac (2 ^ p.z - 1) (2 ^ p.z) (Nat.two_pow_pos p.z)) m
  | 0 => by simp [sampleRejTrace, prob_pure, nnqPow]
  | m + 1 => by
    rw [sampleRejTrace, prob_bind, nnqPow]
    have hrew : expect (.unif (2 ^ p.z) (Nat.two_pow_pos p.z)) (fun zb =>
          prob (if zb.val = 0 then .pure ([], true)
            else .bind (unifDigestFixedZ p zb.val) fun v =>
              .bind (sampleRejTrace p m) fun r => .pure (v :: r.1, r.2))
            (fun r => r.2 = false)) =
        expect (.unif (2 ^ p.z) (Nat.two_pow_pos p.z)) (fun zb =>
          @ite NNQ (zb.val ≠ 0) (Classical.propDecidable _) 1 0 *
            prob (sampleRejTrace p m) (fun r => r.2 = false)) := by
      refine expect_congr _ fun zb => ?_
      by_cases hz : zb.val = 0
      · rw [ite_eq_left hz, ite_eq_right (fun h : zb.val ≠ 0 => h hz), zero_mul, prob_pure]
        exact ite_eq_right (by decide)
      · rw [ite_eq_right hz, ite_eq_left hz, one_mul, prob_bind]
        have hconst : ∀ v, prob (.bind (sampleRejTrace p m) fun r => .pure (v :: r.1, r.2))
            (fun r => r.2 = false) = prob (sampleRejTrace p m) (fun r => r.2 = false) := fun v => by
          rw [prob_bind_pure]
        rw [expect_congr _ hconst, expect_const]
    rw [hrew, expect_mul_right, prob_sampleRejTrace_fail_exact p m]
    congr 1
    change prob (.unif (2 ^ p.z) (Nat.two_pow_pos p.z)) (fun zb => zb.val ≠ 0) = _
    have hiff : ∀ i : Fin (2 ^ p.z), i.val ≠ 0 ↔ (i.val != 0) = true := fun i => by simp
    rw [prob_congr _ hiff, prob_unif_eq (Nat.two_pow_pos p.z) (fun i => i != 0)]
    have hsum : ∀ n, 0 < n → natSum n (fun i => if (i != 0) then 1 else 0) = n - 1 := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro _
        rw [natSum]
        cases n with
        | zero => rfl
        | succ n' =>
          rw [ih (Nat.succ_pos n')]
          have hne : (n' + 1 != 0) = true := by simp [bne]
          simp [hne]
    rw [hsum (2 ^ p.z) (Nat.two_pow_pos p.z)]

/-- Exact failure probability of `sampleCtrTrace p m`: `(1 − 2^(−p.z))^m`. -/
theorem prob_sampleCtrTrace_fail_exact {p : Params} (hv : p.Valid) (m : Nat) :
    prob (sampleCtrTrace p m) (fun tr => tr.acc.isNone = true) =
      nnqPow (ofFrac (2 ^ p.z - 1) (2 ^ p.z) (Nat.two_pow_pos p.z)) m := by
  unfold prob
  rw [sampleCtrTrace_eq_rej_valid hv m]
  have hinner : ∀ rTr : List (Vector UInt8 32) × Bool,
      expect (unifValidDigest p) (fun d =>
        @ite NNQ ((if rTr.2 = true then some d else none).isNone = true) (Classical.propDecidable _) 1 0) =
      @ite NNQ (rTr.2 = false) (Classical.propDecidable _) 1 0 := fun rTr => by
    cases hr : rTr.2 with
    | true =>
      rw [ite_eq_right (by decide)]
      have h0 : ∀ d : Vector UInt8 32,
          @ite NNQ ((if true = true then some d else none).isNone = true) (Classical.propDecidable _) 1 0 = 0 :=
        fun _ => by simp
      exact (expect_congr _ h0).trans (expect_zero _)
    | false =>
      rw [ite_eq_left rfl]
      have h1 : ∀ d : Vector UInt8 32,
          @ite NNQ ((if false = true then some d else none).isNone = true) (Classical.propDecidable _) 1 0 = 1 :=
        fun _ => by simp
      exact (expect_congr _ h1).trans (expect_const _ 1)
  rw [expect_congr _ hinner]
  exact prob_sampleRejTrace_fail_exact p m

/-- Union bound on any failure among `q` independent draws of `sampleRejTrace p m`. -/
theorem prob_sampleRejTraces_fail_le (p : Params) (m : Nat) :
    ∀ q : Nat,
      prob (sampleRejTraces p m q) (fun Rs => ∃ rTr ∈ Rs, rTr.2 = false) ≤
        ofNat q * nnqPow (ofFrac (2 ^ p.z - 1) (2 ^ p.z) (Nat.two_pow_pos p.z)) m
  | 0 => by
    simp only [sampleRejTraces, prob_pure]
    rw [ite_eq_right (by simp)]
    exact zero_le _
  | q + 1 => by
    rw [sampleRejTraces, prob_bind]
    have hpt : ∀ r : List (Vector UInt8 32) × Bool,
        prob (.bind (sampleRejTraces p m q) fun rs => .pure (r :: rs))
          (fun Rs => ∃ rTr ∈ Rs, rTr.2 = false) ≤
        @ite NNQ (r.2 = false) (Classical.propDecidable _) 1 0 +
          prob (sampleRejTraces p m q) (fun Rs => ∃ rTr ∈ Rs, rTr.2 = false) := fun r => by
      rw [prob_bind_pure]
      cases hr : r.2 with
      | false =>
        rw [ite_eq_left rfl]
        exact le_trans (prob_le_one _ _) (le_add_right 1 _)
      | true =>
        rw [ite_eq_right (by decide), zero_add]
        refine prob_mono _ fun rs ⟨rTr, hmem, hf⟩ => ?_
        rcases List.mem_cons.mp hmem with rfl | hrest
        · rw [hr] at hf; cases hf
        · exact ⟨rTr, hrest, hf⟩
    refine le_trans (expect_le _ hpt) ?_
    rw [expect_add, expect_const]
    change prob (sampleRejTrace p m) (fun r => r.2 = false) +
        prob (sampleRejTraces p m q) (fun Rs => ∃ rTr ∈ Rs, rTr.2 = false) ≤ _
    rw [prob_sampleRejTrace_fail_exact p m]
    refine le_trans (add_le_add (le_refl _) (prob_sampleRejTraces_fail_le p m q)) ?_
    rw [ofNat_add, right_distrib]
    change _ + ofNat q * _ ≤ ofNat q * _ + 1 * _
    rw [one_mul, add_comm]
    exact le_refl _

/-! ## Section 4: Exact failure probability of WOTS+C counter searches -/

/-- With success probability `p`, a search limited to `m` trials fails with probability `(1 − p)^m`.
The selection criterion `2^32 p ≥ 2^8` bounds the untruncated mean `1/p ≤ 2^24`. The full search
limit is `2^32` trials. -/
theorem prob_searchWotsCtr_fail_exact (p : Params) :
    ∀ (m c : Nat) (seed' P : Bytes) (j g : Nat) (rej : List (Bytes × Vector UInt8 32)),
      prob (searchWotsCtr p seed' j g P c m rej) (·.isNone = true) =
        nnqPow (prob unifDigestVec (fun v => (digits p v.toList).isSome = false)) m
  | 0, _, _, _, _, _, _ => by simp [searchWotsCtr, prob_pure, nnqPow]
  | m + 1, c, seed', P, j, g, rej => by
    rw [searchWotsCtr, prob_bind, nnqPow]
    have hrew : expect unifDigestVec (fun v =>
          prob (if (digits p v.toList).isSome then .pure (some (be c 4, v, rej))
            else searchWotsCtr p seed' j g P (c + 1) m ((wotsDigestInput seed' j g P (be c 4), v) :: rej))
            (·.isNone = true)) =
        expect unifDigestVec (fun v =>
          @ite NNQ ((digits p v.toList).isSome = false) (Classical.propDecidable _) 1 0 *
            nnqPow (prob unifDigestVec (fun v => (digits p v.toList).isSome = false)) m) := by
      refine expect_congr unifDigestVec fun v => ?_
      cases hdig : (digits p v.toList).isSome with
      | true =>
        simp only [↓reduceIte, prob_pure, Option.isNone_some, Bool.false_eq_true, Bool.true_eq_false, zero_mul]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        exact prob_searchWotsCtr_fail_exact p m (c + 1) seed' P j g _
    rw [hrew, expect_mul_right]
    rfl

private theorem prob_sampleWotsKeys_fail_le (p : Params) (maxWotsCtr : Nat)
    (Y_base : Adrs → Vector UInt8 32) :
    ∀ (ks : List (Nat × Nat))
      (Y_cur : Adrs → Vector UInt8 32) (wctr_cur : Nat → Nat → Bytes → Bytes)
      (rej : List (Bytes × Vector UInt8 32)),
      prob (sampleWotsKeys p maxWotsCtr Y_base ks Y_cur wctr_cur rej) (·.isNone = true) ≤
        ofNat ks.length * nnqPow (prob unifDigestVec (fun v => (digits p v.toList).isSome = false)) maxWotsCtr
  | [], _, _, _ => by
    simp only [sampleWotsKeys, prob_pure, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    exact zero_le _
  | (j, g) :: ks, Y_cur, wctr_cur, rej => by
    rw [sampleWotsKeys, prob_bind, List.length_cons]
    have hpt : ∀ opt : Option (Bytes × Vector UInt8 32 × List (Bytes × Vector UInt8 32)),
        prob (match opt with
          | none => .pure none
          | some (ctr, v, rej') =>
            sampleWotsKeys p maxWotsCtr Y_base ks
              (fun a => if a = .wotsDigest j g then v else Y_cur a)
              (fun j' g' P' => if (decide (j' = j) && decide (g' = g)) = true then ctr else wctr_cur j' g' P')
              rej') (·.isNone = true) ≤
        @ite NNQ (opt.isNone = true) (Classical.propDecidable _) 1 0 +
          ofNat ks.length * nnqPow (prob unifDigestVec (fun v => (digits p v.toList).isSome = false)) maxWotsCtr := fun opt => by
      cases opt with
      | none =>
        simp only [prob_pure, Option.isNone_none, ↓reduceIte]
        exact le_add_right 1 _
      | some triple =>
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact prob_sampleWotsKeys_fail_le p maxWotsCtr Y_base ks _ _ _
    refine le_trans (expect_le _ hpt) ?_
    rw [expect_add, expect_const]
    change prob (searchWotsCtr p (boundSeedY Y_base) j g (honestPY p Y_base j g) 0 maxWotsCtr rej) (·.isNone = true) + _ ≤ _
    rw [prob_searchWotsCtr_fail_exact, ofNat_add, right_distrib]
    change _ + ofNat ks.length * _ ≤ ofNat ks.length * _ + 1 * _
    rw [one_mul, add_comm]
    exact le_refl _

/-- Union bound on the probability that `samplePubWithWotsCtr p maxWotsCtr` fails (any WOTS+C
counter search exhausts `maxWotsCtr`). -/
theorem prob_samplePubWithWotsCtr_fail_le (p : Params) (maxWotsCtr : Nat) :
    prob (samplePubWithWotsCtr p maxWotsCtr) (·.isNone = true) ≤
      ofNat (wotsKeyPairs p).length *
        nnqPow (prob unifDigestVec (fun v => (digits p v.toList).isSome = false)) maxWotsCtr := by
  unfold samplePubWithWotsCtr
  rw [prob_bind, ← expect_const (sampleMap (pubNonWotsDigAdrs p))
    (ofNat (wotsKeyPairs p).length *
      nnqPow (prob unifDigestVec (fun v => (digits p v.toList).isSome = false)) maxWotsCtr)]
  exact expect_le _ fun Y_base =>
    prob_sampleWotsKeys_fail_le p maxWotsCtr Y_base (wotsKeyPairs p) Y_base (fun _ _ _ => be 0 4) []

/-! ## Section 5: Bernoulli exponential tail bounds in `NNQ` -/

theorem nnqPow_mono {x y : NNQ} (h : x ≤ y) : ∀ n, nnqPow x n ≤ nnqPow y n
  | 0 => le_refl 1
  | n + 1 => mul_le_mul h (nnqPow_mono h n)

theorem nnqPow_add (x : NNQ) (a : Nat) : ∀ b, nnqPow x (a + b) = nnqPow x a * nnqPow x b
  | 0 => by simp [nnqPow, mul_one]
  | b + 1 => by
    rw [← Nat.add_assoc, nnqPow, nnqPow, nnqPow_add x a b]
    calc x * (nnqPow x a * nnqPow x b)
        = (x * nnqPow x a) * nnqPow x b := (mul_assoc ..).symm
      _ = (nnqPow x a * x) * nnqPow x b := by rw [mul_comm x]
      _ = nnqPow x a * (x * nnqPow x b) := mul_assoc ..

theorem nnqPow_mul (x : NNQ) (a : Nat) : ∀ b, nnqPow x (a * b) = nnqPow (nnqPow x a) b
  | 0 => by simp [nnqPow]
  | b + 1 => by
    rw [Nat.mul_succ, nnqPow_add, nnqPow, nnqPow_mul x a b, mul_comm]

theorem nnqPow_ofFrac (num den : Nat) (hd : 0 < den) :
    ∀ n, nnqPow (ofFrac num den hd) n = ofFrac (num ^ n) (den ^ n) (Nat.pow_pos hd)
  | 0 => rfl
  | n + 1 => by
    rw [nnqPow, nnqPow_ofFrac num den hd n, mul_ofFrac, eq_iff]
    rw [Nat.pow_succ', Nat.pow_succ']

/-- Bernoulli's inequality in `NNQ`: `1 + n · x ≤ (1 + x)^n`. -/
theorem nnq_bernoulli (x : NNQ) : ∀ n : Nat, 1 + ofNat n * x ≤ nnqPow (1 + x) n
  | 0 => by
    change 1 + 0 * x ≤ 1
    rw [zero_mul, add_zero]; exact le_refl 1
  | n + 1 => by
    rw [nnqPow]
    have ih := nnq_bernoulli x n
    have h1 : (1 + x) * (1 + ofNat n * x) ≤ (1 + x) * nnqPow (1 + x) n :=
      mul_le_mul_left (1 + x) ih
    refine le_trans ?_ h1
    rw [left_distrib, right_distrib, one_mul, mul_one, right_distrib, one_mul, ofNat_add, right_distrib]
    have h1x : ofNat 1 * x = x := one_mul x
    rw [h1x]
    calc 1 + (ofNat n * x + x)
        = (1 + ofNat n * x) + x := (add_assoc ..).symm
      _ ≤ (1 + ofNat n * x) + (x + x * (ofNat n * x)) := add_le_add (le_refl _) (le_add_right x _)
      _ = (1 + x) + (ofNat n * x + x * (ofNat n * x)) := by
          rw [add_assoc, add_assoc]
          congr 1
          rw [← add_assoc, add_comm (ofNat n * x) x, add_assoc]

/-- Elementary half-life bound: for every `m ≥ 2`, `((m − 1) / m)^m ≤ 1 / 2`. -/
theorem nnq_one_sub_inv_pow_le_half {m : Nat} (hm : 2 ≤ m) :
    nnqPow (ofFrac (m - 1) m (by omega)) m ≤ ofFrac 1 2 (by decide) := by
  have hm1 : 0 < m - 1 := by omega
  have hinv : ofFrac (m - 1) m (by omega) * ofFrac m (m - 1) hm1 = 1 := by
    rw [mul_ofFrac, Nat.mul_comm (m - 1) m, ofFrac_self]
  have hpow_inv : ∀ k, nnqPow (ofFrac (m - 1) m (by omega)) k * nnqPow (ofFrac m (m - 1) hm1) k = 1 := by
    intro k
    induction k with
    | zero => simp [nnqPow, mul_one]
    | succ k ih =>
      rw [nnqPow, nnqPow]
      calc (ofFrac (m - 1) m (by omega) * nnqPow _ k) * (ofFrac m (m - 1) hm1 * nnqPow _ k)
          = (ofFrac (m - 1) m (by omega) * ofFrac m (m - 1) hm1) * (nnqPow _ k * nnqPow _ k) := by
            rw [mul_assoc, ← mul_assoc (nnqPow _ k), mul_comm (nnqPow _ k) (ofFrac m (m - 1) hm1),
              mul_assoc (ofFrac m (m - 1) hm1), ← mul_assoc]
        _ = 1 * 1 := by rw [hinv, ih]
        _ = 1 := mul_one 1
  have hsplit : ofFrac m (m - 1) hm1 = 1 + ofFrac 1 (m - 1) hm1 := by
    change ofFrac m (m - 1) hm1 = ofFrac 1 1 (by decide) + ofFrac 1 (m - 1) hm1
    rw [add_ofFrac, eq_iff]
    simp only [Nat.one_mul, Nat.mul_one]
    have : m = (m - 1) + 1 := by omega
    rw [← this]
  have hbern := nnq_bernoulli (ofFrac 1 (m - 1) hm1) m
  rw [← hsplit] at hbern
  have hge2 : (2 : NNQ) ≤ nnqPow (ofFrac m (m - 1) hm1) m := by
    refine le_trans ?_ hbern
    have h1le : (1 : NNQ) ≤ ofNat m * ofFrac 1 (m - 1) hm1 := by
      change ofFrac 1 1 (by decide) ≤ ofFrac m 1 (by decide) * ofFrac 1 (m - 1) hm1
      rw [mul_ofFrac, NNQ.le_iff]
      simp only [Nat.one_mul, Nat.mul_one]
      omega
    have h11 : (2 : NNQ) = 1 + 1 := by
      change ofFrac 2 1 (by decide) = ofFrac 1 1 (by decide) + ofFrac 1 1 (by decide)
      rw [add_ofFrac_same]
    rw [h11]
    exact add_le_add (le_refl 1) h1le
  have hmul := mul_le_mul_left (nnqPow (ofFrac (m - 1) m (by omega)) m) hge2
  rw [hpow_inv m] at hmul
  have hhalf := mul_le_mul_right (ofFrac 1 2 (by decide)) hmul
  rw [one_mul, mul_assoc] at hhalf
  have h2half : (2 : NNQ) * ofFrac 1 2 (by decide) = 1 := by
    change ofFrac 2 1 (by decide) * ofFrac 1 2 (by decide) = ofFrac 1 1 (by decide)
    rw [mul_ofFrac, eq_iff]
  rwa [h2half, mul_one] at hhalf

/-! ## Section 6: Concrete counter-search failure bounds at `2^32` for `B34_37C` and `B32_37` -/

private theorem wotsKeyPairs_length (p : Params) :
    (wotsKeyPairs p).length =
      ((List.range p.d).map fun j => 2 ^ (p.h - (p.heights.take j).sum)).sum := by
  unfold wotsKeyPairs
  have key : ∀ (js : List Nat),
      (js.flatMap fun j => (List.range (2 ^ (p.h - (p.heights.take j).sum))).map fun g => (j, g)).length =
      (js.map fun j => 2 ^ (p.h - (p.heights.take j).sum)).sum := by
    intro js
    induction js with
    | nil => rfl
    | cons j js ih => simp [List.flatMap_cons, ih]
  exact key (List.range p.d)

/-- Number of WOTS+C keys in `B34_37C`: `2^35 + 2^22`. -/
theorem B34_37C_wotsKeyPairs_length :
    (wotsKeyPairs B34_37C).length = 2 ^ 35 + 2 ^ 22 := by
  rw [wotsKeyPairs_length]
  change (([0, 1].map fun j => 2 ^ (35 - ([13, 22].take j).sum)).sum) = 2 ^ 35 + 2 ^ 22
  simp [List.map, List.sum_cons, List.sum_nil]

/-- Number of WOTS+C keys in `B32_37`: `2^33 + 2^21`. -/
theorem B32_37_wotsKeyPairs_length :
    (wotsKeyPairs B32_37).length = 2 ^ 33 + 2 ^ 21 := by
  rw [wotsKeyPairs_length]
  change (([0, 1].map fun j => 2 ^ (33 - ([12, 21].take j).sum)).sum) = 2 ^ 33 + 2 ^ 21
  simp [List.map, List.sum_cons, List.sum_nil]

private theorem nnqPow_half_le {k n : Nat} (h : k = n) :
    nnqPow (ofFrac 1 2 (by decide)) k ≤ ofFrac 1 (2 ^ n) (Nat.two_pow_pos n) := by
  subst h
  rw [nnqPow_ofFrac, Nat.one_pow]
  exact le_refl _

private theorem pow_half_16384 :
    nnqPow (ofFrac (2 ^ 18 - 1) (2 ^ 18) (Nat.two_pow_pos 18)) (2 ^ 32) ≤
      ofFrac 1 (2 ^ 16384) (Nat.two_pow_pos 16384) := by
  have hsplit : 2 ^ 32 = 2 ^ 18 * 2 ^ 14 := by decide
  rw [hsplit, nnqPow_mul]
  have h1 := nnq_one_sub_inv_pow_le_half (m := 2 ^ 18) (by decide)
  exact le_trans (nnqPow_mono h1 (2 ^ 14)) (nnqPow_half_le (k := 2 ^ 14) (n := 16384) (by decide))

private theorem pow_half_8192 :
    nnqPow (ofFrac (2 ^ 19 - 1) (2 ^ 19) (Nat.two_pow_pos 19)) (2 ^ 32) ≤
      ofFrac 1 (2 ^ 8192) (Nat.two_pow_pos 8192) := by
  have hsplit : 2 ^ 32 = 2 ^ 19 * 2 ^ 13 := by decide
  rw [hsplit, nnqPow_mul]
  have h1 := nnq_one_sub_inv_pow_le_half (m := 2 ^ 19) (by decide)
  exact le_trans (nnqPow_mono h1 (2 ^ 13)) (nnqPow_half_le (k := 2 ^ 13) (n := 8192) (by decide))

/-- For `B34_37C` at `maxWotsCtr = 2^32`, the probability that any of the `2^35 + 2^22` WOTS+C
counter searches fails is at most `1 / 2^16348`. -/
theorem B34_37C_wots_search_fail_le :
    prob (samplePubWithWotsCtr B34_37C (2 ^ 32)) (·.isNone = true) ≤
      ofFrac 1 (2 ^ 16348) (Nat.two_pow_pos 16348) := by
  refine le_trans (prob_samplePubWithWotsCtr_fail_le B34_37C (2 ^ 32)) ?_
  rw [B34_37C_wotsKeyPairs_length]
  refine le_trans (mul_le_mul_left _ (le_trans (nnqPow_mono B34_37C_wots_trial_fail_le (2 ^ 32)) pow_half_16384)) ?_
  exact ofFrac_pow2_mul_le (a := 2 ^ 35 + 2 ^ 22) (b := 36) (c := 16348) (d := 16384) (by decide) (by decide)

/-- For `B32_37` at `maxWotsCtr = 2^32`, the probability that any of the `2^33 + 2^21` WOTS+C
counter searches fails is at most `1 / 2^16350`. -/
theorem B32_37_wots_search_fail_le :
    prob (samplePubWithWotsCtr B32_37 (2 ^ 32)) (·.isNone = true) ≤
      ofFrac 1 (2 ^ 16350) (Nat.two_pow_pos 16350) := by
  refine le_trans (prob_samplePubWithWotsCtr_fail_le B32_37 (2 ^ 32)) ?_
  rw [B32_37_wotsKeyPairs_length]
  refine le_trans (mul_le_mul_left _ (le_trans (nnqPow_mono B32_37_wots_trial_fail_le (2 ^ 32)) pow_half_16384)) ?_
  exact ofFrac_pow2_mul_le (a := 2 ^ 33 + 2 ^ 21) (b := 34) (c := 16350) (d := 16384) (by decide) (by decide)

/-- For `B34_37C` (`z = 19`), a single message-counter search fails below `2^32` with probability
at most `1 / 2^8192`. -/
theorem B34_37C_msg_ctr_one_fail_le :
    prob (sampleRejTrace B34_37C (2 ^ 32)) (fun r => r.2 = false) ≤
      ofFrac 1 (2 ^ 8192) (Nat.two_pow_pos 8192) := by
  rw [prob_sampleRejTrace_fail_exact]
  exact pow_half_8192

/-- For `B32_37` (`z = 19`), a single message-counter search fails below `2^32` with probability
at most `1 / 2^8192`. -/
theorem B32_37_msg_ctr_one_fail_le :
    prob (sampleRejTrace B32_37 (2 ^ 32)) (fun r => r.2 = false) ≤
      ofFrac 1 (2 ^ 8192) (Nat.two_pow_pos 8192) := by
  rw [prob_sampleRejTrace_fail_exact]
  exact pow_half_8192

/-! ## Section 7: Events on `sufCmaGameUniformPubFull` and combined security bounds -/

/-- Event on `sufCmaGameUniformPubFull` that a WOTS+C counter search failed below `maxWotsCtr`. -/
def wotsSearchFailed :
    Option ((Adrs → Vector UInt8 32) × (Nat → Nat → Bytes → Bytes) ×
      Bytes × (Adrs → Vector UInt8 32) × CtrGameState × VerifyOutcome) → Prop
  | none => True
  | some _ => False

/-- Event on `sufCmaGameUniformPubFull` that a message-counter search failed below `maxMsgCtr`. -/
def msgSearchFailed :
    Option ((Adrs → Vector UInt8 32) × (Nat → Nat → Bytes → Bytes) ×
      Bytes × (Adrs → Vector UInt8 32) × CtrGameState × VerifyOutcome) → Prop
  | none => False
  | some (_, _, _, _, st, _) => st.cache.any (fun x => x.2.2.isNone) = true

/-- Event on `sufCmaGameUniformPubFull` that any counter search (WOTS+C or message) failed. -/
def anySearchFailed (r : Option ((Adrs → Vector UInt8 32) × (Nat → Nat → Bytes → Bytes) ×
    Bytes × (Adrs → Vector UInt8 32) × CtrGameState × VerifyOutcome)) : Prop :=
  wotsSearchFailed r ∨ msgSearchFailed r

/-- Event on `sufCmaGameUniformPubFull` that the adversary wins. -/
def uniformGameWins :
    Option ((Adrs → Vector UInt8 32) × (Nat → Nat → Bytes → Bytes) ×
      Bytes × (Adrs → Vector UInt8 32) × CtrGameState × VerifyOutcome) → Prop
  | none => False
  | some (_, _, _, _, st, vr) =>
    vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = true

theorem prob_wotsSearchFailed_eq (p : Params) (seed : Bytes) (maxWotsCtr maxMsgCtr Q q : Nat)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubFull p seed maxWotsCtr maxMsgCtr Q q A) wotsSearchFailed =
      prob (samplePubWithWotsCtr p maxWotsCtr) (·.isNone = true) := by
  unfold sufCmaGameUniformPubFull prob
  rw [expect_bind]
  refine expect_congr _ fun opt => ?_
  cases opt with
  | none => simp [expect_pure, wotsSearchFailed]
  | some triple =>
    rcases triple with ⟨Y_pub, wctr, rejWots⟩
    rw [expect_bind]
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    have h0 : ∀ r : Bytes × (Adrs → Vector UInt8 32) × CtrGameState × VerifyOutcome,
        expect (.pure (some (Y_pub, wctr, r.1, r.2.1, r.2.2.1, r.2.2.2)))
        (fun a => @ite NNQ (wotsSearchFailed a) (Classical.propDecidable _) 1 0) = 0 := fun _ =>
      ite_eq_right (fun h : False => h)
    exact (expect_congr _ h0).trans (expect_zero _)

private theorem expect_le_of_prob_one_le_one {α : Type} {d : Dist α} {P : α → Prop}
    (hP : prob d P = 1) (f g : α → NNQ) (hf : ∀ a, f a ≤ 1)
    (hfg : ∀ a, P a → f a ≤ g a) :
    expect d f ≤ expect d g := by
  have hn0 : prob d (fun a => ¬ P a) = 0 := prob_not_eq_zero hP
  have h1 : expect d f ≤ expect d (fun a => g a + @ite NNQ (¬ P a) (Classical.propDecidable _) 1 0) :=
    expect_le d fun a => by
      by_cases hp : P a
      · rw [ite_eq_right (fun hn : ¬ P a => hn hp), add_zero]; exact hfg a hp
      · rw [ite_eq_left hp]
        have := add_le_add (zero_le (g a)) (hf a)
        rwa [zero_add] at this
  rw [expect_add] at h1
  change expect d f ≤ expect d g + prob d (fun a => ¬ P a) at h1
  rwa [hn0, add_zero] at h1

/-- Generic bound on `Pr[msgSearchFailed]` in `sufCmaGameUniformPubFull`:
at most `Q / 2^128 + q · (1 − 2^(−p.z))^maxMsgCtr`. -/
theorem prob_msgSearchFailed_le {p : Params} (hv : p.Valid) {seed : Bytes}
    (hseed : seed.length = 16) {maxWotsCtr maxMsgCtr : Nat}
    (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (Q q : Nat) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubFull p seed maxWotsCtr maxMsgCtr Q q A) msgSearchFailed ≤
      ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat q * nnqPow (ofFrac (2 ^ p.z - 1) (2 ^ p.z) (Nat.two_pow_pos p.z)) maxMsgCtr := by
  let B := ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat q * nnqPow (ofFrac (2 ^ p.z - 1) (2 ^ p.z) (Nat.two_pow_pos p.z)) maxMsgCtr
  unfold sufCmaGameUniformPubFull
  rw [prob_bind]
  refine le_trans (expect_le_of_prob_one_le_one (prob_samplePubWithWotsCtr_valid hv hmaxW) _
    (fun _ => B) (fun _ => prob_le_one _ _) fun opt hopt => ?_) (by rw [expect_const]; exact le_refl B)
  cases opt with
  | none =>
    rw [prob_pure, ite_eq_right (fun h : msgSearchFailed none => h)]
    exact zero_le B
  | some triple =>
    rcases triple with ⟨Y_pub, wctr, rejWots⟩
    obtain ⟨_, hrej⟩ := hopt
    rw [prob_bind_pure]
    have heq : prob (sufCmaGameRealMsgCtrWithRejFull p seed Y_pub wctr rejWots maxMsgCtr Q q A)
          (fun r => r.2.2.1.cache.any (fun x => x.2.2.isNone) = true) =
        prob (.bind unifSecret fun skSeed =>
              .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
              .bind (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxMsgCtr (A (seed ++ pkRootY p Y_pub))
                [] [] rejWots [] []) fun st =>
              .pure (st.cache.any (fun x => x.2.2.isNone))) (· = true) := by
      unfold sufCmaGameRealMsgCtrWithRejFull
      simp only [prob_bind, prob_pure]
      refine expect_congr unifSecret fun skSeed =>
        expect_congr (sampleMap (secDomainAdrs p)) fun Y_sec =>
        expect_congr _ fun st => ?_
      exact (expect_congr _ fun _ => by
        by_cases h : (st.cache.any fun x => x.2.2.isNone) = true <;> simp [h]).trans (expect_const _ _)
    change prob (sufCmaGameRealMsgCtrWithRejFull p seed Y_pub wctr rejWots maxMsgCtr Q q A)
      (fun r => r.2.2.1.cache.any (fun x => x.2.2.isNone) = true) ≤ B
    rw [heq]
    exact le_trans (prob_msg_ctr_fail_real_with_rej_le hv hseed hrej hmaxM Q q A)
      (add_le_add (le_refl _) (prob_sampleRejTraces_fail_le p maxMsgCtr q))

/-- In the full specification game, the bound on `Pr[win ∨ anySearchFailed]` depends on both
search limits. Counting either search failure as a win adds no further `Q / 2^128` term. -/
theorem rom_suf_cma_security_uniform_pub_or_fail {p : Params} (hv : p.Valid) {seed : Bytes}
    (hseed : seed.length = 16) {maxWotsCtr maxMsgCtr : Nat}
    (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (Q q : Nat) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubFull p seed maxWotsCtr maxMsgCtr Q q A)
        (fun r => uniformGameWins r ∨ anySearchFailed r) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z +
      prob (samplePubWithWotsCtr p maxWotsCtr) (·.isNone = true) +
      ofNat q * nnqPow (ofFrac (2 ^ p.z - 1) (2 ^ p.z) (Nat.two_pow_pos p.z)) maxMsgCtr := by
  let B0 := ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z
  let Bm := ofNat q * nnqPow (ofFrac (2 ^ p.z - 1) (2 ^ p.z) (Nat.two_pow_pos p.z)) maxMsgCtr
  unfold sufCmaGameUniformPubFull
  rw [prob_bind]
  refine le_trans (expect_le_of_prob_one_le_one (prob_samplePubWithWotsCtr_valid hv hmaxW) _
    (fun opt => @ite NNQ (opt.isNone = true) (Classical.propDecidable _) 1 0 + (B0 + Bm))
    (fun _ => prob_le_one _ _) fun opt hopt => ?_) ?_
  · cases opt with
    | none =>
      rw [prob_pure]
      simp only [Option.isNone_none, ↓reduceIte]
      rw [ite_eq_left (show uniformGameWins none ∨ anySearchFailed none from Or.inr (Or.inl trivial))]
      exact le_add_right 1 _
    | some triple =>
      rcases triple with ⟨Y_pub, wctr, rejWots⟩
      obtain ⟨hpub, hrej⟩ := hopt
      rw [prob_bind_pure]
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, zero_add]
      have heq : prob (sufCmaGameRealMsgCtrWithRejFull p seed Y_pub wctr rejWots maxMsgCtr Q q A)
            (fun r => uniformGameWins (some (Y_pub, wctr, r.1, r.2.1, r.2.2.1, r.2.2.2)) ∨
              anySearchFailed (some (Y_pub, wctr, r.1, r.2.1, r.2.2.1, r.2.2.2))) =
          prob (.bind unifSecret fun skSeed =>
                .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
                .bind (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxMsgCtr (A (seed ++ pkRootY p Y_pub))
                  [] [] rejWots [] []) fun st =>
                .bind (finishVerify p seed (pkRootY p Y_pub)
                  (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
                .pure ((vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig) ||
                  st.cache.any (fun x => x.2.2.isNone))) (· = true) := by
        unfold sufCmaGameRealMsgCtrWithRejFull
        simp only [prob_bind, prob_pure]
        refine expect_congr unifSecret fun skSeed =>
          expect_congr (sampleMap (secDomainAdrs p)) fun Y_sec =>
          expect_congr _ fun st =>
          expect_congr _ fun vr => ?_
        have hiff : (uniformGameWins (some (Y_pub, wctr, skSeed, Y_sec, st, vr)) ∨
            anySearchFailed (some (Y_pub, wctr, skSeed, Y_sec, st, vr))) ↔
            (((vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig) ||
              st.cache.any (fun x => x.2.2.isNone)) = true) := by
          simp [uniformGameWins, anySearchFailed, wotsSearchFailed, msgSearchFailed]
        by_cases h : ((vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig) ||
            st.cache.any (fun x => x.2.2.isNone)) = true
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun hl => h (hiff.mp hl)), ite_eq_right h]
      rw [heq]
      exact le_trans (rom_suf_cma_security_real_msg_ctr_with_rej_or_fail hv hseed hpub hrej hmaxM Q q A)
        (add_le_add (le_refl B0) (prob_sampleRejTraces_fail_le p maxMsgCtr q))
  · rw [expect_add, expect_const]
    change prob (samplePubWithWotsCtr p maxWotsCtr) (·.isNone = true) + (B0 + Bm) ≤
      B0 + prob (samplePubWithWotsCtr p maxWotsCtr) (·.isNone = true) + Bm
    rw [← add_assoc, add_comm _ B0]
    exact le_refl _

private theorem ofFrac_add_pow_le {a b c : Nat} (hac : c + 1 = a) (hab : a ≤ b) :
    ofFrac 1 (2 ^ b) (Nat.two_pow_pos b) + ofFrac 1 (2 ^ a) (Nat.two_pow_pos a) ≤
      ofFrac 1 (2 ^ c) (Nat.two_pow_pos c) := by
  have hmono : ofFrac 1 (2 ^ b) (Nat.two_pow_pos b) ≤ ofFrac 1 (2 ^ a) (Nat.two_pow_pos a) := by
    rw [NNQ.le_iff, Nat.one_mul, Nat.one_mul]
    exact Nat.pow_le_pow_right (by decide) hab
  refine le_trans (add_le_add hmono (le_refl _)) ?_
  rw [add_ofFrac_same, NNQ.le_iff, Nat.one_mul, ← hac, Nat.pow_succ']
  exact Nat.le_refl _

/-- **`B34_37C` message-counter search failure bound at `maxMsgCtr = 2^32`**, `q ≤ 2^34`:
`Pr[msgSearchFailed] ≤ Q / 2^128 + 1 / 2^8158`. -/
theorem B34_37C_msg_search_fail_le {seed : Bytes} (hseed : seed.length = 16)
    {maxWotsCtr Q q : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hq : q ≤ 2 ^ 34) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubFull B34_37C seed maxWotsCtr (2 ^ 32) Q q A) msgSearchFailed ≤
      ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac 1 (2 ^ 8158) (Nat.two_pow_pos 8158) := by
  have hv : B34_37C.Valid := (Params.valid_iff B34_37C).mp (by decide)
  refine le_trans (prob_msgSearchFailed_le hv hseed hmaxW (Nat.le_refl _) Q q A) ?_
  refine add_le_add (le_refl _) ?_
  have h1 : ofNat q * nnqPow (ofFrac (2 ^ B34_37C.z - 1) (2 ^ B34_37C.z) (Nat.two_pow_pos _)) (2 ^ 32) ≤
      ofNat q * ofFrac 1 (2 ^ 8192) (Nat.two_pow_pos 8192) :=
    mul_le_mul_left _ pow_half_8192
  exact le_trans h1 (ofFrac_pow2_mul_le (a := q) (b := 34) (c := 8158) (d := 8192) hq (by decide))

/-- **`B32_37` message-counter search failure bound at `maxMsgCtr = 2^32`**, `q ≤ 2^32`:
`Pr[msgSearchFailed] ≤ Q / 2^128 + 1 / 2^8160`. -/
theorem B32_37_msg_search_fail_le {seed : Bytes} (hseed : seed.length = 16)
    {maxWotsCtr Q q : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hq : q ≤ 2 ^ 32) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubFull B32_37 seed maxWotsCtr (2 ^ 32) Q q A) msgSearchFailed ≤
      ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac 1 (2 ^ 8160) (Nat.two_pow_pos 8160) := by
  have hv : B32_37.Valid := (Params.valid_iff B32_37).mp (by decide)
  refine le_trans (prob_msgSearchFailed_le hv hseed hmaxW (Nat.le_refl _) Q q A) ?_
  refine add_le_add (le_refl _) ?_
  have h1 : ofNat q * nnqPow (ofFrac (2 ^ B32_37.z - 1) (2 ^ B32_37.z) (Nat.two_pow_pos _)) (2 ^ 32) ≤
      ofNat q * ofFrac 1 (2 ^ 8192) (Nat.two_pow_pos 8192) :=
    mul_le_mul_left _ pow_half_8192
  exact le_trans h1 (ofFrac_pow2_mul_le (a := q) (b := 32) (c := 8160) (d := 8192) hq (by decide))

private theorem B34_37C_base_le {Q q : Nat} (hq : q ≤ 2 ^ 34) :
    ofFrac (3 * Q + 2 * B34_37C.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat (Q + 1) * epsBin q B34_37C.h B34_37C.a B34_37C.k B34_37C.z ≤
      ofFrac (13 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) := by
  have hcap : epsBin q B34_37C.h B34_37C.a B34_37C.k B34_37C.z ≤
      ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) := B34_37C_fors_cap hq
  refine le_trans (add_le_add (le_refl _) (mul_le_mul_left _ hcap)) ?_
  have hc : B34_37C.hashCalls = 430 := by decide
  rw [hc]
  have hleft : ofFrac (3 * Q + 2 * 430) (2 ^ 128) (Nat.two_pow_pos 128) =
      ofFrac (12 * Q + 3440) (2 ^ 130) (Nat.two_pow_pos 130) := by
    rw [ofFrac_scale_pow2 (k := 2) (b := 130) (by decide)]
    have hnum : 2 ^ 2 * (3 * Q + 2 * 430) = 12 * Q + 3440 := by omega
    rw [hnum]
  have hmul : ofNat (Q + 1) * ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) =
      ofFrac (Q + 1) (2 ^ 130) (Nat.two_pow_pos 130) := by
    change ofFrac (Q + 1) 1 (by decide) * ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) = _
    rw [mul_ofFrac, NNQ.eq_iff]; simp
  rw [hleft, hmul, add_ofFrac_same]
  have hnum : 12 * Q + 3440 + (Q + 1) = 13 * Q + 3441 := by omega
  rw [hnum]; exact le_refl _

private theorem B32_37_base_le {Q q : Nat} (hq : q ≤ 2 ^ 32) :
    ofFrac (3 * Q + 2 * B32_37.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat (Q + 1) * epsBin q B32_37.h B32_37.a B32_37.k B32_37.z ≤
      ofFrac (13 * Q + 3409) (2 ^ 130) (Nat.two_pow_pos 130) := by
  have hcap : epsBin q B32_37.h B32_37.a B32_37.k B32_37.z ≤
      ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) := B32_37_fors_cap hq
  refine le_trans (add_le_add (le_refl _) (mul_le_mul_left _ hcap)) ?_
  have hc : B32_37.hashCalls = 426 := by decide
  rw [hc]
  have hleft : ofFrac (3 * Q + 2 * 426) (2 ^ 128) (Nat.two_pow_pos 128) =
      ofFrac (12 * Q + 3408) (2 ^ 130) (Nat.two_pow_pos 130) := by
    rw [ofFrac_scale_pow2 (k := 2) (b := 130) (by decide)]
    have hnum : 2 ^ 2 * (3 * Q + 2 * 426) = 12 * Q + 3408 := by omega
    rw [hnum]
  have hmul : ofNat (Q + 1) * ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) =
      ofFrac (Q + 1) (2 ^ 130) (Nat.two_pow_pos 130) := by
    change ofFrac (Q + 1) 1 (by decide) * ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) = _
    rw [mul_ofFrac, NNQ.eq_iff]; simp
  rw [hleft, hmul, add_ofFrac_same]
  have hnum : 12 * Q + 3408 + (Q + 1) = 13 * Q + 3409 := by omega
  rw [hnum]; exact le_refl _

/-- **`B34_37C` win or search failure in the full specification game**
(`maxWotsCtr = maxMsgCtr = 2^32`, `q ≤ 2^34` (about 17.2 billion)):
`Pr[win ∨ anySearchFailed] ≤ (13·Q + 3441) / 2^130 + 1 / 2^8157`. -/
theorem B34_37C_suf_cma_uniform_pub_or_fail_tight {seed : Bytes} (hseed : seed.length = 16)
    {Q q : Nat} (hq : q ≤ 2 ^ 34) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubFull B34_37C seed (2 ^ 32) (2 ^ 32) Q q A)
        (fun r => uniformGameWins r ∨ anySearchFailed r) ≤
      ofFrac (13 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) +
      ofFrac 1 (2 ^ 8157) (Nat.two_pow_pos 8157) := by
  have hv : B34_37C.Valid := (Params.valid_iff B34_37C).mp (by decide)
  refine le_trans (rom_suf_cma_security_uniform_pub_or_fail hv hseed (Nat.le_refl _) (Nat.le_refl _) Q q A) ?_
  have hm : ofNat q * nnqPow (ofFrac (2 ^ B34_37C.z - 1) (2 ^ B34_37C.z) (Nat.two_pow_pos _)) (2 ^ 32) ≤
      ofFrac 1 (2 ^ 8158) (Nat.two_pow_pos 8158) :=
    le_trans (mul_le_mul_left _ pow_half_8192)
      (ofFrac_pow2_mul_le (a := q) (b := 34) (c := 8158) (d := 8192) hq (by decide))
  rw [add_assoc]
  exact add_le_add (B34_37C_base_le hq)
    (le_trans (add_le_add B34_37C_wots_search_fail_le hm)
      (ofFrac_add_pow_le (a := 8158) (b := 16348) (c := 8157) (by decide) (by decide)))

/-- **`B32_37` win or search failure in the full specification game**
(`maxWotsCtr = maxMsgCtr = 2^32`, `q ≤ 2^32` (about 4.3 billion)):
`Pr[win ∨ anySearchFailed] ≤ (13·Q + 3409) / 2^130 + 1 / 2^8159`. -/
theorem B32_37_suf_cma_uniform_pub_or_fail_tight {seed : Bytes} (hseed : seed.length = 16)
    {Q q : Nat} (hq : q ≤ 2 ^ 32) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubFull B32_37 seed (2 ^ 32) (2 ^ 32) Q q A)
        (fun r => uniformGameWins r ∨ anySearchFailed r) ≤
      ofFrac (13 * Q + 3409) (2 ^ 130) (Nat.two_pow_pos 130) +
      ofFrac 1 (2 ^ 8159) (Nat.two_pow_pos 8159) := by
  have hv : B32_37.Valid := (Params.valid_iff B32_37).mp (by decide)
  refine le_trans (rom_suf_cma_security_uniform_pub_or_fail hv hseed (Nat.le_refl _) (Nat.le_refl _) Q q A) ?_
  have hm : ofNat q * nnqPow (ofFrac (2 ^ B32_37.z - 1) (2 ^ B32_37.z) (Nat.two_pow_pos _)) (2 ^ 32) ≤
      ofFrac 1 (2 ^ 8160) (Nat.two_pow_pos 8160) :=
    le_trans (mul_le_mul_left _ pow_half_8192)
      (ofFrac_pow2_mul_le (a := q) (b := 32) (c := 8160) (d := 8192) hq (by decide))
  rw [add_assoc]
  exact add_le_add (B32_37_base_le hq)
    (le_trans (add_le_add B32_37_wots_search_fail_le hm)
      (ofFrac_add_pow_le (a := 8160) (b := 16350) (c := 8159) (by decide) (by decide)))

private theorem prob_uniformGameWins_eq (p : Params) (seed : Bytes) (maxWotsCtr maxMsgCtr Q q : Nat)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubFull p seed maxWotsCtr maxMsgCtr Q q A) uniformGameWins =
      prob (sufCmaGameUniformPub p seed maxWotsCtr maxMsgCtr Q q A) (· = true) :=
  (sufCmaGameUniformPub_eq_full p seed maxWotsCtr maxMsgCtr Q q A).symm

/-- Explicit sum form (`Pr[win] + Pr[wotsSearchFailed]`) for `B34_37C` at `2^32`, `q ≤ 2^34`. -/
theorem B34_37C_suf_cma_uniform_pub_add_wots_fail {seed : Bytes} (hseed : seed.length = 16)
    {Q q : Nat} (hq : q ≤ 2 ^ 34) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubFull B34_37C seed (2 ^ 32) (2 ^ 32) Q q A) uniformGameWins +
      prob (sufCmaGameUniformPubFull B34_37C seed (2 ^ 32) (2 ^ 32) Q q A) wotsSearchFailed ≤
      ofFrac (13 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) +
      ofFrac 1 (2 ^ 16348) (Nat.two_pow_pos 16348) := by
  have hwin : prob (sufCmaGameUniformPubFull B34_37C seed (2 ^ 32) (2 ^ 32) Q q A) uniformGameWins ≤
      ofFrac (13 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) := by
    rw [prob_uniformGameWins_eq]
    exact B34_37C_suf_cma_uniform_pub_tight hseed (Nat.le_refl _) (Nat.le_refl _) hq A
  rw [prob_wotsSearchFailed_eq]
  exact add_le_add hwin B34_37C_wots_search_fail_le

/-- Explicit sum form (`Pr[win] + Pr[wotsSearchFailed]`) for `B32_37` at `2^32`, `q ≤ 2^32`. -/
theorem B32_37_suf_cma_uniform_pub_add_wots_fail {seed : Bytes} (hseed : seed.length = 16)
    {Q q : Nat} (hq : q ≤ 2 ^ 32) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubFull B32_37 seed (2 ^ 32) (2 ^ 32) Q q A) uniformGameWins +
      prob (sufCmaGameUniformPubFull B32_37 seed (2 ^ 32) (2 ^ 32) Q q A) wotsSearchFailed ≤
      ofFrac (13 * Q + 3409) (2 ^ 130) (Nat.two_pow_pos 130) +
      ofFrac 1 (2 ^ 16350) (Nat.two_pow_pos 16350) := by
  have hwin : prob (sufCmaGameUniformPubFull B32_37 seed (2 ^ 32) (2 ^ 32) Q q A) uniformGameWins ≤
      ofFrac (13 * Q + 3409) (2 ^ 130) (Nat.two_pow_pos 130) := by
    rw [prob_uniformGameWins_eq]
    exact B32_37_suf_cma_uniform_pub_tight hseed (Nat.le_refl _) (Nat.le_refl _) hq A
  rw [prob_wotsSearchFailed_eq]
  exact add_le_add hwin B32_37_wots_search_fail_le

private theorem nnq_add_four_swap (a b c d : NNQ) :
    a + (b + (c + d)) = (a + c) + (b + d) := by
  simp only [add_assoc]
  congr 1
  rw [← add_assoc b c d, add_comm b c, add_assoc]

/-- Explicit sum form (`Pr[win] + Pr[anySearchFailed]`) for `B34_37C` at `2^32`, `q ≤ 2^34`. -/
theorem B34_37C_suf_cma_uniform_pub_add_any_fail {seed : Bytes} (hseed : seed.length = 16)
    {Q q : Nat} (hq : q ≤ 2 ^ 34) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubFull B34_37C seed (2 ^ 32) (2 ^ 32) Q q A) uniformGameWins +
      prob (sufCmaGameUniformPubFull B34_37C seed (2 ^ 32) (2 ^ 32) Q q A) anySearchFailed ≤
      ofFrac (17 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) +
      ofFrac 1 (2 ^ 8157) (Nat.two_pow_pos 8157) := by
  have hfail : prob (sufCmaGameUniformPubFull B34_37C seed (2 ^ 32) (2 ^ 32) Q q A) anySearchFailed ≤
      prob (sufCmaGameUniformPubFull B34_37C seed (2 ^ 32) (2 ^ 32) Q q A) wotsSearchFailed +
      prob (sufCmaGameUniformPubFull B34_37C seed (2 ^ 32) (2 ^ 32) Q q A) msgSearchFailed :=
    prob_or_le _ _ _
  have hwin : prob (sufCmaGameUniformPubFull B34_37C seed (2 ^ 32) (2 ^ 32) Q q A) uniformGameWins ≤
      ofFrac (13 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) := by
    rw [prob_uniformGameWins_eq]
    exact B34_37C_suf_cma_uniform_pub_tight hseed (Nat.le_refl _) (Nat.le_refl _) hq A
  have hmsg := B34_37C_msg_search_fail_le hseed (Nat.le_refl _) hq A
  have hw : prob (sufCmaGameUniformPubFull B34_37C seed (2 ^ 32) (2 ^ 32) Q q A) wotsSearchFailed ≤
      ofFrac 1 (2 ^ 16348) (Nat.two_pow_pos 16348) := by
    rw [prob_wotsSearchFailed_eq]; exact B34_37C_wots_search_fail_le
  have h1 := add_le_add hwin (le_trans hfail (add_le_add hw hmsg))
  have hq4 : ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) = ofFrac (4 * Q) (2 ^ 130) (Nat.two_pow_pos 130) :=
    ofFrac_scale_pow2 (n := Q) (k := 2) (a := 128) (b := 130) (by decide)
  refine le_trans h1 ?_
  rw [hq4, nnq_add_four_swap, add_ofFrac_same]
  have hnum : 13 * Q + 3441 + 4 * Q = 17 * Q + 3441 := by omega
  rw [hnum]
  exact add_le_add (le_refl _) (ofFrac_add_pow_le (a := 8158) (b := 16348) (c := 8157) (by decide) (by decide))

/-- Explicit sum form (`Pr[win] + Pr[anySearchFailed]`) for `B32_37` at `2^32`, `q ≤ 2^32`. -/
theorem B32_37_suf_cma_uniform_pub_add_any_fail {seed : Bytes} (hseed : seed.length = 16)
    {Q q : Nat} (hq : q ≤ 2 ^ 32) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubFull B32_37 seed (2 ^ 32) (2 ^ 32) Q q A) uniformGameWins +
      prob (sufCmaGameUniformPubFull B32_37 seed (2 ^ 32) (2 ^ 32) Q q A) anySearchFailed ≤
      ofFrac (17 * Q + 3409) (2 ^ 130) (Nat.two_pow_pos 130) +
      ofFrac 1 (2 ^ 8159) (Nat.two_pow_pos 8159) := by
  have hfail : prob (sufCmaGameUniformPubFull B32_37 seed (2 ^ 32) (2 ^ 32) Q q A) anySearchFailed ≤
      prob (sufCmaGameUniformPubFull B32_37 seed (2 ^ 32) (2 ^ 32) Q q A) wotsSearchFailed +
      prob (sufCmaGameUniformPubFull B32_37 seed (2 ^ 32) (2 ^ 32) Q q A) msgSearchFailed :=
    prob_or_le _ _ _
  have hwin : prob (sufCmaGameUniformPubFull B32_37 seed (2 ^ 32) (2 ^ 32) Q q A) uniformGameWins ≤
      ofFrac (13 * Q + 3409) (2 ^ 130) (Nat.two_pow_pos 130) := by
    rw [prob_uniformGameWins_eq]
    exact B32_37_suf_cma_uniform_pub_tight hseed (Nat.le_refl _) (Nat.le_refl _) hq A
  have hmsg := B32_37_msg_search_fail_le hseed (Nat.le_refl _) hq A
  have hw : prob (sufCmaGameUniformPubFull B32_37 seed (2 ^ 32) (2 ^ 32) Q q A) wotsSearchFailed ≤
      ofFrac 1 (2 ^ 16350) (Nat.two_pow_pos 16350) := by
    rw [prob_wotsSearchFailed_eq]; exact B32_37_wots_search_fail_le
  have h1 := add_le_add hwin (le_trans hfail (add_le_add hw hmsg))
  have hq4 : ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) = ofFrac (4 * Q) (2 ^ 130) (Nat.two_pow_pos 130) :=
    ofFrac_scale_pow2 (n := Q) (k := 2) (a := 128) (b := 130) (by decide)
  refine le_trans h1 ?_
  rw [hq4, nnq_add_four_swap, add_ofFrac_same]
  have hnum : 13 * Q + 3409 + 4 * Q = 17 * Q + 3409 := by omega
  rw [hnum]
  exact add_le_add (le_refl _) (ofFrac_add_pow_le (a := 8160) (b := 16350) (c := 8159) (by decide) (by decide))

/-! ## Section 8: Overwhelming replay acceptance at `2^32` -/

private theorem one_le_prod_add_comp {a b ca cb : NNQ} (ha : a + ca = 1) (hb : b + cb = 1) :
    (1 : NNQ) ≤ a * b + (ca + cb) := by
  have h1 : (a + ca) * (b + cb) = 1 := by rw [ha, hb, mul_one]
  rw [left_distrib, right_distrib, right_distrib] at h1
  have hle : a * b + (ca * b + (a * cb + ca * cb)) ≤ a * b + (ca + cb) := by
    refine add_le_add (le_refl _) ?_
    have hcb : ca * b ≤ ca := by
      have hb1 : b ≤ 1 := by rw [← hb]; have := add_le_add (le_refl b) (zero_le cb); rwa [add_zero] at this
      have := mul_le_mul_left ca hb1
      rwa [mul_one] at this
    have hac : a * cb + ca * cb ≤ cb := by
      rw [← right_distrib, ha, one_mul]; exact le_refl cb
    exact add_le_add hcb hac
  have hre : a * b + ca * b + (a * cb + ca * cb) = a * b + (ca * b + (a * cb + ca * cb)) := add_assoc ..
  rw [hre] at h1
  exact h1 ▸ hle

/-- For `B34_37C` at `maxWotsCtr = maxMsgCtr = 2^32`, `replayAdv ctx msg` makes one signing
query with `ctx.length ≤ 255` and no hash queries. In `sufCmaGameUniformPubFull`, `Fv.verify`
accepts the replay with probability at least `1 − 1 / 2^8191`. -/
theorem B34_37C_replayAdv_uniformPub_verifies_ge {seed : Bytes} (hseed : seed.length = 16)
    {ctx msg : Bytes} (hctx : ctx.length ≤ 255) :
    (1 : NNQ) ≤
      prob (sufCmaGameUniformPubFull B34_37C seed (2 ^ 32) (2 ^ 32) 0 1 (fun _ => replayAdv ctx msg))
        (fun
          | none => False
          | some (_, _, _, _, st, vr) =>
            vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) +
      ofFrac 1 (2 ^ 8191) (Nat.two_pow_pos 8191) := by
  have hv : B34_37C.Valid := (Params.valid_iff B34_37C).mp (by decide)
  have hrew := replayAdv_uniformPub_verifies_eq hv hseed (Nat.le_refl _) (Nat.le_refl _) (msg := msg) hctx
  have ha : prob (samplePubWithWotsCtr B34_37C (2 ^ 32)) (·.isSome = true) +
      prob (samplePubWithWotsCtr B34_37C (2 ^ 32)) (·.isNone = true) = 1 := by
    unfold prob; rw [← expect_add]
    exact (expect_congr _ fun x => by cases x <;> simp [zero_add, add_zero]).trans (expect_const _ 1)
  have hb : prob (sampleCtrTrace B34_37C (2 ^ 32)) (fun tr => tr.acc.isSome = true) +
      prob (sampleCtrTrace B34_37C (2 ^ 32)) (fun tr => tr.acc.isNone = true) = 1 := by
    unfold prob; rw [← expect_add]
    exact (expect_congr _ fun tr => by cases h : tr.acc <;> simp [h, zero_add, add_zero]).trans (expect_const _ 1)
  have h1 := one_le_prod_add_comp ha hb
  have hcb : prob (sampleCtrTrace B34_37C (2 ^ 32)) (fun tr => tr.acc.isNone = true) ≤
      ofFrac 1 (2 ^ 8192) (Nat.two_pow_pos 8192) := by
    rw [prob_sampleCtrTrace_fail_exact hv]; exact pow_half_8192
  have hres := le_trans h1 (add_le_add (le_refl _)
    (le_trans (add_le_add B34_37C_wots_search_fail_le hcb)
      (ofFrac_add_pow_le (a := 8192) (b := 16348) (c := 8191) (by decide) (by decide))))
  exact hrew ▸ hres

/-- For `B32_37` at `maxWotsCtr = maxMsgCtr = 2^32`, `replayAdv ctx msg` makes one signing
query with `ctx.length ≤ 255` and no hash queries. In `sufCmaGameUniformPubFull`, `Fv.verify`
accepts the replay with probability at least `1 − 1 / 2^8191`. -/
theorem B32_37_replayAdv_uniformPub_verifies_ge {seed : Bytes} (hseed : seed.length = 16)
    {ctx msg : Bytes} (hctx : ctx.length ≤ 255) :
    (1 : NNQ) ≤
      prob (sufCmaGameUniformPubFull B32_37 seed (2 ^ 32) (2 ^ 32) 0 1 (fun _ => replayAdv ctx msg))
        (fun
          | none => False
          | some (_, _, _, _, st, vr) =>
            vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) +
      ofFrac 1 (2 ^ 8191) (Nat.two_pow_pos 8191) := by
  have hv : B32_37.Valid := (Params.valid_iff B32_37).mp (by decide)
  have hrew := replayAdv_uniformPub_verifies_eq hv hseed (Nat.le_refl _) (Nat.le_refl _) (msg := msg) hctx
  have ha : prob (samplePubWithWotsCtr B32_37 (2 ^ 32)) (·.isSome = true) +
      prob (samplePubWithWotsCtr B32_37 (2 ^ 32)) (·.isNone = true) = 1 := by
    unfold prob; rw [← expect_add]
    exact (expect_congr _ fun x => by cases x <;> simp [zero_add, add_zero]).trans (expect_const _ 1)
  have hb : prob (sampleCtrTrace B32_37 (2 ^ 32)) (fun tr => tr.acc.isSome = true) +
      prob (sampleCtrTrace B32_37 (2 ^ 32)) (fun tr => tr.acc.isNone = true) = 1 := by
    unfold prob; rw [← expect_add]
    exact (expect_congr _ fun tr => by cases h : tr.acc <;> simp [h, zero_add, add_zero]).trans (expect_const _ 1)
  have h1 := one_le_prod_add_comp ha hb
  have hcb : prob (sampleCtrTrace B32_37 (2 ^ 32)) (fun tr => tr.acc.isNone = true) ≤
      ofFrac 1 (2 ^ 8192) (Nat.two_pow_pos 8192) := by
    rw [prob_sampleCtrTrace_fail_exact hv]; exact pow_half_8192
  have hres := le_trans h1 (add_le_add (le_refl _)
    (le_trans (add_le_add B32_37_wots_search_fail_le hcb)
      (ofFrac_add_pow_le (a := 8192) (b := 16350) (c := 8191) (by decide) (by decide))))
  exact hrew ▸ hres

end Security
end Fv
