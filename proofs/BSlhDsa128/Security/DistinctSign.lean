import BSlhDsa128.Security.HmacRandomiser

/-! # Hedged signing security when each `(ctx, msg)` is signed at most once

Defines the adaptive adversary class `Adv.DistinctSign` in which no `(ctx, msg)` pair is queried of
the signing oracle twice along any path of the query tree, and establishes non-vacuity of the class
(`replayAdv_distinctSign`, `signListAdv_distinctSign`, `distinctSignAdv_distinctSign`,
`not_signTwiceAdv_distinctSign`). -/

namespace BSlhDsa128
namespace Security

open NNQ Dist BSlhDsa128.Sets

/-! ## Section 1: The `Adv.DistinctSign` adversary class and non-vacuity -/

/-- Predicate stating that along every execution path of `A`, no `(ctx, msg)` pair is queried
of the signing oracle twice, nor repeats any pair already in `seen`. -/
def Adv.DistinctSign : ∀ {Q q : Nat}, List (Bytes × Bytes) → Adv Q q → Prop
  | _, _, _, .output _ _ _ => True
  | _, _, seen, .hashQuery _ k => ∀ v, (k v).DistinctSign seen
  | _, _, seen, .signQuery ctx msg k =>
    (ctx, msg) ∉ seen ∧ ∀ res, (k res).DistinctSign ((ctx, msg) :: seen)

/-- Monotonicity of `Adv.DistinctSign` under shrinking `seen`. -/
theorem Adv.DistinctSign.mono : ∀ {Q q : Nat} {A : Adv Q q} {seen1 seen2 : List (Bytes × Bytes)},
    (∀ x ∈ seen1, x ∈ seen2) → A.DistinctSign seen2 → A.DistinctSign seen1
  | _, _, .output _ _ _, _, _, _, _ => trivial
  | _, _, .hashQuery _ _, _, _, hsub, h => fun v => Adv.DistinctSign.mono hsub (h v)
  | _, _, .signQuery ctx msg _, _, _, hsub, h =>
    ⟨fun hm => h.1 (hsub (ctx, msg) hm), fun res =>
      Adv.DistinctSign.mono (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hr
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hsub x hr)) (h.2 res)⟩

/-- The one-query replay adversary used by the existing non-vacuity theorems satisfies
`Adv.DistinctSign []`. -/
theorem replayAdv_distinctSign (ctx msg : Bytes) :
    (replayAdv ctx msg).DistinctSign [] := by
  refine ⟨by simp, fun res => ?_⟩
  cases res <;> trivial

/-- The two-query same-message adversary `signTwiceAdv` does not satisfy `Adv.DistinctSign []`. -/
theorem not_signTwiceAdv_distinctSign (ctx msg : Bytes) :
    ¬ (signTwiceAdv ctx msg).DistinctSign [] := by
  rintro ⟨_, hcont⟩
  exact (hcont none).1 (List.mem_cons_self ..)

/-- Adversary that asks the signing oracle for each `(ctx, msg)` in `reqs` in order and outputs
the last returned signature (or `out` if none was returned). -/
def signListAdv (out : Bytes × Bytes × Bytes) : (reqs : List (Bytes × Bytes)) → Adv 0 reqs.length
  | [] => .output out.1 out.2.1 out.2.2
  | (ctx, msg) :: rest =>
    .signQuery ctx msg fun
      | some parts => signListAdv (ctx, msg, parts.bytes) rest
      | none => signListAdv out rest

/-- Any list of pairwise distinct `(ctx, msg)` requests disjoint from `seen` gives an adversary
satisfying `Adv.DistinctSign seen`. -/
theorem signListAdv_distinctSign : ∀ (out : Bytes × Bytes × Bytes)
    {reqs seen : List (Bytes × Bytes)},
    reqs.Nodup → (∀ x ∈ reqs, x ∉ seen) →
    (signListAdv out reqs).DistinctSign seen
  | _, [], _, _, _ => trivial
  | out, (ctx, msg) :: rest, seen, hnd, hdisj => by
    rw [List.nodup_cons] at hnd
    refine ⟨hdisj (ctx, msg) (List.mem_cons_self ..), fun res => ?_⟩
    have hdisj' : ∀ x ∈ rest, x ∉ (ctx, msg) :: seen := fun x hx hmem => by
      rcases List.mem_cons.mp hmem with rfl | hseen
      · exact hnd.1 hx
      · exact hdisj x (List.mem_cons_of_mem _ hx) hseen
    cases res with
    | some parts => exact signListAdv_distinctSign (ctx, msg, parts.bytes) hnd.2 hdisj'
    | none => exact signListAdv_distinctSign out hnd.2 hdisj'

/-- Adversary making `q` signing queries on pairwise distinct messages
`List.replicate start 0, …, List.replicate (start + q − 1) 0` under context `ctx`. -/
def distinctSignAdvFrom (ctx : Bytes) (out : Bytes × Bytes × Bytes) : Nat → (q : Nat) → Adv 0 q
  | _, 0 => .output out.1 out.2.1 out.2.2
  | start, q + 1 =>
    .signQuery ctx (List.replicate start 0) fun
      | some parts => distinctSignAdvFrom ctx (ctx, List.replicate start 0, parts.bytes) (start + 1) q
      | none => distinctSignAdvFrom ctx out (start + 1) q

/-- Concrete adversary in `Adv 0 q` asking `q` pairwise distinct messages under context `ctx`. -/
def distinctSignAdv (ctx : Bytes) (q : Nat) : Adv 0 q :=
  distinctSignAdvFrom ctx ([], [], []) 0 q

private theorem distinctSignAdvFrom_distinctSign (ctx : Bytes) :
    ∀ (out : Bytes × Bytes × Bytes) (start q : Nat) (seen : List (Bytes × Bytes)),
      (∀ x ∈ seen, x.2.length < start) →
      (distinctSignAdvFrom ctx out start q).DistinctSign seen
  | _, _, 0, _, _ => trivial
  | out, start, q + 1, seen, hlt => by
    refine ⟨fun hmem => ?_, fun res => ?_⟩
    · have h := hlt (ctx, List.replicate start 0) hmem
      simp only [List.length_replicate] at h
      omega
    · have hlt' : ∀ x ∈ (ctx, List.replicate start 0) :: seen, x.2.length < start + 1 := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hr
        · simp only [List.length_replicate]; omega
        · exact Nat.lt_trans (hlt x hr) (Nat.lt_succ_self start)
      cases res with
      | some parts =>
        exact distinctSignAdvFrom_distinctSign ctx (ctx, List.replicate start 0, parts.bytes)
          (start + 1) q ((ctx, List.replicate start 0) :: seen) hlt'
      | none =>
        exact distinctSignAdvFrom_distinctSign ctx out (start + 1) q
          ((ctx, List.replicate start 0) :: seen) hlt'

/-- For every `ctx` and every `q`, `distinctSignAdv ctx q` asks `q` pairwise distinct messages and
satisfies `Adv.DistinctSign []`. -/
theorem distinctSignAdv_distinctSign (ctx : Bytes) (q : Nat) :
    (distinctSignAdv ctx q).DistinctSign [] :=
  distinctSignAdvFrom_distinctSign ctx ([], [], []) 0 q [] (by simp)

end Security
end BSlhDsa128
