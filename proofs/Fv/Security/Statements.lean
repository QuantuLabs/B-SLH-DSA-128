import Fv.Security.Rom
import Fv.Security.Concrete

/-! # Pinned statements

Each theorem below restates, in full, the type of a main theorem of `Fv/Security` and is proved by that
theorem alone, so a change to one of those statements makes this module fail to build. -/

namespace Fv
namespace Security

open NNQ Dist Fv.Sets

theorem pinned_suf_cma_extraction : ∀ [HashModel] {p : Params}, p.valid = true → ∀ {seed skSeed : Bytes},
    seed.length = 16 → ∀ (wctr : Nat → Nat → Bytes → Bytes) (qs : List SignRecord),
    TranscriptValid p seed skSeed wctr qs → ∀ {ctx msg sig : Bytes},
    verify p (seed ++ pkRoot p seed skSeed) ctx msg sig = true →
    (∀ e ∈ qs, (ctx, msg, sig) ≠ (e.ctx, e.msg, (e.sig p seed skSeed wctr).bytes)) →
    let log := (verifyT p (seed ++ pkRoot p seed skSeed) ctx msg sig).log
    TargetCollision p seed skSeed wctr log ∨ WotsPreimage p seed skSeed wctr qs log ∨
      ForsPreimage p seed skSeed qs log ∨ ForsSubsetHit p seed skSeed qs ctx msg sig :=
  @suf_cma_extraction

theorem pinned_euf_cma_extraction : ∀ [HashModel] {p : Params}, p.valid = true → ∀ {seed skSeed : Bytes},
    seed.length = 16 → ∀ (wctr : Nat → Nat → Bytes → Bytes) (qs : List SignRecord),
    TranscriptValid p seed skSeed wctr qs → ∀ {ctx msg sig : Bytes},
    verify p (seed ++ pkRoot p seed skSeed) ctx msg sig = true →
    (∀ e ∈ qs, (ctx, msg) ≠ (e.ctx, e.msg)) →
    let log := (verifyT p (seed ++ pkRoot p seed skSeed) ctx msg sig).log
    TargetCollision p seed skSeed wctr log ∨ WotsPreimage p seed skSeed wctr qs log ∨
      ForsPreimage p seed skSeed qs log ∨ ForsSubsetHit p seed skSeed qs ctx msg sig :=
  @euf_cma_extraction

theorem pinned_fors_avg_binomial : ∀ (p : Params) (q : Nat),
    ofFrac (sumTranscripts (2 ^ p.h) (2 ^ p.a) p.k q (fun tr => hitCount (2 ^ p.h) (2 ^ p.a) p.k (trOpened tr)))
        ((2 ^ p.h * (2 ^ p.a) ^ p.k) ^ q * 2 ^ (p.k * p.a + p.h + p.z))
        (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (Nat.two_pow_pos p.h) (Nat.pow_pos (Nat.two_pow_pos p.a))))
          (Nat.two_pow_pos _)) =
      epsBin q p.h p.a p.k p.z :=
  fors_avg_binomial

theorem pinned_fors_binomial_le_touchard : ∀ (q h a k z : Nat), epsBin q h a k z ≤ epsTouchard q h a k z :=
  fors_binomial_le_touchard

theorem pinned_rom_suf_cma_security : ∀ {p : Params}, p.Valid → ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}, ValidPubTable p Y_pub wctr →
    ∀ (Q q : Nat) (A : Bytes → Adv Q q), prob (sufCmaGame p seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) + ofNat (Q + 1) * epsBin q p.h p.a p.k p.z :=
  @rom_suf_cma_security

theorem pinned_rom_suf_cma_security_touchard : ∀ {p : Params}, p.Valid → ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}, ValidPubTable p Y_pub wctr →
    ∀ (Q q : Nat) (A : Bytes → Adv Q q), prob (sufCmaGame p seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
        ofNat (Q + 1) * epsTouchard q p.h p.a p.k p.z :=
  @rom_suf_cma_security_touchard

theorem pinned_rom_suf_cma_security_rand_bind : ∀ {p : Params}, p.Valid → ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}, ValidPubTable p Y_pub wctr →
    ∀ (Q q : Nat) (A : Bytes → Adv Q q), prob (sufCmaGameRandBind p seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) + ofNat (Q + 1) * epsBin q p.h p.a p.k p.z :=
  @rom_suf_cma_security_rand_bind

theorem pinned_B34_37C_suf_cma : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}, ValidPubTable B34_37C Y_pub wctr →
    ∀ {Q q : Nat}, q ≤ 2 ^ 34 → ∀ (A : Bytes → Adv Q q),
    prob (sufCmaGame B34_37C seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 861) (2 ^ 128) (Nat.two_pow_pos 128) :=
  @B34_37C_suf_cma

theorem pinned_B32_37_suf_cma : ∀ {seed : Bytes}, seed.length = 16 →
    ∀ {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}, ValidPubTable B32_37 Y_pub wctr →
    ∀ {Q q : Nat}, q ≤ 2 ^ 32 → ∀ (A : Bytes → Adv Q q),
    prob (sufCmaGame B32_37 seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 853) (2 ^ 128) (Nat.two_pow_pos 128) :=
  @B32_37_suf_cma

end Security
end Fv
