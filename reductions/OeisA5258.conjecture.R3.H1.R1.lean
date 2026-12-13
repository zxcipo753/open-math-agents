import OMAReductions.R_OeisA5258_conjecture_R3
import Mathlib.NumberTheory.Chebyshev

/-!
# Primes in `(3 * 2^b, 4 * 2^b]` from two Chebyshev bounds

The parent hypothesis asks for a prime in `(3 * 2^b, 4 * 2^b]` for every `b ≥ 1`.

For `b ≥ 19` both endpoints are at least `2^20`. A lower bound `θ x ≥ (9/10) x` at `x = 4n` and an
upper bound `θ x ≤ (23/20) x` at `x = 3n` (with `n = 2^b`) give `θ (4n) ≥ 36n/10 > 345n/100 ≥ θ (3n)`.
If no prime lay in `(3n, 4n]`, the two sums defining `θ` would run over the same primes, so the
Chebyshev function would not increase. Hence a prime exists in the interval.

For `1 ≤ b ≤ 18` explicit primes are given: `7, 13, 29, 53, 97, 193, 389, 769, 1543, 3079, 6151,
12289, 24593, 49157, 98317, 196613, 393241, 786433`.

The two hypotheses are Chebyshev-type bounds for `θ` beyond `2^20`. Both hold with room to spare
(`θ x / x` is within one percent of `1` there). Chebyshev's elementary method gives
`ψ x ≥ 0.92 x - O(log x)` and `ψ x ≤ 1.106 x + O(log² x)`, and `ψ - θ = O(√x log x)`.
Mathlib's current constants (`log 2` and `log 4`) are too weak for this interval: they would
need a ratio above `3/4`.
-/

namespace OMA.R_OeisA5258_conjecture_R3_H1_R1

open Chebyshev

/-- Chebyshev lower bound for `θ` beyond `2^20`. -/
def H1 : Prop :=
  ∀ x : ℝ, 2 ^ 20 ≤ x → (9 / 10 : ℝ) * x ≤ Chebyshev.theta x

/-- Chebyshev upper bound for `θ` beyond `2^20`. -/
def H2 : Prop :=
  ∀ x : ℝ, 2 ^ 20 ≤ x → Chebyshev.theta x ≤ (23 / 20 : ℝ) * x

/-- If `θ` strictly increases from `a` to `c`, then some prime lies in `(a, c]`. -/
theorem exists_prime_of_theta_lt (a c : ℕ) (hlt : Chebyshev.theta a < Chebyshev.theta c) :
    ∃ p : ℕ, p.Prime ∧ a < p ∧ p ≤ c := by
  by_contra hno
  push Not at hno
  have hac : a ≤ c := by
    by_contra hca
    push Not at hca
    have hmono := Chebyshev.theta_mono (show (c : ℝ) ≤ a by exact_mod_cast hca.le)
    linarith
  have hset : (Finset.Ioc 0 c).filter Nat.Prime = (Finset.Ioc 0 a).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h0, hpc⟩, hp⟩
      refine ⟨⟨h0, ?_⟩, hp⟩
      by_contra hpa
      push Not at hpa
      exact absurd hpc (not_le.mpr (hno p hp hpa))
    · rintro ⟨⟨h0, hpa⟩, hp⟩
      exact ⟨⟨h0, hpa.trans hac⟩, hp⟩
  have heq : Chebyshev.theta c = Chebyshev.theta a := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast, Nat.floor_natCast, hset]
  linarith

theorem main : H1 → H2 → OMA.R_OeisA5258_conjecture_R3.H1 := by
  intro hlow hup b hb
  by_cases hsmall : b ≤ 18
  · interval_cases b
    · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨193, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨389, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨769, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1543, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3079, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨6151, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨12289, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨24593, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨49157, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨98317, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨196613, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨393241, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨786433, by norm_num, by norm_num, by norm_num⟩
  · push Not at hsmall
    have hpow : (2 : ℕ) ^ 19 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hsmall
    have hpowR : (2 : ℝ) ^ 19 ≤ ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast hpow
    have h3 : (2 : ℝ) ^ 20 ≤ ((2 ^ b * 3 : ℕ) : ℝ) := by
      push_cast at hpowR ⊢
      nlinarith
    have h4 : (2 : ℝ) ^ 20 ≤ ((2 ^ b * 4 : ℕ) : ℝ) := by
      push_cast at hpowR ⊢
      nlinarith
    have hl := hlow _ h4
    have hu := hup _ h3
    have hlt : Chebyshev.theta ((2 ^ b * 3 : ℕ) : ℝ) < Chebyshev.theta ((2 ^ b * 4 : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) := by positivity
      push_cast at hl hu hpos ⊢
      nlinarith
    exact exists_prime_of_theta_lt _ _ hlt

end OMA.R_OeisA5258_conjecture_R3_H1_R1
