import FormalConjectures.OEIS.«1157»
import Mathlib

/-!
# Symmetry Reduction and Exponent Split for Fractional Divisor Sums (OeisA1157.conjecture)

Uses symmetry of `≠` to reduce distinct positive pairs `(n₁, n₂)` to strictly ordered pairs
`0 < n₁ < n₂`, and separates the quadratic exponent `k = 2` (`H1`) from higher exponents
`3 ≤ k` (`H2`).
-/

namespace OMA.R_OeisA1157_conjecture_R4

open ArithmeticFunction OeisA1157

/-- Ordered-pair injectivity for `k = 2`. -/
def H1 : Prop :=
  ∀ n₁ n₂ : ℕ, 0 < n₁ → n₁ < n₂ →
    Int.fract (↑((sigma 2) n₁) / (↑n₁ ^ 2 : ℚ)) ≠
      Int.fract (↑((sigma 2) n₂) / (↑n₂ ^ 2 : ℚ))

/-- Ordered-pair injectivity for `3 ≤ k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ n₁ n₂ : ℕ, 0 < n₁ → n₁ < n₂ →
    Int.fract (↑((sigma k) n₁) / (↑n₁ ^ k : ℚ)) ≠
      Int.fract (↑((sigma k) n₂) / (↑n₂ ^ k : ℚ))

theorem main : H1 → H2 → type_of% @OeisA1157.conjecture := by
  intro h1 h2 k hk n₁ n₂ hn1 hn2 hne
  by_cases hk2 : k = 2
  · subst hk2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h1 n₁ n₂ hn1 hlt
    · exact (h1 n₂ n₁ hn2 hgt).symm
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2 k (by omega) n₁ n₂ hn1 hlt
    · exact (h2 k (by omega) n₂ n₁ hn2 hgt).symm

end OMA.R_OeisA1157_conjecture_R4
