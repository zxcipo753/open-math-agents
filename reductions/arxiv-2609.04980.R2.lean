import OMAStatements.S_arxiv_2609_04980
import Mathlib

/-!
# Equal-Divisor-Sum (k = 1) vs Strict-Multiple (k ≥ 2) Split of Shifted Sigma Equations (arxiv-2609.04980)

Splits infinitude of solutions to `σ(n + h) = k * σ(n)` (`h, k ≥ 1`) into the equal-value
case `k = 1` (`σ(n + h) = σ(n)`) and strict multiples `2 ≤ k`.
-/

namespace OMA.R_arxiv_2609_04980_R2

/-- Equal-value shifted solutions `σ(n + h) = σ(n)` (`k = 1`). -/
def H1 : Prop :=
  ∀ h : ℕ, 1 ≤ h →
    {n : ℕ | 1 ≤ n ∧ ArithmeticFunction.sigma 1 (n + h) = ArithmeticFunction.sigma 1 n}.Infinite

/-- Strict-multiple shifted solutions `σ(n + h) = k * σ(n)` (`2 ≤ k`). -/
def H2 : Prop :=
  ∀ h k : ℕ, 1 ≤ h → 2 ≤ k →
    {n : ℕ | 1 ≤ n ∧ ArithmeticFunction.sigma 1 (n + h) = k * ArithmeticFunction.sigma 1 n}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_04980.main := by
  intro h1 h2 h k hh hk
  by_cases hk1 : k = 1
  · subst hk1
    simpa only [one_mul] using h1 h hh
  · exact h2 h k hh (by omega)

end OMA.R_arxiv_2609_04980_R2
