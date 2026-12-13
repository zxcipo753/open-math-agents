import FormalConjectures.GreensOpenProblems.«87»

/-!
# Stepwise-Decrease Split (`k = 0` vs. `1 ≤ k`) for Green's Open Problem 87 (`decreasing`, `R2`)

Uses `strictAnti_nat_of_succ_lt` to reduce `StrictAnti p` for the limiting sequence of
`Green87.i n k` to:
- `H1`: the initial strict drop `p 1 < p 0`,
- `H2`: all subsequent strict drops `p (k + 1) < p k` for `1 ≤ k`.
-/

open Filter Topology Green87

namespace OMA.R_Green87_green_87_decreasing_R2

/-- Initial strict drop `p 1 < p 0`. -/
def H1 : Prop :=
  ∀ p : ℕ → ℝ, (∀ k, Tendsto (fun n ↦ i n k) atTop (𝓝 (p k))) → p 1 < p 0

/-- Subsequent strict drops `p (k + 1) < p k` for all `1 ≤ k`. -/
def H2 : Prop :=
  ∀ p : ℕ → ℝ, (∀ k, Tendsto (fun n ↦ i n k) atTop (𝓝 (p k))) →
    ∀ k : ℕ, 1 ≤ k → p (k + 1) < p k

theorem main : H1 → H2 → type_of% @Green87.green_87.decreasing := by
  intro h1 h2 p hp
  apply strictAnti_nat_of_succ_lt
  intro k
  by_cases hk0 : k = 0
  · subst hk0; exact h1 p hp
  · exact h2 p hp k (by omega)

end OMA.R_Green87_green_87_decreasing_R2
