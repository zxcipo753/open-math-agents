import FormalConjectures.GreensOpenProblems.«69»

/-!
# Collinearity-Cap Split (`k ≤ 2` vs. `3 ≤ k`) for Green's Open Problem 69 (`R6`)

Splits `Green69.green_69` into:
- `H1`: general-position point sets (`k ≤ 2`, at most two points on any line),
- `H2`: point sets allowing at least three collinear points (`3 ≤ k`).
-/

namespace OMA.R_Green69_green_69_R6

open Green69

/-- General-position regime (`k ≤ 2`) of Green's Open Problem 69. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 2 → ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset (ℝ × ℝ), AtMostOnLine k A →
    δ * (A.card : ℝ) ^ 2 ≤ numPairsWithThird A → ∃ S ⊆ A, c * (A.card : ℝ) ≤ (S.card : ℝ) ∧ OnCubic S

/-- Higher-collinearity regime (`3 ≤ k`) of Green's Open Problem 69. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset (ℝ × ℝ), AtMostOnLine k A →
    δ * (A.card : ℝ) ^ 2 ≤ numPairsWithThird A → ∃ S ⊆ A, c * (A.card : ℝ) ≤ (S.card : ℝ) ∧ OnCubic S

theorem main : H1 → H2 → type_of% @Green69.green_69 := by
  intro h1 h2 k δ hδ
  by_cases hk : k ≤ 2
  · exact h1 k hk δ hδ
  · exact h2 k (by omega) δ hδ

end OMA.R_Green69_green_69_R6
