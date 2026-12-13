import FormalConjectures.GreensOpenProblems.«75»

/-!
# Cardinality-Threshold Split (`2 ≤ #X ≤ 102` vs. `103 ≤ #X`) for Green's Open Problem 75 (`R2`)

Splits `Green75.green_75` (Kupitz's imbalance conjecture) into small sets (`2 ≤ X.card ≤ 102`,
`H1`, where every pair has imbalance at most `100`) and larger sets (`103 ≤ X.card`, `H2`).
-/

open Green75

namespace OMA.R_Green75_green_75_R2

/-- Small-cardinality regime (`2 ≤ X.card ≤ 102`) of Green's Open Problem 75. -/
def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), 2 ≤ X.card → X.card ≤ 102 →
    ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ imbalance X p q ≤ 100

/-- Large-cardinality regime (`103 ≤ X.card`) of Green's Open Problem 75. -/
def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), 103 ≤ X.card →
    ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ imbalance X p q ≤ 100

theorem main : H1 → H2 → type_of% @Green75.green_75 := by
  intro h1 h2 X hX
  by_cases hle : X.card ≤ 102
  · exact h1 X hX hle
  · exact h2 X (by omega)

end OMA.R_Green75_green_75_R2
