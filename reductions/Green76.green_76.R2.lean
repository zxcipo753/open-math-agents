import FormalConjectures.GreensOpenProblems.«76»

/-!
# Cardinality-Threshold Split (`#A ≤ 1000` vs. `1000 < #A`) for Green's Open Problem 76 (`R2`)

Splits `Green76.green_76` into small point sets (`A.card ≤ 1000`, `H1`) and large point sets
(`1000 < A.card`, `H2`).
-/

open Green76

namespace OMA.R_Green76_green_76_R2

/-- Small-cardinality regime (`A.card ≤ 1000`) of Green's Open Problem 76. -/
def H1 : Prop :=
  ∀ A : Finset (ℝ × ℝ), A.card ≤ 1000 → ∃ A', A'.card ≤ A.card / 2 ∧ HitsRichRectangles 1000 A A'

/-- Large-cardinality regime (`1000 < A.card`) of Green's Open Problem 76. -/
def H2 : Prop :=
  ∀ A : Finset (ℝ × ℝ), 1000 < A.card → ∃ A', A'.card ≤ A.card / 2 ∧ HitsRichRectangles 1000 A A'

theorem main : H1 → H2 → type_of% @Green76.green_76 := by
  intro h1 h2 A
  by_cases hle : A.card ≤ 1000
  · exact h1 A hle
  · exact h2 A (by omega)

end OMA.R_Green76_green_76_R2
