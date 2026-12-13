import FormalConjectures.Wikipedia.RationalDistanceProblem

/-!
# Diophantine Integer-Homogenization Reduction for the Rational Distance Problem (`R2`)

Reduces `RationalDistanceProblem.rational_distance_problem` to:
- `H1`: any positive integer solution `(a, b, c, d, e, f, g)` to the four-corner Pythagorean system
  `a^2 + b^2 = c^2`, `(g - a)^2 + b^2 = d^2`, `a^2 + (g - b)^2 = e^2`, `(g - a)^2 + (g - b)^2 = f^2`
  yields a planar point at rational distance from all four corners of the unit square,
- `H2`: existence of a positive integer solution `(a, b, c, d, e, f, g)` to that Diophantine system.
-/

open RationalDistanceProblem
open scoped EuclideanGeometry

namespace OMA.R_RationalDistanceProblem_rational_distance_problem_R2

/-- Homogenized integer 4-corner Pythagorean solution transfers to a rational-distance point. -/
def H1 : Prop :=
  ∀ a b c d e f g : ℤ, 0 < g →
    a ^ 2 + b ^ 2 = c ^ 2 →
    (g - a) ^ 2 + b ^ 2 = d ^ 2 →
    a ^ 2 + (g - b) ^ 2 = e ^ 2 →
    (g - a) ^ 2 + (g - b) ^ 2 = f ^ 2 →
    ∃ P : ℝ², ∀ i, ¬ Irrational (dist P (UnitSquareCorners i))

/-- Existence of an integer solution to the 4-corner Pythagorean system with `g > 0`. -/
def H2 : Prop :=
  ∃ a b c d e f g : ℤ, 0 < g ∧
    a ^ 2 + b ^ 2 = c ^ 2 ∧
    (g - a) ^ 2 + b ^ 2 = d ^ 2 ∧
    a ^ 2 + (g - b) ^ 2 = e ^ 2 ∧
    (g - a) ^ 2 + (g - b) ^ 2 = f ^ 2

theorem main : H1 → H2 → type_of% @RationalDistanceProblem.rational_distance_problem := by
  rintro h1 ⟨a, b, c, d, e, f, g, hg, h1e, h2e, h3e, h4e⟩
  exact h1 a b c d e f g hg h1e h2e h3e h4e

end OMA.R_RationalDistanceProblem_rational_distance_problem_R2
