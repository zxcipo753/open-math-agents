import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_61

/-!
Splits Problem 10.61 across moderate Pisot bases `2 < α ≤ 3` (`H1`) and large Pisot bases
`3 < α` (`H2`).
-/

namespace OMA.R_Bugeaud61_problem_10_61_R2

open Bugeaud61

/-- Moderate Pisot bases `2 < α ≤ 3`. -/
def H1 : Prop :=
  ∀ (α : ℝ), IsPisot α → 2 < α → α ≤ 3 →
    ∀ ξ ∈ pisotCantorSet α, ¬ IsEquidistributedModuloOne fun n : ℕ => ξ * α ^ (n + 1)

/-- Large Pisot bases `3 < α`. -/
def H2 : Prop :=
  ∀ (α : ℝ), IsPisot α → 3 < α →
    ∀ ξ ∈ pisotCantorSet α, ¬ IsEquidistributedModuloOne fun n : ℕ => ξ * α ^ (n + 1)

theorem main : H1 → H2 → type_of% @Bugeaud61.problem_10_61 := by
  intro h1 h2 α hα hα2
  by_cases hle : α ≤ 3
  · exact h1 α hα hα2 hle
  · exact h2 α hα (lt_of_not_ge hle)

end OMA.R_Bugeaud61_problem_10_61_R2
