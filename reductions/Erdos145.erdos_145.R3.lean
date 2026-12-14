import FormalConjectures.ErdosProblems.«145»

/-!
# Quadratic Moment Threshold Split of Erdos Problem 145

Splits the existence of limiting `α`-th moments of consecutive squarefree gaps at the
exact classical `α = 2` boundary (`0 ≤ α ≤ 2` vs `α > 2`).
-/

namespace OMA.R_Erdos145_erdos_145_R3

open Filter Erdos145
open scoped Topology

/-- Low moments `0 ≤ α ≤ 2`. -/
def H1 : Prop :=
  ∀ α : ℝ, 0 ≤ α → α ≤ 2 → ∃ β : ℝ,
    atTop.Tendsto (fun x : ℝ ↦ 1 / x * ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ α) (𝓝 β)

/-- Higher moments `2 < α`. -/
def H2 : Prop :=
  ∀ α : ℝ, 2 < α → ∃ β : ℝ,
    atTop.Tendsto (fun x : ℝ ↦ 1 / x * ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ α) (𝓝 β)

theorem main : H1 → H2 → type_of% @Erdos145.erdos_145 := by
  intro h1 h2 α hα
  rcases le_or_gt α 2 with hle | hgt
  · exact h1 α hα hle
  · exact h2 α hgt

end OMA.R_Erdos145_erdos_145_R3
