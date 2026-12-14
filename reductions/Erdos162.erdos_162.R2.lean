import FormalConjectures.ErdosProblems.«162»

/-!
Separates the boundary case `α = 0` (`H1`, corresponding to monochromatic avoidance)
from strictly positive densities `0 < α < 1 / 2` (`H2`).
-/

namespace OMA.R_Erdos162_erdos_162_R2

open Filter Asymptotics Erdos162

/-- Boundary case `α = 0`. -/
def H1 : Prop :=
  ∃ c : ℝ, (fun n : ℕ ↦ (F n 0 : ℝ)) ~[atTop] (fun n : ℕ ↦ c * Real.log n)

/-- Strictly positive density regime `0 < α < 1 / 2`. -/
def H2 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 →
    ∃ c : ℝ, (fun n : ℕ ↦ (F n α : ℝ)) ~[atTop] (fun n : ℕ ↦ c * Real.log n)

theorem main : H1 → H2 → type_of% @Erdos162.erdos_162 := by
  intro h1 h2 α h0 hlt
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · exact h1
  · exact h2 α hpos hlt

end OMA.R_Erdos162_erdos_162_R2
