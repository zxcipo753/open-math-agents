import FormalConjectures.ErdosProblems.«600»

/-!
Separates the base case `r = 2` (`H1`) from higher triangle-multiplicity thresholds `3 ≤ r` (`H2`).
-/

namespace OMA.R_Erdos600_erdos_600_parts_i_R3

open Filter Erdos600

/-- Base threshold `r = 2`. -/
def H1 : Prop :=
  Tendsto (fun (n : ℕ) ↦ (eFunction n 3 : ℝ) - (eFunction n 2 : ℝ)) atTop atTop

/-- Higher thresholds `3 ≤ r`. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r →
    Tendsto (fun (n : ℕ) ↦ (eFunction n (r + 1) : ℝ) - (eFunction n r : ℝ)) atTop atTop

theorem main : H1 → H2 → type_of% @Erdos600.erdos_600.parts.i := by
  intro h1 h2 r hr
  by_cases hr2 : r = 2
  · subst hr2
    exact h1
  · exact h2 r (by omega)

end OMA.R_Erdos600_erdos_600_parts_i_R3
