import FormalConjectures.Wikipedia.Bloch

/-!
# Two-Sided Bound Split (Rademacher Upper Bound vs. Open Lower Bound) for Landau's Constant (`R3`)

Splits `Bloch.landauConstant_exact_value` via `le_antisymm` into:
- `H1`: Rademacher's upper bound `landauConstant ≤ Γ(1/3) Γ(5/6) / Γ(1/6)`.
- `H2`: Open matching lower bound `Γ(1/3) Γ(5/6) / Γ(1/6) ≤ landauConstant`.
-/

namespace OMA.R_Bloch_landauConstant_exact_value_R3

open Bloch

/-- Rademacher's upper bound on Landau's constant. -/
def H1 : Prop :=
  landauConstant ≤ Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6)

/-- Open matching lower bound on Landau's constant. -/
def H2 : Prop :=
  Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6) ≤ landauConstant

theorem main : H1 → H2 → type_of% @Bloch.landauConstant_exact_value := by
  intro h1 h2
  exact le_antisymm h1 h2

end OMA.R_Bloch_landauConstant_exact_value_R3
