import OMAStatements.S_mo_144081

/-!
# Reduce mo-144081 by separating small point sets (|P| ≤ 6) from large configurations (|P| ≥ 7)

Splits the Gilbert–Pollak Steiner ratio conjecture `√3/2 · mstLength P ≤ steinerLength P` into
small planar configurations `2 ≤ |P| ≤ 6` (`H1`) and larger configurations `7 ≤ |P|` (`H2`).
-/

namespace OMA.R_mo_144081_R3

open OMA.S_mo_144081

/-- Gilbert–Pollak Steiner ratio bound for planar sets with `2 ≤ |P| ≤ 6`. -/
def H1 : Prop :=
  ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card → P.card ≤ 6 →
    Real.sqrt 3 / 2 * mstLength P ≤ steinerLength P

/-- Gilbert–Pollak Steiner ratio bound for planar sets with `7 ≤ |P|`. -/
def H2 : Prop :=
  ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 7 ≤ P.card →
    Real.sqrt 3 / 2 * mstLength P ≤ steinerLength P

theorem main : H1 → H2 → type_of% @OMA.S_mo_144081.main := by
  intro h1 h2 P hP
  by_cases h6 : P.card ≤ 6
  · exact h1 P hP h6
  · exact h2 P (by omega)

end OMA.R_mo_144081_R3
