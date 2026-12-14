import OMAStatements.S_mo_11316

/-!
# Reduce mo-11316 by splitting the Hasse principle into connected and disconnected Z-schemes

Splits the smooth proper `ℤ`-scheme Hasse principle into connected schemes (`H1`) and
disconnected schemes (`H2`).
-/

namespace OMA.R_mo_11316_R2

open AlgebraicGeometry CategoryTheory

/-- Hasse principle for connected smooth proper `ℤ`-schemes. -/
def H1 : Prop :=
  ∀ (X : Scheme) (f : X ⟶ Spec (CommRingCat.of ℤ)), Smooth f → IsProper f →
    ConnectedSpace X →
    (∀ p : ℕ, ∀ _ : Fact p.Prime, Nonempty (Spec (CommRingCat.of ℚ_[p]) ⟶ X)) →
    Nonempty (Spec (CommRingCat.of ℝ) ⟶ X) →
    Nonempty (Spec (CommRingCat.of ℚ) ⟶ X)

/-- Hasse principle for disconnected smooth proper `ℤ`-schemes. -/
def H2 : Prop :=
  ∀ (X : Scheme) (f : X ⟶ Spec (CommRingCat.of ℤ)), Smooth f → IsProper f →
    ¬ ConnectedSpace X →
    (∀ p : ℕ, ∀ _ : Fact p.Prime, Nonempty (Spec (CommRingCat.of ℚ_[p]) ⟶ X)) →
    Nonempty (Spec (CommRingCat.of ℝ) ⟶ X) →
    Nonempty (Spec (CommRingCat.of ℚ) ⟶ X)

theorem main : H1 → H2 → type_of% @OMA.S_mo_11316.main := by
  intro h1 h2 X f hsm hpr hpadic hreal
  by_cases hconn : ConnectedSpace X
  · exact h1 X f hsm hpr hconn hpadic hreal
  · exact h2 X f hsm hpr hconn hpadic hreal

end OMA.R_mo_11316_R2
