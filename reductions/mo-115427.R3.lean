import OMAStatements.S_mo_115427

/-!
# Reduce mo-115427 by splitting dimension 1, dimension 2, and dimensions at least 3

Splits the prescribed Jacobian determinant equation for zero-integral compactly supported smooth
functions on open connected domains into the one-dimensional antiderivative case (`H1`), the
two-dimensional planar case (`H2`), and higher dimensions `n ≥ 3` (`H3`).
-/

namespace OMA.R_mo_115427_R3

open OMA.S_mo_115427 MeasureTheory
open scoped ContDiff

/-- One-dimensional case `n = 1` of the prescribed Jacobian determinant equation. -/
def H1 : Prop :=
  ∀ U : Set (Space 1), IsOpen U → IsConnected U →
    ∀ f : Space 1 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ U → (∫ x in U, f x) = 0 →
      ∃ u : Space 1 → Space 1, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
        tsupport u ⊆ U ∧
        ∀ x ∈ U, LinearMap.det (fderiv ℝ u x).toLinearMap = f x

/-- Two-dimensional planar case `n = 2` of the prescribed Jacobian determinant equation. -/
def H2 : Prop :=
  ∀ U : Set (Space 2), IsOpen U → IsConnected U →
    ∀ f : Space 2 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ U → (∫ x in U, f x) = 0 →
      ∃ u : Space 2 → Space 2, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
        tsupport u ⊆ U ∧
        ∀ x ∈ U, LinearMap.det (fderiv ℝ u x).toLinearMap = f x

/-- Higher-dimensional case `n ≥ 3` of the prescribed Jacobian determinant equation. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ U : Set (Space n), IsOpen U → IsConnected U →
    ∀ f : Space n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ U → (∫ x in U, f x) = 0 →
      ∃ u : Space n → Space n, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
        tsupport u ⊆ U ∧
        ∀ x ∈ U, LinearMap.det (fderiv ℝ u x).toLinearMap = f x

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_115427.main := by
  intro h1 h2 h3 n hn U hopen hconn f hcd hcs hsupp hint
  by_cases hn1 : n = 1
  · subst hn1
    exact h1 U hopen hconn f hcd hcs hsupp hint
  · by_cases hn2 : n = 2
    · subst hn2
      exact h2 U hopen hconn f hcd hcs hsupp hint
    · exact h3 n (by omega) U hopen hconn f hcd hcs hsupp hint

end OMA.R_mo_115427_R3
