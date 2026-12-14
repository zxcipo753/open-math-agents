import OMAStatements.S_arxiv_2502_13411
import Mathlib

/-!
# Decoupling Grow-Up Existence from Origin Mass Concentration (arxiv-2502.13411)

Separates the existence of a classical radial grow-up solution on a disk `B_R` (`H1`)
from the weak-star concentration of mass strictly exceeding `8π` at the origin along an
unbounded sequence of times (`H2`).
-/

namespace OMA.R_arxiv_2502_13411_R2

open Filter MeasureTheory OMA.S_arxiv_2502_13411

/-- Existence of a classical radial grow-up solution on some disk `B_R` (`R > 0`). -/
def H1 : Prop :=
  ∃ (R : ℝ), 0 < R ∧
  ∃ (u₀ v₀ w₀ : R2 → ℝ) (u v w : R2 → ℝ → ℝ),
    IsValidRadialInitialData R u₀ v₀ w₀ ∧
    IsRadialClassicalSolution R u₀ v₀ w₀ u v w ∧
    IsGrowUp R u

/-- Weak-star concentration of mass `m > 8π` at the origin for a radial grow-up solution. -/
def H2 : Prop :=
  ∀ (R : ℝ) (u₀ v₀ w₀ : R2 → ℝ) (u v w : R2 → ℝ → ℝ),
    0 < R →
    IsValidRadialInitialData R u₀ v₀ w₀ →
    IsRadialClassicalSolution R u₀ v₀ w₀ u v w →
    IsGrowUp R u →
    ∃ (t : ℕ → ℝ) (m : ℝ) (f : R2 → ℝ),
      (∀ k, 0 < t k) ∧
      Tendsto t atTop atTop ∧
      8 * Real.pi < m ∧
      IntegrableOn f (disk R) volume ∧
      ContinuousOn f (closedDisk R \ {0}) ∧
      (∀ x ∈ disk R, 0 ≤ f x) ∧
      WeakStarConcentratesAtOrigin R u t m f

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2502_13411.main := by
  intro h1 h2
  rcases h1 with ⟨R, hR, u₀, v₀, w₀, u, v, w, hinit, hsol, hgrow⟩
  exact ⟨R, hR, u₀, v₀, w₀, u, v, w, hinit, hsol, hgrow, h2 R u₀ v₀ w₀ u v w hR hinit hsol hgrow⟩

end OMA.R_arxiv_2502_13411_R2
