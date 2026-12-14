import OMAStatements.S_arxiv_2602_20390
import Mathlib

/-!
# Decoupling Algebraic Root Uniqueness from the 5x5 Growth Maximum (arxiv-2602.20390)

Separates the existence and uniqueness of the root `g ∈ [4, 5]` of `pivotPolynomial` (`H1`)
from the matrix-analytic extremal theorem showing that this root is the exact maximum growth
factor under 5x5 complete pivoting (`H2`).
-/

namespace OMA.R_arxiv_2602_20390_R2

open OMA.S_arxiv_2602_20390

/-- Existence and uniqueness of a root of `pivotPolynomial` in `[4, 5]`. -/
def H1 : Prop :=
  ∃ g : ℝ, g ∈ Set.Icc 4 5 ∧ pivotPolynomial g = 0 ∧
    ∀ h ∈ Set.Icc (4 : ℝ) 5, pivotPolynomial h = 0 → h = g

/-- Every root of `pivotPolynomial` in `[4, 5]` is the exact maximum complete-pivoting growth factor. -/
def H2 : Prop :=
  ∀ g : ℝ, g ∈ Set.Icc 4 5 → pivotPolynomial g = 0 →
    IsGreatest {a : ℝ | ∃ A : Fin 5 → Stage, CompletePivoting A ∧ a = growth A} g

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2602_20390.main := by
  intro h1 h2
  rcases h1 with ⟨g, hmem, hroot, huniq⟩
  exact ⟨g, hmem, hroot, huniq, h2 g hmem hroot⟩

end OMA.R_arxiv_2602_20390_R2
