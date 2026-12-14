import OMAStatements.S_arxiv_2408_08178
import Mathlib

/-!
# Archimedean vs p-Adic Split of Matrix Coefficient Property (arxiv-2408.08178)

Separates the complex exponential matrix-coefficient property over `ℂ` from the `p`-adic
logarithm matrix-coefficient property over `ℂ_[p]` for all primes `p`.
-/

namespace OMA.R_arxiv_2408_08178_R2

open OMA.S_arxiv_2408_08178

/-- Complex exponential matrix-coefficient property over `ℂ`. -/
def H1 : Prop :=
  HasMatrixCoefficientProperty ℂ (fun z => IsAlgebraic ℚ (Complex.exp z))

/-- `p`-adic logarithm matrix-coefficient property over `ℂ_[p]` for all primes `p`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], HasMatrixCoefficientProperty ℂ_[p] (IsPadicLogValue p)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2408_08178.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2408_08178_R2
