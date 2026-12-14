import OMAStatements.S_arxiv_2601_04431

/-!
Reduction R1 for `arxiv-2601.04431`.

Decouples the characterization of C*-algebras with a predual via MASAs into its two directions:
* `H1`: if `A` has a predual, every MASA `S ⊆ A` has a predual;
* `H2`: if every MASA `S ⊆ A` has a predual, then `A` has a predual.
-/

namespace OMA.R_arxiv_2601_04431_R1

open OMA.S_arxiv_2601_04431

/-- Forward direction: `HasPredual A` implies every MASA `S` has a predual. -/
def H1 : Prop :=
  ∀ (A : Type) [CStarAlgebra A], HasPredual A →
    ∀ S : StarSubalgebra ℂ A, IsMASA S → HasPredual S

/-- Reverse direction: every MASA having a predual implies `HasPredual A`. -/
def H2 : Prop :=
  ∀ (A : Type) [CStarAlgebra A],
    (∀ S : StarSubalgebra ℂ A, IsMASA S → HasPredual S) → HasPredual A

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2601_04431.main := by
  intro h1 h2 A _
  exact ⟨h1 A, h2 A⟩

end OMA.R_arxiv_2601_04431_R1
