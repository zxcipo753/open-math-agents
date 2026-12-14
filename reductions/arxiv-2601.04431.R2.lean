import OMAStatements.S_arxiv_2601_04431

namespace OMA.R_arxiv_2601_04431_R2

open OMA.S_arxiv_2601_04431

/-- Forward direction: every MASA in a C*-algebra with predual admits a predual. -/
def H1 : Prop :=
  ∀ (A : Type) [CStarAlgebra A], HasPredual A →
    ∀ S : StarSubalgebra ℂ A, IsMASA S → HasPredual S

/-- Reverse direction: a C*-algebra whose every MASA has a predual admits a predual. -/
def H2 : Prop :=
  ∀ (A : Type) [CStarAlgebra A],
    (∀ S : StarSubalgebra ℂ A, IsMASA S → HasPredual S) → HasPredual A

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2601_04431.main := by
  intro h1 h2 A _
  exact ⟨h1 A, h2 A⟩

end OMA.R_arxiv_2601_04431_R2
