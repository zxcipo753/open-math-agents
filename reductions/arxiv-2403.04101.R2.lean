import OMAStatements.S_arxiv_2403_04101

namespace OMA.R_arxiv_2403_04101_R2

open OMA.S_arxiv_2403_04101

def H1 : Prop :=
  ∀ (n : ℕ) (shape : YoungDiagram),
    IsSchurPositive
      (derivedSchur n shape 1 ^ 2 - derivedSchur n shape 0 * derivedSchur n shape 2)

def H2 : Prop :=
  ∀ (n i : ℕ) (shape : YoungDiagram), 2 ≤ i →
    IsSchurPositive
      (derivedSchur n shape i ^ 2 - derivedSchur n shape (i - 1) * derivedSchur n shape (i + 1))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2403_04101.main := by
  intro hi1 hi2 n i shape hi
  by_cases h1 : i = 1
  · subst h1
    exact hi1 n shape
  · exact hi2 n i shape (by omega)

end OMA.R_arxiv_2403_04101_R2
