import OMAStatements.S_arxiv_2607_23004

namespace OMA.R_arxiv_2607_23004_R3

open OMA.S_arxiv_2607_23004

def H1 : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    ∃ A : Finset (Finset ℕ), IsArithInterFamily N A ∧
      A.card = N.choose 2 + 1 + (N - 1) / 4

def H2 : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    ∀ A : Finset (Finset ℕ), IsArithInterFamily N A →
      A.card ≤ N.choose 2 + 1 + (N - 1) / 4

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2607_23004.main := by
  intro hex hbd N hN
  exact ⟨hex N hN, hbd N hN⟩

end OMA.R_arxiv_2607_23004_R3
