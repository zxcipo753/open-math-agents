import OMAStatements.S_arxiv_2406_19715

namespace OMA.R_arxiv_2406_19715_R2

open OMA.S_arxiv_2406_19715
open scoped TensorProduct

def H1 : Prop :=
  ∀ n : ℕ, n % 2 = 0 →
    Module.finrank ℂ (SuperPolynomial n ⧸ invariantRelations n) =
      4 ^ n * n.factorial

def H2 : Prop :=
  ∀ n : ℕ, n % 2 = 1 →
    Module.finrank ℂ (SuperPolynomial n ⧸ invariantRelations n) =
      4 ^ n * n.factorial

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2406_19715.main := by
  intro hev hodd n
  by_cases hp : n % 2 = 0
  · exact hev n hp
  · exact hodd n (by omega)

end OMA.R_arxiv_2406_19715_R2
