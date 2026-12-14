import OMAStatements.S_arxiv_2406_19715

namespace OMA.R_arxiv_2406_19715_R2

open OMA.S_arxiv_2406_19715

/-- Dimension upper bound (spanning set) for the type B (1,2)-coinvariant ring. -/
def H1 : Prop :=
  ∀ n : ℕ, Module.finrank ℂ (SuperPolynomial n ⧸ invariantRelations n) ≤
    4 ^ n * n.factorial

/-- Dimension lower bound (linearly independent set) for the type B (1,2)-coinvariant ring. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ^ n * n.factorial ≤
    Module.finrank ℂ (SuperPolynomial n ⧸ invariantRelations n)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2406_19715.main := by
  intro h1 h2 n
  exact le_antisymm (h1 n) (h2 n)

end OMA.R_arxiv_2406_19715_R2
