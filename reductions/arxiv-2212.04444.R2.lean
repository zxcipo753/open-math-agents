import OMAStatements.S_arxiv_2212_04444

/-!
# Reduction for arXiv:2212.04444

We decouple Conjecture 3.3 on planar frame transition exponents into:
* `H1`: monotonicity `MonotoneOn transition (Set.Ici 1)`,
* `H2`: asymptotic convergence `Tendsto transition atTop (nhds 2)`.
-/

namespace OMA.R_arxiv_2212_04444_R2

open Filter

def H1 : Prop :=
  MonotoneOn OMA.S_arxiv_2212_04444.transition (Set.Ici 1)

def H2 : Prop :=
  Tendsto OMA.S_arxiv_2212_04444.transition atTop (nhds 2)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2212_04444.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2212_04444_R2
