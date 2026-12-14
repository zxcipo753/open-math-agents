import OMAStatements.S_arxiv_2512_17451

namespace OMA.R_arxiv_2512_17451_R3

open OMA.S_arxiv_2512_17451

/-- Upper bound: one-sided critical threshold is at most the two-sided threshold. -/
def H1 : Prop := criticalBeta false ≤ criticalBeta true

/-- Lower bound: two-sided critical threshold is at most the one-sided threshold. -/
def H2 : Prop := criticalBeta true ≤ criticalBeta false

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2512_17451.main := fun h1 h2 =>
  le_antisymm h1 h2

end OMA.R_arxiv_2512_17451_R3
