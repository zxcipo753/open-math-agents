import OMAStatements.S_arxiv_2609_09972

namespace OMA.R_arxiv_2609_09972_R2

open OMA.S_arxiv_2609_09972
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

def H1 : Prop :=
  survivalThreshold 2 < percolationThreshold 2

def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → survivalThreshold d < percolationThreshold d

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_09972.main := by
  intro hd2 hd3 d hd
  by_cases h2 : d = 2
  · subst h2
    exact hd2
  · exact hd3 d (by omega)

end OMA.R_arxiv_2609_09972_R2
