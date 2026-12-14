import OMAStatements.S_arxiv_1902_03207

namespace OMA.R_arxiv_1902_03207_R2

open OMA.S_arxiv_1902_03207

def H1 : Prop :=
  theta 2 (critical 2) = 0

def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → theta d (critical d) = 0

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1902_03207.main := by
  intro hd2 hd3 d hd
  by_cases h2 : d = 2
  · subst h2
    exact hd2
  · exact hd3 d (by omega)

end OMA.R_arxiv_1902_03207_R2
