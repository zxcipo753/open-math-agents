import OMAStatements.S_arxiv_2407_18800

namespace OMA.R_arxiv_2407_18800_R2

open OMA.S_arxiv_2407_18800

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Toroidal G → G.Colorable 4 →
    (ListColorable G 5 ↔ G.Colorable 5)

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Toroidal G → ¬ G.Colorable 4 →
    (ListColorable G 5 ↔ G.Colorable 5)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2407_18800.main := by
  intro hc4 hnc4 n G hT
  by_cases h : G.Colorable 4
  · exact hc4 n G hT h
  · exact hnc4 n G hT h

end OMA.R_arxiv_2407_18800_R2
