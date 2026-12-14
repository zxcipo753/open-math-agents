import OMAStatements.S_arxiv_2303_02832

namespace OMA.R_arxiv_2303_02832_R3

open OMA.S_arxiv_2303_02832

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ ∃ z : ℤ, h 2 n = z

def H2 : Prop :=
  ∀ j : ℕ, 3 ≤ j → ∀ n : ℕ, 2 ≤ n → ¬ ∃ z : ℤ, h j n = z

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2303_02832.main := by
  intro hj2 hj3 j hj n hn
  by_cases h2 : j = 2
  · subst h2
    exact hj2 n hn
  · exact hj3 j (by omega) n hn

end OMA.R_arxiv_2303_02832_R3
