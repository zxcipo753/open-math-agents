import OMAStatements.S_arxiv_2211_14909

namespace OMA.R_arxiv_2211_14909_R3

open OMA.S_arxiv_2211_14909

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n % 2 = 0 → P n ^ 2 ≤ P (n - 1) * P (n + 1)

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n % 2 = 1 → P n ^ 2 ≤ P (n - 1) * P (n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2211_14909.main := by
  intro hev hodd n hn
  by_cases hp : n % 2 = 0
  · exact hev n hn hp
  · exact hodd n hn (by omega)

end OMA.R_arxiv_2211_14909_R3
