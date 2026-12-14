import OMAStatements.S_arxiv_2603_17434

namespace OMA.R_arxiv_2603_17434_R6

open OMA.S_arxiv_2603_17434

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 0 → (setA n).card ≤ 3

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 → (setA n).card ≤ 3

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2603_17434.main := by
  intro hev hodd n hn
  by_cases hp : n % 2 = 0
  · exact hev n hn hp
  · exact hodd n hn (by omega)

end OMA.R_arxiv_2603_17434_R6
