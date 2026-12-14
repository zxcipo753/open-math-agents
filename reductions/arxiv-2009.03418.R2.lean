import OMAStatements.S_arxiv_2009_03418

namespace OMA.R_arxiv_2009_03418_R2

open OMA.S_arxiv_2009_03418

def H1 : Prop :=
  ∀ n : ℕ, n % 2 = 0 → ordinaryCrossingNumber (completeGraph n) = hill n

def H2 : Prop :=
  ∀ n : ℕ, n % 2 = 1 → ordinaryCrossingNumber (completeGraph n) = hill n

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2009_03418.main := by
  intro hev hodd n
  by_cases hp : n % 2 = 0
  · exact hev n hp
  · exact hodd n (by omega)

end OMA.R_arxiv_2009_03418_R2
