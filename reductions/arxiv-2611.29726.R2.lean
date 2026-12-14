import OMAStatements.S_arxiv_2611_29726

namespace OMA.R_arxiv_2611_29726_R2

open OMA.S_arxiv_2611_29726
open scoped BigOperators

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n % 2 = 0 →
    (∀ v, Even (degree G v)) →
      (orientationCount G : ℝ) ≤
        ∏ v, (orientationCount (⊤ : SimpleGraph (Fin (degree G v + 1))) : ℝ) ^
          (1 / ((degree G v : ℝ) + 1))

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n % 2 = 1 →
    (∀ v, Even (degree G v)) →
      (orientationCount G : ℝ) ≤
        ∏ v, (orientationCount (⊤ : SimpleGraph (Fin (degree G v + 1))) : ℝ) ^
          (1 / ((degree G v : ℝ) + 1))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_29726.main := by
  intro hev hodd n G hdeg
  by_cases hp : n % 2 = 0
  · exact hev n G hp hdeg
  · exact hodd n G (by omega) hdeg

end OMA.R_arxiv_2611_29726_R2
