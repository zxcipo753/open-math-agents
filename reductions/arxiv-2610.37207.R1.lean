import OMAStatements.S_arxiv_2610_37207

namespace OMA.R_arxiv_2610_37207_R1

open OMA.S_arxiv_2610_37207
open scoped BigOperators

def H1 : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → ℕ) (d : Dimensions n), n % 2 = 0 →
    ∃ P : Polynomial ℚ, IsCountingPolynomial A d P ∧
      P.eval 0 = (rootDimension A d : ℚ)

def H2 : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → ℕ) (d : Dimensions n), n % 2 = 1 →
    ∃ P : Polynomial ℚ, IsCountingPolynomial A d P ∧
      P.eval 0 = (rootDimension A d : ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_37207.main := by
  intro hev hodd n A d
  by_cases hp : n % 2 = 0
  · exact hev n A d hp
  · exact hodd n A d (by omega)

end OMA.R_arxiv_2610_37207_R1
