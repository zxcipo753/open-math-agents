import OMAStatements.S_arxiv_2608_27718

namespace OMA.R_arxiv_2608_27718_R2

open OMA.S_arxiv_2608_27718

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 0 < n → (zeroFreeCount n : ℝ) ≤ C * Real.rpow (n : ℝ) ε

def H2 : Prop :=
  ∀ ε : ℝ, 1 / 2 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 0 < n → (zeroFreeCount n : ℝ) ≤ C * Real.rpow (n : ℝ) ε

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2608_27718.main := by
  intro hlo hhi ε hε
  by_cases h : ε ≤ 1 / 2
  · exact hlo ε hε h
  · exact hhi ε (not_le.mp h)

end OMA.R_arxiv_2608_27718_R2
