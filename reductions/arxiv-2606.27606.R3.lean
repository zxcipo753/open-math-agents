import OMAStatements.S_arxiv_2606_27606

namespace OMA.R_arxiv_2606_27606_R3

open OMA.S_arxiv_2606_27606

def H1 : Prop :=
  ∀ (N : ℕ) (x : ℕ → ℝ), N % 2 = 0 → (∀ n, 0 ≤ x n) → (∀ n, N < n → x n = 0) →
    C N x ≤ 2 * A N x * E3 N x

def H2 : Prop :=
  ∀ (N : ℕ) (x : ℕ → ℝ), N % 2 = 1 → (∀ n, 0 ≤ x n) → (∀ n, N < n → x n = 0) →
    C N x ≤ 2 * A N x * E3 N x

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2606_27606.main := by
  intro hev hodd N x hnonneg hsupp
  by_cases hp : N % 2 = 0
  · exact hev N x hp hnonneg hsupp
  · exact hodd N x (by omega) hnonneg hsupp

end OMA.R_arxiv_2606_27606_R3
