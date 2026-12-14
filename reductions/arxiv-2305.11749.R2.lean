import OMAStatements.S_arxiv_2305_11749

namespace OMA.R_arxiv_2305_11749_R2

open OMA.S_arxiv_2305_11749

def H1 : Prop :=
  ∀ (m : ℕ) (F : Edges m), m % 2 = 0 → IsTripleSystem F → ¬ FitsTwoColors F → FitsSixColors F →
    UniformTuran F = (1 : ℝ) / 4

def H2 : Prop :=
  ∀ (m : ℕ) (F : Edges m), m % 2 = 1 → IsTripleSystem F → ¬ FitsTwoColors F → FitsSixColors F →
    UniformTuran F = (1 : ℝ) / 4

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2305_11749.main := by
  intro hev hodd m F htr h2 h6
  by_cases hp : m % 2 = 0
  · exact hev m F hp htr h2 h6
  · exact hodd m F (by omega) htr h2 h6

end OMA.R_arxiv_2305_11749_R2
