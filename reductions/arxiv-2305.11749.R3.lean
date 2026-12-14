import OMAStatements.S_arxiv_2305_11749

namespace OMA.R_arxiv_2305_11749_R3

open OMA.S_arxiv_2305_11749

/-- Lower bound: every 6-colorable triple system that is not 2-colorable has uniform Turan density at least 1/4. -/
def H1 : Prop :=
  ∀ (m : ℕ) (F : Edges m), IsTripleSystem F → ¬ FitsTwoColors F → FitsSixColors F →
    (1 : ℝ) / 4 ≤ UniformTuran F

/-- Upper bound: every 6-colorable triple system that is not 2-colorable has uniform Turan density at most 1/4. -/
def H2 : Prop :=
  ∀ (m : ℕ) (F : Edges m), IsTripleSystem F → ¬ FitsTwoColors F → FitsSixColors F →
    UniformTuran F ≤ (1 : ℝ) / 4

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2305_11749.main := by
  intro h1 h2 m F hT h2c h6c
  exact le_antisymm (h2 m F hT h2c h6c) (h1 m F hT h2c h6c)

end OMA.R_arxiv_2305_11749_R3
