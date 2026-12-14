import OMAStatements.S_arxiv_2506_17118

namespace OMA.R_arxiv_2506_17118_R2

open Filter OMA.S_arxiv_2506_17118
open scoped Topology

/-- Concentration of largest submatrix average for 0 < alpha <= 1/2. -/
def H1 : Prop :=
  ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ =>
        standardLaw n {A | ε ≤ |Real.sqrt (n : ℝ) *
          largestAverage ⌊α * (n : ℝ)⌋₊ A - c|})
        atTop (𝓝 0)

/-- Concentration of largest submatrix average for 1/2 < alpha < 1. -/
def H2 : Prop :=
  ∀ α : ℝ, 1 / 2 < α → α < 1 →
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ =>
        standardLaw n {A | ε ≤ |Real.sqrt (n : ℝ) *
          largestAverage ⌊α * (n : ℝ)⌋₊ A - c|})
        atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2506_17118.main := by
  intro h1 h2 α h0 h1'
  rcases le_or_gt α (1 / 2) with hle | hgt
  · exact h1 α h0 hle
  · exact h2 α hgt h1'

end OMA.R_arxiv_2506_17118_R2
