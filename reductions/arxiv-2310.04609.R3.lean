import OMAStatements.S_arxiv_2310_04609

namespace OMA.R_arxiv_2310_04609_R3

open Filter OMA.S_arxiv_2310_04609
open scoped Topology

/-- Infinite-temperature (beta = 0) mixing of Kawasaki dynamics on random d-regular graphs. -/
def H1 : Prop :=
  ∀ (d : ℕ), 3 ≤ d → (0 : ℝ) < reconstructionThreshold d →
    ∃ (C : ℝ) (q : ℕ), 0 < C ∧
      Tendsto (fun n : ℕ => mixedFraction n d 0
        ⌈C * (n : ℝ) * Real.log (n : ℝ) ^ q⌉₊) atTop (𝓝 1)

/-- Positive-temperature (0 < beta < reconstructionThreshold d) mixing of Kawasaki dynamics. -/
def H2 : Prop :=
  ∀ (d : ℕ) (β : ℝ), 3 ≤ d → 0 < β → β < reconstructionThreshold d →
    ∃ (C : ℝ) (q : ℕ), 0 < C ∧
      Tendsto (fun n : ℕ => mixedFraction n d β
        ⌈C * (n : ℝ) * Real.log (n : ℝ) ^ q⌉₊) atTop (𝓝 1)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2310_04609.main := by
  intro h1 h2 d β hd hβ0 hβlt
  rcases eq_or_lt_of_le hβ0 with rfl | hβpos
  · exact h1 d hd hβlt
  · exact h2 d β hd hβpos hβlt

end OMA.R_arxiv_2310_04609_R3
