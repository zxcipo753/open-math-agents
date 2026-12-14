import OMAStatements.S_arxiv_2112_01385

namespace OMA.R_arxiv_2112_01385_R2

open OMA.S_arxiv_2112_01385

def H1 : Prop :=
  ∀ length : ℕ, 5 ≤ length → 3 ∣ length →
    IsLUB {p : ℝ | AttainableDensity length p} (0 : ℝ)

def H2 : Prop :=
  ∀ length : ℕ, 5 ≤ length → ¬ 3 ∣ length →
    IsLUB {p : ℝ | AttainableDensity length p} (4 / 27 : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2112_01385.main := by
  intro hdiv hndiv length hlen
  by_cases h3 : 3 ∣ length
  · simpa [h3] using hdiv length hlen h3
  · simpa [h3] using hndiv length hlen h3

end OMA.R_arxiv_2112_01385_R2
