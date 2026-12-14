import OMAStatements.S_arxiv_2606_30287

namespace OMA.R_arxiv_2606_30287_R4

open OMA.S_arxiv_2606_30287
open Classical

def H1 : Prop :=
  ∀ (p : ℝ), 0 ≤ p → p ≤ 1 / 6 →
    ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      p ≤ probAboveMean m w p

def H2 : Prop :=
  ∀ (p : ℝ), 1 / 6 < p → p ≤ 1 / 3 →
    ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      p ≤ probAboveMean m w p

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2606_30287.main := by
  intro hlo hhi p hp0 hp3 m w hm hw hsum
  by_cases h : p ≤ 1 / 6
  · exact hlo p hp0 h m w hm hw hsum
  · exact hhi p (not_le.mp h) hp3 m w hm hw hsum

end OMA.R_arxiv_2606_30287_R4
