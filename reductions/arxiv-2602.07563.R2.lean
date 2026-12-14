import OMAStatements.S_arxiv_2602_07563

/-!
Reduction R2 for `arxiv-2602.07563`.

Splits the zero-free disc conjecture for `momentGF k m n` by parameter `k ≥ 1`:
* `H1`: base rank `k = 1`;
* `H2`: higher ranks `2 ≤ k`.
-/

namespace OMA.R_arxiv_2602_07563_R2

open MeasureTheory OMA.S_arxiv_2602_07563

/-- Zero-free disc for `momentGF 1 m n` (`k = 1`). -/
def H1 : Prop :=
  ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
    ∀ z : ℂ, ‖z‖ < ((m : ℝ) * n) / (1 : ℕ) → momentGF 1 m n z ≠ 0

/-- Zero-free disc for `momentGF k m n` (`2 ≤ k`). -/
def H2 : Prop :=
  ∀ (k m n : ℕ), 2 ≤ k → k ≤ m → k ≤ n →
    ∀ z : ℂ, ‖z‖ < ((m : ℝ) * n) / k → momentGF k m n z ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2602_07563.main := by
  intro h1 h2 k m n hk hm hn z hz
  by_cases hk1 : k = 1
  · subst hk1
    exact h1 m n hm hn z hz
  · exact h2 k m n (by omega) hm hn z hz

end OMA.R_arxiv_2602_07563_R2
