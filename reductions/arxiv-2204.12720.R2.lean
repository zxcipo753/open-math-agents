import OMAStatements.S_arxiv_2204_12720

/-!
Reduction R1 for `arxiv-2204.12720`.

Splits the Erdos similarity conjecture for infinite subsets `A ⊆ ℝ` by countability:
* `H1`: countable infinite subsets `A ⊆ ℝ`;
* `H2`: uncountable subsets `A ⊆ ℝ`.
-/

namespace OMA.R_arxiv_2204_12720_R2

open OMA.S_arxiv_2204_12720

/-- Erdos similarity conjecture for countable infinite subsets of `ℝ`. -/
def H1 : Prop :=
  ∀ A : Set ℝ, A.Infinite → A.Countable →
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < MeasureTheory.volume E ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ ((fun a : ℝ => x + t * a) '' A ⊆ E)

/-- Erdos similarity conjecture for uncountable subsets of `ℝ`. -/
def H2 : Prop :=
  ∀ A : Set ℝ, ¬ A.Countable →
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < MeasureTheory.volume E ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ ((fun a : ℝ => x + t * a) '' A ⊆ E)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2204_12720.main := by
  intro h1 h2 A hinf
  by_cases hcnt : A.Countable
  · exact h1 A hinf hcnt
  · exact h2 A hcnt

end OMA.R_arxiv_2204_12720_R2
