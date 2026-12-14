import OMAStatements.S_arxiv_1909_07141

/-!
# Reduction for arXiv:1909.07141

We split the `2n - 2`-cut fair cake-cutting conjecture cleanly at `n = 2`:
* `H1`: two-agent division with at most `2` cuts (`n = 2`),
* `H2`: multi-agent division (`3 ≤ n`).
-/

namespace OMA.R_arxiv_1909_07141_R2

open MeasureTheory

def H1 : Prop :=
  ∀ μ : Fin 2 → Measure ℝ, (∀ i, IsProbabilityMeasure (μ i)) → (∀ i, NullSingletonClass (μ i)) →
    (∀ i, μ i (Set.Icc 0 1) = 1) →
  ∀ α : Fin 2 → ℝ, (∀ i, 0 ≤ α i) → ∑ i, α i = 1 →
    OMA.S_arxiv_1909_07141.DivisionWithCuts μ α 2

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∀ μ : Fin n → Measure ℝ, (∀ i, IsProbabilityMeasure (μ i)) → (∀ i, NullSingletonClass (μ i)) →
      (∀ i, μ i (Set.Icc 0 1) = 1) →
    ∀ α : Fin n → ℝ, (∀ i, 0 ≤ α i) → ∑ i, α i = 1 →
      OMA.S_arxiv_1909_07141.DivisionWithCuts μ α (2 * n - 2)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1909_07141.main := by
  intro h1 h2 n hn μ hprob hna hunit α hnn hsum
  by_cases hn2 : n = 2
  · subst hn2
    exact h1 μ hprob hna hunit α hnn hsum
  · exact h2 n (by omega) μ hprob hna hunit α hnn hsum

end OMA.R_arxiv_1909_07141_R2
