import OMAStatements.S_arxiv_2010_14320

/-!
Reduction R1 for `arxiv-2010.14320`.

Splits the empirical root-measure convergence under repeated differentiation at `t = 0`:
* `H1`: initial time `t = 0`;
* `H2`: strictly positive differentiation fraction `0 < t < 1`.
-/

namespace OMA.R_arxiv_2010_14320_R2

open Filter MeasureTheory Polynomial OMA.S_arxiv_2010_14320
open scoped BigOperators Topology ENNReal BoundedContinuousFunction

/-- Root-statistic weak convergence at `t = 0`. -/
def H1 : Prop :=
  ∀ (μ₀ : Measure ℂ) [IsProbabilityMeasure μ₀],
    ∃ μt : Measure ℂ, μt Set.univ = ENNReal.ofReal (1 - 0) ∧
      ∀ (f : ℂ →ᵇ ℝ) (ε : ℝ), 0 < ε →
        Tendsto (fun n : ℕ =>
          (Measure.infinitePi (fun _ : ℕ => μ₀))
            {z | ε ≤ |rootStatistic n 0 z f - ∫ w, f w ∂μt|})
          atTop (𝓝 0)

/-- Root-statistic weak convergence for `0 < t < 1`. -/
def H2 : Prop :=
  ∀ (μ₀ : Measure ℂ) [IsProbabilityMeasure μ₀] (t : ℝ), 0 < t → t < 1 →
    ∃ μt : Measure ℂ, μt Set.univ = ENNReal.ofReal (1 - t) ∧
      ∀ (f : ℂ →ᵇ ℝ) (ε : ℝ), 0 < ε →
        Tendsto (fun n : ℕ =>
          (Measure.infinitePi (fun _ : ℕ => μ₀))
            {z | ε ≤ |rootStatistic n t z f - ∫ w, f w ∂μt|})
          atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2010_14320.main := by
  intro h1 h2 μ₀ _ t ht0 ht1
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · exact h1 μ₀
  · exact h2 μ₀ t htpos ht1

end OMA.R_arxiv_2010_14320_R2
