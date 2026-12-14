import OMAStatements.S_arxiv_2010_14320

/-!
# Reduction for arXiv:2010.14320

We split the fractional-derivative root-distribution limit for random polynomials cleanly at `t = 0`:
* `H1`: the `t = 0` empirical law of large numbers (no differentiation),
* `H2`: the nontrivial fractional-derivative regime `0 < t < 1`.
-/

namespace OMA.R_arxiv_2010_14320_R3

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

def H1 : Prop :=
  ∀ (μ₀ : Measure ℂ) [IsProbabilityMeasure μ₀],
    ∃ μt : Measure ℂ, μt Set.univ = ENNReal.ofReal (1 - 0) ∧
      ∀ (f : ℂ →ᵇ ℝ) (ε : ℝ), 0 < ε →
        Tendsto (fun n : ℕ =>
          (Measure.infinitePi (fun _ : ℕ => μ₀))
            {z | ε ≤ |OMA.S_arxiv_2010_14320.rootStatistic n 0 z f - ∫ w, f w ∂μt|})
          atTop (𝓝 0)

def H2 : Prop :=
  ∀ (μ₀ : Measure ℂ) [IsProbabilityMeasure μ₀] (t : ℝ), 0 < t → t < 1 →
    ∃ μt : Measure ℂ, μt Set.univ = ENNReal.ofReal (1 - t) ∧
      ∀ (f : ℂ →ᵇ ℝ) (ε : ℝ), 0 < ε →
        Tendsto (fun n : ℕ =>
          (Measure.infinitePi (fun _ : ℕ => μ₀))
            {z | ε ≤ |OMA.S_arxiv_2010_14320.rootStatistic n t z f - ∫ w, f w ∂μt|})
          atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2010_14320.main := by
  intro h1 h2 μ₀ _ t ht0 ht1
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · exact h1 μ₀
  · exact h2 μ₀ t hpos ht1

end OMA.R_arxiv_2010_14320_R3
