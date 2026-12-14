import OMAStatements.S_arxiv_2611_23461
import Mathlib

namespace OMA.R_arxiv_2611_23461_R1

open MeasureTheory ProbabilityTheory Complex OMA.S_arxiv_2611_23461
open scoped NNReal ENNReal

/-- Preservation of finite conformal perimeter by the Gross embedding for symmetric
(`μ.map Neg.neg = μ`) centered compactly supported nondegenerate probability measures. -/
def H1 : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
    μ.map Neg.neg = μ →
    (∫ x, x ∂μ) = 0 →
    (∀ c : ℝ, μ ≠ Measure.dirac c) →
    (∃ R : ℝ, μ (Set.Icc (-R) R)ᶜ = 0) →
    minConformalPerimeter μ < ⊤ →
    hardyPerimeter (grossMap μ) < ⊤

/-- Preservation of finite conformal perimeter by the Gross embedding for non-symmetric
(`μ.map Neg.neg ≠ μ`) centered compactly supported nondegenerate probability measures. -/
def H2 : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
    μ.map Neg.neg ≠ μ →
    (∫ x, x ∂μ) = 0 →
    (∀ c : ℝ, μ ≠ Measure.dirac c) →
    (∃ R : ℝ, μ (Set.Icc (-R) R)ᶜ = 0) →
    minConformalPerimeter μ < ⊤ →
    hardyPerimeter (grossMap μ) < ⊤

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_23461.main := by
  intro h1 h2 μ _ hmean hnd hbdd hmin
  by_cases hsym : μ.map Neg.neg = μ
  · exact h1 μ hsym hmean hnd hbdd hmin
  · exact h2 μ hsym hmean hnd hbdd hmin

end OMA.R_arxiv_2611_23461_R1
