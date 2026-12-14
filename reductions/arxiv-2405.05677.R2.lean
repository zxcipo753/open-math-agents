import OMAStatements.S_arxiv_2405_05677

namespace OMA.R_arxiv_2405_05677_R2

open Filter Set MeasureTheory ProbabilityTheory OMA.S_arxiv_2405_05677
open scoped NNReal Topology

/-- Scaling limit and spherical topology for the p0 = 0 case. -/
def H1 : Prop :=
  ∀ (α : ℝ), 1 < α → α < 2 →
    ∀ (μ : ℕ → ℝ), IsOffspringLaw α μ →
      ∃ κ : ℝ, 0 < κ ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℝ≥0 → Ω → ℝ) (H Z : Ω → Profile), IsStableSnake P α X H Z →
          ∀ (limit : Ω → RootedSpace), (∀ᵐ ω ∂P, IsSphereQuotient κ (H ω) (Z ω) (limit ω)) →
            (∀ f : RootedSpace → ℝ, IsTest f → AEMeasurable (f ∘ limit) P) →
            (∀ᵐ ω ∂P,
              Nonempty ((limit ω).carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
            (∀ Q : (n : ℕ) → DiscreteCode n → RootedSpace,
              (∀ n ≥ 2, ∀ D : DiscreteCode n, 0 < sampleWeight μ 0 D →
                CVSRealization α D (Q n D)) →
              ∀ f : RootedSpace → ℝ, IsTest f →
                Tendsto (quadExpectation μ 0 Q f)
                  (atTop ⊓ 𝓟 {n | 2 ≤ n ∧ 0 < sampleMass μ 0 n})
                  (𝓝 (∫ ω, f (limit ω) ∂P)))

/-- Scaling limit and spherical topology for positive p0 in (0, 1). -/
def H2 : Prop :=
  ∀ (α : ℝ), 1 < α → α < 2 →
    ∀ (μ : ℕ → ℝ), IsOffspringLaw α μ →
    ∀ (p0 : ℝ), 0 < p0 → p0 < 1 →
      ∃ κ : ℝ, 0 < κ ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℝ≥0 → Ω → ℝ) (H Z : Ω → Profile), IsStableSnake P α X H Z →
          ∀ (limit : Ω → RootedSpace), (∀ᵐ ω ∂P, IsSphereQuotient κ (H ω) (Z ω) (limit ω)) →
            (∀ f : RootedSpace → ℝ, IsTest f → AEMeasurable (f ∘ limit) P) →
            (∀ᵐ ω ∂P,
              Nonempty ((limit ω).carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
            (∀ Q : (n : ℕ) → DiscreteCode n → RootedSpace,
              (∀ n ≥ 2, ∀ D : DiscreteCode n, 0 < sampleWeight μ p0 D →
                CVSRealization α D (Q n D)) →
              ∀ f : RootedSpace → ℝ, IsTest f →
                Tendsto (quadExpectation μ p0 Q f)
                  (atTop ⊓ 𝓟 {n | 2 ≤ n ∧ 0 < sampleMass μ p0 n})
                  (𝓝 (∫ ω, f (limit ω) ∂P)))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2405_05677.main := by
  intro h1 h2 α hα1 hα2 μ hμ p0 hp0 hp1
  rcases eq_or_lt_of_le hp0 with rfl | hp0pos
  · exact h1 α hα1 hα2 μ hμ
  · exact h2 α hα1 hα2 μ hμ p0 hp0pos hp1

end OMA.R_arxiv_2405_05677_R2
