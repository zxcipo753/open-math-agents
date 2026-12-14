import OMAStatements.S_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum

/-!
# Spectral-to-Ergodic Reduction for Banach's Simple Lebesgue Spectrum Problem (`R2`)

Reduces `OMA.S_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum.main` to:
- `H1`: Spectral implication: any invertible measure-preserving transformation of a standard Borel
  probability space whose Koopman operator has simple Lebesgue spectrum on `L²₀(μ)` is ergodic.
- `H2`: Pure spectral existence: existence of a standard Borel probability system whose Koopman
  operator has a cyclic vector generating an orthonormal basis of `L²₀(μ)`.
-/

namespace OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R2

open MeasureTheory OMA.S_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum

/-- Simple Lebesgue spectrum on `L²₀(μ)` implies ergodicity of `T`. -/
def H1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ),
    (∃ f : Lp ℂ 2 μ, Orthonormal ℂ (orbit T hT f) ∧
      (Submodule.span ℂ (Set.range (orbit T hT f))).topologicalClosure = L2zero μ) →
    Ergodic T μ

/-- Existence of a standard Borel probability system with simple Lebesgue spectrum on `L²₀(μ)`. -/
def H2 : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (μ : Measure Ω)
    (_ : IsProbabilityMeasure μ) (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ) (f : Lp ℂ 2 μ),
    Orthonormal ℂ (orbit T hT f) ∧
    (Submodule.span ℂ (Set.range (orbit T hT f))).topologicalClosure = L2zero μ

theorem main :
    H1 → H2 →
      type_of% @OMA.S_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum.main := by
  intro h1 h2
  rcases h2 with ⟨Ω, mΩ, sbΩ, μ, hprob, T, hT, f, horth, hspan⟩
  exact ⟨Ω, mΩ, sbΩ, μ, hprob, T, hT,
    @h1 Ω mΩ sbΩ μ hprob T hT ⟨f, horth, hspan⟩, ⟨f, horth, hspan⟩⟩

end OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R2
