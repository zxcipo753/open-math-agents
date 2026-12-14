import OMAStatements.S_arxiv_2610_42125
import Mathlib

namespace OMA.R_arxiv_2610_42125_R1

open MeasureTheory Set Filter OMA.S_arxiv_2610_42125
open scoped ENNReal Topology ContDiff

/-- All-time (`t ≥ 0`) log-free `L^p` decay estimate for fractional Burgers rarefaction waves
in terms of both the `L^p` norm `P` and weak-Lorentz norm `W` of the initial perturbation. -/
def H1 : Prop :=
  ∀ (α uMinus uPlus : ℝ), α ∈ Ioo (1 : ℝ) 2 → uMinus < uPlus →
  ∀ p : ℝ≥0∞, ENNReal.ofReal (1 / (α - 1)) < p →
  ∃ C : ℝ, 0 < C ∧ ∀ (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
    MemLp u₀ ⊤ volume →
    let v₀ := fun x => u₀ x - rarefaction uMinus uPlus 0 x
    let W := weakLorentzNorm (1 / (α - 1)) v₀
    let P := eLpNorm v₀ p volume
    MemLp v₀ p volume → W < ⊤ → IsBurgersSolution α u₀ u →
    let δ := (α - 1 - (p⁻¹).toReal) / α
    let D := fun t => eLpNorm (fun x => u t x - rarefaction uMinus uPlus t x) p volume
    ∀ t ≥ 0, D t ≤ ENNReal.ofReal (C * (1 + t) ^ (-δ)) * (1 + P + W)

/-- Positive-time (`t ≥ 1`) smoothing log-free `L^p` decay estimate depending only on the
weak-Lorentz norm `W` of the initial perturbation. -/
def H2 : Prop :=
  ∀ (α uMinus uPlus : ℝ), α ∈ Ioo (1 : ℝ) 2 → uMinus < uPlus →
  ∀ p : ℝ≥0∞, ENNReal.ofReal (1 / (α - 1)) < p →
  ∃ C : ℝ, 0 < C ∧ ∀ (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
    MemLp u₀ ⊤ volume →
    let v₀ := fun x => u₀ x - rarefaction uMinus uPlus 0 x
    let W := weakLorentzNorm (1 / (α - 1)) v₀
    MemLp v₀ p volume → W < ⊤ → IsBurgersSolution α u₀ u →
    let δ := (α - 1 - (p⁻¹).toReal) / α
    let D := fun t => eLpNorm (fun x => u t x - rarefaction uMinus uPlus t x) p volume
    ∀ t ≥ 1, D t ≤ ENNReal.ofReal (C * (1 + t) ^ (-δ)) * (1 + W)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_42125.main := by
  intro h1 h2 α uMinus uPlus hα hu p hp
  rcases h1 α uMinus uPlus hα hu p hp with ⟨C₁, hC₁, hb₁⟩
  rcases h2 α uMinus uPlus hα hu p hp with ⟨C₂, hC₂, hb₂⟩
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left C₁ C₂), ?_⟩
  intro u₀ u hu₀ _ _ _ hv₀ hW hsol _ _
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have hstep := hb₁ u₀ u hu₀ hv₀ hW hsol t ht
    have hpow : 0 ≤ (1 + t) ^ (-((α - 1 - (p⁻¹).toReal) / α)) :=
      Real.rpow_nonneg (by linarith) _
    have hle : ENNReal.ofReal (C₁ * (1 + t) ^ (-((α - 1 - (p⁻¹).toReal) / α))) ≤
        ENNReal.ofReal (max C₁ C₂ * (1 + t) ^ (-((α - 1 - (p⁻¹).toReal) / α))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hpow)
    exact le_trans hstep (mul_le_mul_of_nonneg_right hle zero_le)
  · have hstep := hb₂ u₀ u hu₀ hv₀ hW hsol t ht
    have hpow : 0 ≤ (1 + t) ^ (-((α - 1 - (p⁻¹).toReal) / α)) :=
      Real.rpow_nonneg (by linarith) _
    have hle : ENNReal.ofReal (C₂ * (1 + t) ^ (-((α - 1 - (p⁻¹).toReal) / α))) ≤
        ENNReal.ofReal (max C₁ C₂ * (1 + t) ^ (-((α - 1 - (p⁻¹).toReal) / α))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hpow)
    exact le_trans hstep (mul_le_mul_of_nonneg_right hle zero_le)

end OMA.R_arxiv_2610_42125_R1
