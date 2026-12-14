import OMAStatements.S_arxiv_2611_16004

namespace OMA.R_arxiv_2611_16004_R1

open OMA.S_arxiv_2611_16004
open Filter MeasureTheory Set
open scoped ENNReal Topology

def H1 : Prop :=
  ∀ (p a : ℝ), 1 < p → p ≤ 2 → a < 0 →
    ∃ Tstar : ℝ, 0 < Tstar ∧ Tstar < 1 ∧
      ∀ T₀ : ℝ, 0 < T₀ → T₀ ≤ Tstar → ∀ N : ℝ, 0 ≤ N →
        ∃ K : ℝ, 0 ≤ K ∧ ∀ (D : CauchyData) (T : ℝ → ℝ)
            (u : Solution) (x₀ : ℝ),
          IsEnergyData D → IsBlowupSolution p a D T u →
          IsCharacteristic T x₀ → T x₀ = T₀ → dataNorm D x₀ T₀ = N →
          HasEnergyBounds p a D u x₀ T₀ K

def H2 : Prop :=
  ∀ (p a : ℝ), 2 < p → a < 0 →
    ∃ Tstar : ℝ, 0 < Tstar ∧ Tstar < 1 ∧
      ∀ T₀ : ℝ, 0 < T₀ → T₀ ≤ Tstar → ∀ N : ℝ, 0 ≤ N →
        ∃ K : ℝ, 0 ≤ K ∧ ∀ (D : CauchyData) (T : ℝ → ℝ)
            (u : Solution) (x₀ : ℝ),
          IsEnergyData D → IsBlowupSolution p a D T u →
          IsCharacteristic T x₀ → T x₀ = T₀ → dataNorm D x₀ T₀ = N →
          HasEnergyBounds p a D u x₀ T₀ K

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_16004.main := by
  intro hle hgt p a hp ha
  by_cases h : p ≤ 2
  · exact hle p a hp h ha
  · exact hgt p a (not_le.mp h) ha

end OMA.R_arxiv_2611_16004_R1
