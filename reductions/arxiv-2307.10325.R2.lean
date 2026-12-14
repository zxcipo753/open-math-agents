import OMAStatements.S_arxiv_2307_10325

namespace OMA.R_arxiv_2307_10325_R2

open OMA.S_arxiv_2307_10325
open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

def H1 : Prop :=
  ∀ (p : ℝ), 0 < p → p < ((3 : ℝ) - 2) / 2 →
    ∃ c : ℝ, 0 < c ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W₁ W₂ : Motion 3 Ω) (Y₁ Y₂ : ℕ → Ω → Vec 3),
        BrownianSample P W₁ Y₁ (ballInitial 3) →
        BrownianSample P W₂ Y₂ (volume.restrict (fundamentalCube 3)) →
        Tendsto (fun n : ℕ =>
          (∫ ω, uniformCost p (fun x y => euclideanNorm (x - y)) (unitBall 3)
            (ballOccupation W₁ Y₁ n ω) ∂P) /
              (((n : ℝ) / ballCapacity 3) ^ exponent 3 p * (volume (unitBall 3)).toReal))
          atTop (𝓝 c) ∧
        Tendsto (fun T : ℝ =>
          (∫ ω, uniformCost p flatDistance (fundamentalCube 3)
            (torusOccupation W₂ Y₂ T ω) ∂P) / (T ^ exponent 3 p))
          atTop (𝓝 c)

def H2 : Prop :=
  ∀ (p : ℝ), 0 < p → p < ((4 : ℝ) - 2) / 2 →
    ∃ c : ℝ, 0 < c ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W₁ W₂ : Motion 4 Ω) (Y₁ Y₂ : ℕ → Ω → Vec 4),
        BrownianSample P W₁ Y₁ (ballInitial 4) →
        BrownianSample P W₂ Y₂ (volume.restrict (fundamentalCube 4)) →
        Tendsto (fun n : ℕ =>
          (∫ ω, uniformCost p (fun x y => euclideanNorm (x - y)) (unitBall 4)
            (ballOccupation W₁ Y₁ n ω) ∂P) /
              (((n : ℝ) / ballCapacity 4) ^ exponent 4 p * (volume (unitBall 4)).toReal))
          atTop (𝓝 c) ∧
        Tendsto (fun T : ℝ =>
          (∫ ω, uniformCost p flatDistance (fundamentalCube 4)
            (torusOccupation W₂ Y₂ T ω) ∂P) / (T ^ exponent 4 p))
          atTop (𝓝 c)

def H3 : Prop :=
  ∀ (d : ℕ) (p : ℝ), 5 ≤ d → 0 < p →
    ∃ c : ℝ, 0 < c ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W₁ W₂ : Motion d Ω) (Y₁ Y₂ : ℕ → Ω → Vec d),
        BrownianSample P W₁ Y₁ (ballInitial d) →
        BrownianSample P W₂ Y₂ (volume.restrict (fundamentalCube d)) →
        Tendsto (fun n : ℕ =>
          (∫ ω, uniformCost p (fun x y => euclideanNorm (x - y)) (unitBall d)
            (ballOccupation W₁ Y₁ n ω) ∂P) /
              (((n : ℝ) / ballCapacity d) ^ exponent d p * (volume (unitBall d)).toReal))
          atTop (𝓝 c) ∧
        Tendsto (fun T : ℝ =>
          (∫ ω, uniformCost p flatDistance (fundamentalCube d)
            (torusOccupation W₂ Y₂ T ω) ∂P) / (T ^ exponent d p))
          atTop (𝓝 c)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2307_10325.main := by
  intro hd3 hd4 hd5 d p hp hcond
  rcases hcond with ⟨rfl | rfl, hlt⟩ | h5
  · exact hd3 p hp (by simpa using hlt)
  · exact hd4 p hp (by simpa using hlt)
  · exact hd5 d p h5 hp

end OMA.R_arxiv_2307_10325_R2
