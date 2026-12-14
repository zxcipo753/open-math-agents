import OMAStatements.S_arxiv_2601_00291

/-!
Reduction R3 for `arxiv-2601.00291`.

Splits bond-percolation connection monotonicity along the axis at the critical threshold `p = 1/2`:
* `H1`: subcritical and critical bond probabilities `0 ≤ p ≤ 1/2`;
* `H2`: supercritical bond probabilities `1/2 < p ≤ 1`.
-/

namespace OMA.R_arxiv_2601_00291_R3

open MeasureTheory ProbabilityTheory OMA.S_arxiv_2601_00291

/-- Axis connection-probability monotonicity for `0 ≤ p ≤ 1/2`. -/
def H1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (C : (ℤ × ℤ) × Fin 2 → Ω → Bool),
    0 ≤ p → p ≤ 1 / 2 →
    (∀ i, Measurable (C i)) →
    iIndepFun C μ →
    (∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) →
    ∀ n : ℕ,
      μ {ω | Connected (fun i => C i ω) (0, (n : ℤ) + 1)} ≤
        μ {ω | Connected (fun i => C i ω) (0, (n : ℤ))}

/-- Axis connection-probability monotonicity for `1/2 < p ≤ 1`. -/
def H2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (C : (ℤ × ℤ) × Fin 2 → Ω → Bool),
    1 / 2 < p → p ≤ 1 →
    (∀ i, Measurable (C i)) →
    iIndepFun C μ →
    (∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) →
    ∀ n : ℕ,
      μ {ω | Connected (fun i => C i ω) (0, (n : ℤ) + 1)} ≤
        μ {ω | Connected (fun i => C i ω) (0, (n : ℤ))}

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2601_00291.main := by
  intro h1 h2 Ω _ μ _ p C hp0 hp1 hm hind hprob n
  rcases le_or_gt p (1 / 2) with hle | hgt
  · exact h1 Ω μ p C hp0 hle hm hind hprob n
  · exact h2 Ω μ p C hgt hp1 hm hind hprob n

end OMA.R_arxiv_2601_00291_R3
