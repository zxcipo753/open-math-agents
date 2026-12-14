import OMAStatements.S_arxiv_2409_11841

namespace OMA.R_arxiv_2409_11841_R2

open OMA.S_arxiv_2409_11841
open MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction

def H1 : Prop :=
  ∀ (rate : ℝ) (P : Measure (FiniteMeasure (Vec 3))) [IsProbabilityMeasure P],
    0 < rate → FixedTimeLaw rate P →
      ∀ᵐ m ∂P, IsTotallyDisconnected m.toMeasure.support

def H2 : Prop :=
  ∀ (rate : ℝ) (P : Measure (FiniteMeasure (Vec 2))) [IsProbabilityMeasure P],
    0 < rate → FixedTimeLaw rate P →
      ∀ᵐ m ∂P, m.toMeasure ≠ 0 → ¬ IsTotallyDisconnected m.toMeasure.support

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2409_11841.main := by
  intro h3 h2
  exact ⟨h3, h2⟩

end OMA.R_arxiv_2409_11841_R2
