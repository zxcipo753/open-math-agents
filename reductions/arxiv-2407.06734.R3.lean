import OMAStatements.S_arxiv_2407_06734

namespace OMA.R_arxiv_2407_06734_R3

open MeasureTheory OMA.S_arxiv_2407_06734

/-- Total variation non-increase of the centered Hardy-Littlewood maximal function when |a| = |b|. -/
def H1 : Prop :=
  ∀ f : ℝ → ℝ, BoundedVariationOn f Set.univ → ∀ a b : ℝ,
    Filter.Tendsto f Filter.atTop (nhds a) → Filter.Tendsto f Filter.atBot (nhds b) →
    |a| = |b| →
    eVariationOn (cmax f) Set.univ ≤ eVariationOn f Set.univ

/-- Sharp variation bound with the asymptotic boundary term when |a| != |b|. -/
def H2 : Prop :=
  ∀ f : ℝ → ℝ, BoundedVariationOn f Set.univ → ∀ a b : ℝ,
    Filter.Tendsto f Filter.atTop (nhds a) → Filter.Tendsto f Filter.atBot (nhds b) →
    |a| ≠ |b| →
    eVariationOn (cmax f) Set.univ + ENNReal.ofReal (|(|a| - |b|)| / 2) ≤
      eVariationOn f Set.univ

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2407_06734.main := by
  intro h1 h2 f hbv a b ha hb
  by_cases hab : |a| = |b|
  · rw [hab, sub_self, abs_zero, zero_div, ENNReal.ofReal_zero, add_zero]
    exact h1 f hbv a b ha hb hab
  · exact h2 f hbv a b ha hb hab

end OMA.R_arxiv_2407_06734_R3
