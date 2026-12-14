import OMAStatements.S_arxiv_2407_06734

namespace OMA.R_arxiv_2407_06734_R2

open OMA.S_arxiv_2407_06734
open MeasureTheory

def H1 : Prop :=
  ∀ f : ℝ → ℝ, BoundedVariationOn f Set.univ → ∀ a b : ℝ, |b| ≤ |a| →
    Filter.Tendsto f Filter.atTop (nhds a) → Filter.Tendsto f Filter.atBot (nhds b) →
    eVariationOn (cmax f) Set.univ + ENNReal.ofReal (|(|a| - |b|)| / 2) ≤ eVariationOn f Set.univ

def H2 : Prop :=
  ∀ f : ℝ → ℝ, BoundedVariationOn f Set.univ → ∀ a b : ℝ, |a| < |b| →
    Filter.Tendsto f Filter.atTop (nhds a) → Filter.Tendsto f Filter.atBot (nhds b) →
    eVariationOn (cmax f) Set.univ + ENNReal.ofReal (|(|a| - |b|)| / 2) ≤ eVariationOn f Set.univ

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2407_06734.main := by
  intro hle hlt f hf a b ha hb
  by_cases h : |b| ≤ |a|
  · exact hle f hf a b h ha hb
  · exact hlt f hf a b (not_le.mp h) ha hb

end OMA.R_arxiv_2407_06734_R2
