import OMAStatements.S_arxiv_2403_14378

namespace OMA.R_arxiv_2403_14378_R3

open OMA.S_arxiv_2403_14378

/-- Every closed (hence Polish) subset of a Polish space is sigma-homogeneous. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] (A : Set X),
    MeasureTheory.AnalyticSet A → IsClosed A → IsSigmaHomogeneous A

/-- Every non-closed analytic subset of a Polish space is sigma-homogeneous. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] (A : Set X),
    MeasureTheory.AnalyticSet A → ¬ IsClosed A → IsSigmaHomogeneous A

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2403_14378.main := by
  intro h1 h2 X _ _ A hA
  by_cases hcl : IsClosed A
  · exact h1 X A hA hcl
  · exact h2 X A hA hcl

end OMA.R_arxiv_2403_14378_R3
