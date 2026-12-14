import OMAStatements.S_arxiv_2403_14378

/-!
# Reduce `σ`-homogeneity of analytic subsets of Polish spaces by proving the countable case unconditionally

Proves directly that the empty set and every singleton subspace are homogeneous, and deduces
unconditionally that every countable subset `A` of any topological space is `σ`-homogeneous (as a
countable union of singletons and empty sets). Reduces the conjecture strictly to uncountable
analytic subsets of Polish spaces, split into Borel (`@MeasurableSet X (borel X) A`, `H1`) and non-Borel
(`¬ @MeasurableSet X (borel X) A`, `H2`) analytic sets.
-/

namespace OMA.R_arxiv_2403_14378_R2

open OMA.S_arxiv_2403_14378

private theorem isHomogeneousSet_empty {X : Type*} [TopologicalSpace X] :
    IsHomogeneousSet (∅ : Set X) :=
  fun x _ => x.2.elim

private theorem isHomogeneousSet_singleton {X : Type*} [TopologicalSpace X] (a : X) :
    IsHomogeneousSet ({a} : Set X) := by
  intro x y
  refine ⟨Homeomorph.refl _, ?_⟩
  exact Subtype.ext (x.2.trans y.2.symm)

private theorem isSigmaHomogeneous_of_countable {X : Type*} [TopologicalSpace X]
    {A : Set X} (hA : A.Countable) : IsSigmaHomogeneous A := by
  by_cases hem : A = ∅
  · subst hem
    exact ⟨fun _ => ∅, by simp, fun _ => isHomogeneousSet_empty⟩
  · have hne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hem
    rcases hA.exists_eq_range hne with ⟨f, rfl⟩
    refine ⟨fun n => {f n}, ?_, fun n => isHomogeneousSet_singleton (f n)⟩
    ext x
    simp

/-- Every uncountable Borel (measurable) analytic subset of a Polish space is `σ`-homogeneous. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] (A : Set X),
    MeasureTheory.AnalyticSet A → ¬ A.Countable → @MeasurableSet X (borel X) A → IsSigmaHomogeneous A

/-- Every uncountable non-Borel analytic subset of a Polish space is `σ`-homogeneous. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] (A : Set X),
    MeasureTheory.AnalyticSet A → ¬ A.Countable → ¬ @MeasurableSet X (borel X) A → IsSigmaHomogeneous A

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2403_14378.main := by
  intro h1 h2 X _ _ A hA
  by_cases hcnt : A.Countable
  · exact isSigmaHomogeneous_of_countable hcnt
  · by_cases hmeas : @MeasurableSet X (borel X) A
    · exact h1 X A hA hcnt hmeas
    · exact h2 X A hA hcnt hmeas

end OMA.R_arxiv_2403_14378_R2
