import OMAStatements.S_arxiv_2606_06000

/-!
Reduction R2 for `arxiv-2606.06000`.

Splits Hausdorff topological groups by commutativity into:
* `H1`: abelian Hausdorff topological groups;
* `H2`: non-abelian Hausdorff topological groups.
-/

namespace OMA.R_arxiv_2606_06000_R2

open OMA.S_arxiv_2606_06000

/-- Every abelian Hausdorff topological group is totally bounded or ambitable. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
    (∀ x y : G, x * y = y * x) →
    @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) Set.univ ∨ Ambitable G

/-- Every non-abelian Hausdorff topological group is totally bounded or ambitable. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
    (∃ x y : G, x * y ≠ y * x) →
    @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) Set.univ ∨ Ambitable G

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2606_06000.main := by
  intro h1 h2 G _ _ _ _
  by_cases hab : ∀ x y : G, x * y = y * x
  · exact h1 G hab
  · push Not at hab
    exact h2 G hab

end OMA.R_arxiv_2606_06000_R2
