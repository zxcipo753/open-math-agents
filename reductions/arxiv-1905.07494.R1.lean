import OMAStatements.S_arxiv_1905_07494

/-!
Reduction R1 for `arxiv-1905.07494`.

Splits profinite groups with procyclic Engel sinks by commutativity into:
* `H1`: abelian profinite groups;
* `H2`: non-abelian profinite groups.
-/

namespace OMA.R_arxiv_1905_07494_R1

open OMA.S_arxiv_1905_07494

/-- Procyclic-by-locally-nilpotent structure for abelian profinite groups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G], (∀ x y : G, x * y = y * x) →
    (∀ g : G, ∃ E : Set G, IsEngelSink g E ∧ IsProcyclic (Subgroup.closure E).topologicalClosure) →
    ∃ (K : Subgroup G) (_ : K.Normal), IsProcyclic K ∧ IsLocallyNilpotent (G ⧸ K)

/-- Procyclic-by-locally-nilpotent structure for non-abelian profinite groups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G], (∃ x y : G, x * y ≠ y * x) →
    (∀ g : G, ∃ E : Set G, IsEngelSink g E ∧ IsProcyclic (Subgroup.closure E).topologicalClosure) →
    ∃ (K : Subgroup G) (_ : K.Normal), IsProcyclic K ∧ IsLocallyNilpotent (G ⧸ K)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1905_07494.main := by
  intro h1 h2 G _ _ _ _ _ _ hsink
  by_cases hab : ∀ x y : G, x * y = y * x
  · exact h1 G hab hsink
  · push Not at hab
    exact h2 G hab hsink

end OMA.R_arxiv_1905_07494_R1
