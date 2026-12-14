import OMAStatements.S_arxiv_1905_07494

/-!
# Reduction for arXiv:1905.07494

We split profinite groups whose elements admit procyclic-generating Engel sinks cleanly into:
* `H1`: finite groups (`Finite G`),
* `H2`: infinite profinite groups (`Infinite G`).
-/

namespace OMA.R_arxiv_1905_07494_R2

def H1 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G], Finite G →
    (∀ g : G, ∃ E : Set G, OMA.S_arxiv_1905_07494.IsEngelSink g E ∧
      OMA.S_arxiv_1905_07494.IsProcyclic (Subgroup.closure E).topologicalClosure) →
    ∃ (K : Subgroup G) (_ : K.Normal), OMA.S_arxiv_1905_07494.IsProcyclic K ∧
      OMA.S_arxiv_1905_07494.IsLocallyNilpotent (G ⧸ K)

def H2 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G], Infinite G →
    (∀ g : G, ∃ E : Set G, OMA.S_arxiv_1905_07494.IsEngelSink g E ∧
      OMA.S_arxiv_1905_07494.IsProcyclic (Subgroup.closure E).topologicalClosure) →
    ∃ (K : Subgroup G) (_ : K.Normal), OMA.S_arxiv_1905_07494.IsProcyclic K ∧
      OMA.S_arxiv_1905_07494.IsLocallyNilpotent (G ⧸ K)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1905_07494.main := by
  intro h1 h2 G _ _ _ _ _ _ hE
  rcases finite_or_infinite G with hfin | hinf
  · exact h1 G hfin hE
  · exact h2 G hinf hE

end OMA.R_arxiv_1905_07494_R2
