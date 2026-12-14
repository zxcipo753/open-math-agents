import OMAStatements.S_arxiv_2412_06557

namespace OMA.R_arxiv_2412_06557_R2

open OMA.S_arxiv_2412_06557

/-- Cycle hitting set bound when every vertex is a terminal (S = univ). -/
def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    Nonempty V →
    ∃ (H : G.Subgraph) (X : Set V),
      (∀ v ∈ H.verts, (H.neighborSet v).ncard = 2) ∧
      X.ncard ≤ (Set.univ ∩ H.verts).ncard ∧
      ∀ (v : V) (p : G.Walk v v), p.IsCycle → (∃ s ∈ (Set.univ : Set V), s ∈ p.support) →
        ∃ x ∈ X, x ∈ p.support

/-- Cycle hitting set bound for proper nonempty terminal subsets S. -/
def H2 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V) (S : Set V),
    S.Nonempty → S ≠ Set.univ →
    ∃ (H : G.Subgraph) (X : Set V),
      (∀ v ∈ H.verts, (H.neighborSet v).ncard = 2) ∧
      X.ncard ≤ (S ∩ H.verts).ncard ∧
      ∀ (v : V) (p : G.Walk v v), p.IsCycle → (∃ s ∈ S, s ∈ p.support) →
        ∃ x ∈ X, x ∈ p.support

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2412_06557.main := by
  intro h1 h2 V _ G S
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine ⟨⊥, ∅, by simp, by simp, fun _ _ _ ⟨_, hs, _⟩ => hs.elim⟩
  · by_cases huniv : S = Set.univ
    · subst huniv
      exact h1 V G (let ⟨v, _⟩ := hne; ⟨v⟩)
    · exact h2 V G S hne huniv

end OMA.R_arxiv_2412_06557_R2
