import OMAStatements.S_arxiv_2504_19201

namespace OMA.R_arxiv_2504_19201_R3

open OMA.S_arxiv_2504_19201

/-- Four-odd-factor cover bound for small bridgeless cubic graphs (n <= 20). -/
def H1 : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)), n ≤ 20 →
    (∀ (e : Fin m) (v : Fin n), ¬ G.IsLoopAt e v) →
    (∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3) →
    Bridgeless G →
    ∃ J : Fin 4 → Set (Fin m),
      (∀ i, J i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Odd (degreeIn G (J i) v)) ∧
      (∀ e ∈ G.edgeSet, (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2) ∧
      10 * {v : Fin n | ∃ i, degreeIn G (J i) v = 3}.ncard ≤ G.vertexSet.ncard

/-- Four-odd-factor cover bound for larger bridgeless cubic graphs (n > 20). -/
def H2 : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)), 20 < n →
    (∀ (e : Fin m) (v : Fin n), ¬ G.IsLoopAt e v) →
    (∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3) →
    Bridgeless G →
    ∃ J : Fin 4 → Set (Fin m),
      (∀ i, J i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Odd (degreeIn G (J i) v)) ∧
      (∀ e ∈ G.edgeSet, (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2) ∧
      10 * {v : Fin n | ∃ i, degreeIn G (J i) v = 3}.ncard ≤ G.vertexSet.ncard

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2504_19201.main := by
  intro h1 h2 n m G hloop hreg hbr
  by_cases hn : n ≤ 20
  · exact h1 n m G hn hloop hreg hbr
  · exact h2 n m G (by omega) hloop hreg hbr

end OMA.R_arxiv_2504_19201_R3
