import OMAStatements.S_arxiv_2610_17884

namespace OMA.R_arxiv_2610_17884_R2

open OMA.S_arxiv_2610_17884

def H1 : Prop :=
  ∀ (k n : ℕ) (hk : 2 ≤ k), 2 * k + 1 ≤ n → ∀ G : SimpleGraph (Fin n),
    (stableKneser G k (by omega : 0 < k)).chromaticNumber =
      ((n - 2 * k + 2 : ℕ) : ℕ∞) →
    Nonempty (G ≃g SimpleGraph.cycleGraph n) ∨
      ∀ C : G.ConnectedComponent,
        (∃ m : ℕ, 0 < m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.pathGraph m)) ∨
        (∃ m : ℕ, 4 * k - 3 ≤ m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.cycleGraph m))

def H2 : Prop :=
  ∀ (k n : ℕ) (hk : 2 ≤ k), 2 * k + 1 ≤ n → ∀ G : SimpleGraph (Fin n),
    (Nonempty (G ≃g SimpleGraph.cycleGraph n) ∨
      ∀ C : G.ConnectedComponent,
        (∃ m : ℕ, 0 < m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.pathGraph m)) ∨
        (∃ m : ℕ, 4 * k - 3 ≤ m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.cycleGraph m))) →
    (stableKneser G k (by omega : 0 < k)).chromaticNumber =
      ((n - 2 * k + 2 : ℕ) : ℕ∞)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_17884.main := by
  intro hmp hmpr k n hk hn G
  exact ⟨hmp k n hk hn G, hmpr k n hk hn G⟩

end OMA.R_arxiv_2610_17884_R2
