import OMAStatements.S_arxiv_2504_12095

namespace OMA.R_arxiv_2504_12095_R2

open OMA.S_arxiv_2504_12095

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsBipartite → (∀ v, (G.neighborSet v).ncard = 2) →
    TwoFactorHamiltonian G → Nonempty (G ≃g SimpleGraph.cycleGraph n)

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsBipartite → (∀ v, (G.neighborSet v).ncard = 3) →
    TwoFactorHamiltonian G → Built G

def H3 : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)), k ≠ 2 → k ≠ 3 →
    G.IsBipartite → (∀ v, (G.neighborSet v).ncard = k) → ¬ TwoFactorHamiltonian G

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2504_12095.main := by
  intro hk2 hk3 hkother n k G hbip hdeg htfh
  by_cases h2 : k = 2
  · subst h2
    exact Or.inl ⟨rfl, hk2 n G hbip hdeg htfh⟩
  · by_cases h3 : k = 3
    · subst h3
      exact Or.inr ⟨rfl, hk3 n G hbip hdeg htfh⟩
    · exact False.elim (hkother n k G h2 h3 hbip hdeg htfh)

end OMA.R_arxiv_2504_12095_R2
