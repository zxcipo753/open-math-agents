import OMAStatements.S_arxiv_2504_12095

namespace OMA.R_arxiv_2504_12095_R3

open OMA.S_arxiv_2504_12095

/-- Every 2-regular bipartite two-factor Hamiltonian graph is a cycle graph. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsBipartite → (∀ v, (G.neighborSet v).ncard = 2) →
    TwoFactorHamiltonian G → Nonempty (G ≃g SimpleGraph.cycleGraph n)

/-- Every 3-regular bipartite two-factor Hamiltonian graph is built via star products. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsBipartite → (∀ v, (G.neighborSet v).ncard = 3) →
    TwoFactorHamiltonian G → Built G

/-- No k-regular bipartite two-factor Hamiltonian graph exists for k not in {2, 3}. -/
def H3 : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)), k ≠ 2 → k ≠ 3 → G.IsBipartite →
    (∀ v, (G.neighborSet v).ncard = k) → TwoFactorHamiltonian G → False

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2504_12095.main := by
  intro h1 h2 h3 n k G hb hreg h2f
  by_cases hk2 : k = 2
  · subst hk2
    exact Or.inl ⟨rfl, h1 n G hb hreg h2f⟩
  · by_cases hk3 : k = 3
    · subst hk3
      exact Or.inr ⟨rfl, h2 n G hb hreg h2f⟩
    · exact False.elim (h3 n k G hk2 hk3 hb hreg h2f)

end OMA.R_arxiv_2504_12095_R3
