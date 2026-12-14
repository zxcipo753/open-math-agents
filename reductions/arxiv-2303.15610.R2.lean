import OMAStatements.S_arxiv_2303_15610

/-!
# Reduction for arXiv:2303.15610

We decouple the crossing-free Hamiltonian substructure conjecture for simple drawings of `K_n` into:
* `H1`: existence of a crossing-free Hamiltonian cycle (`3 ≤ n`),
* `H2`: existence of a crossing-free Hamiltonian path between any prescribed endpoints `a ≠ b` (`2 ≤ n`).
-/

namespace OMA.R_arxiv_2303_15610_R2

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ D : OMA.S_arxiv_2303_15610.Drawing n,
    ∃ p : Equiv.Perm (Fin n), OMA.S_arxiv_2303_15610.CrossingFree D (OMA.S_arxiv_2303_15610.CycleEdges p)

def H2 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (D : OMA.S_arxiv_2303_15610.Drawing n) (a b : Fin n), a ≠ b →
    ∃ p : Equiv.Perm (Fin n), p ⟨0, by omega⟩ = a ∧ p ⟨n - 1, by omega⟩ = b ∧
      OMA.S_arxiv_2303_15610.CrossingFree D (OMA.S_arxiv_2303_15610.PathEdges p)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2303_15610.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2303_15610_R2
