import OMAStatements.S_arxiv_2206_02940

/-!
Reduction R1 for `arxiv-2206.02940`.

Splits the quadratic runtime bound `runTime H ≤ C * n^2` for 3-uniform hypergraphs by vertex-count
parity:
* `H1`: even vertex counts `n`;
* `H2`: odd vertex counts `n`.
-/

namespace OMA.R_arxiv_2206_02940_R1

open Classical OMA.S_arxiv_2206_02940

/-- Quadratic runtime bound for 3-uniform hypergraphs of even order `n`. -/
def H1 : Prop :=
  ∃ C₁ : ℕ, ∀ (n : ℕ), Even n → ∀ (H : Finset (Finset (Fin n))),
    (∀ e ∈ H, e.card = 3) → runTime H ≤ C₁ * n ^ 2

/-- Quadratic runtime bound for 3-uniform hypergraphs of odd order `n`. -/
def H2 : Prop :=
  ∃ C₂ : ℕ, ∀ (n : ℕ), Odd n → ∀ (H : Finset (Finset (Fin n))),
    (∀ e ∈ H, e.card = 3) → runTime H ≤ C₂ * n ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2206_02940.main := by
  intro h1 h2
  rcases h1 with ⟨C₁, hC₁⟩
  rcases h2 with ⟨C₂, hC₂⟩
  refine ⟨max C₁ C₂, fun n H hH => ?_⟩
  rcases Nat.even_or_odd n with hev | hodd
  · exact (hC₁ n hev H hH).trans (Nat.mul_le_mul_right (n ^ 2) (le_max_left C₁ C₂))
  · exact (hC₂ n hodd H hH).trans (Nat.mul_le_mul_right (n ^ 2) (le_max_right C₁ C₂))

end OMA.R_arxiv_2206_02940_R1
