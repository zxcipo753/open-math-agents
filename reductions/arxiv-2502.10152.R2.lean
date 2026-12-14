import OMAStatements.S_arxiv_2502_10152

namespace OMA.R_arxiv_2502_10152_R2

open OMA.S_arxiv_2502_10152

/-- Optimality: the pentagonal bipyramid maximizes the 7-point Fekete energy on S^2. -/
def H1 : Prop := Maximizes bipyramid

/-- Uniqueness: every 7-point Fekete maximizer on S^2 is isometric to the pentagonal bipyramid. -/
def H2 : Prop :=
  ∀ x : Configuration, Maximizes x →
    ∃ (σ : Equiv.Perm (Fin 7)) (T : Space ≃ₗᵢ[ℝ] Space),
      ∀ i : Fin 7, x i = T (bipyramid (σ i))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2502_10152.main := fun h1 h2 =>
  ⟨h1, h2⟩

end OMA.R_arxiv_2502_10152_R2
