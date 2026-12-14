import OMAStatements.S_arxiv_2502_10152

namespace OMA.R_arxiv_2502_10152_R2

open OMA.S_arxiv_2502_10152
open scoped BigOperators

def H1 : Prop :=
  Maximizes bipyramid

def H2 : Prop :=
  ∀ x : Configuration, Maximizes x →
    ∃ (σ : Equiv.Perm (Fin 7)) (T : Space ≃ₗᵢ[ℝ] Space),
      ∀ i : Fin 7, x i = T (bipyramid (σ i))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2502_10152.main := by
  intro hmax huniq
  exact ⟨hmax, huniq⟩

end OMA.R_arxiv_2502_10152_R2
