import OMAStatements.S_arxiv_2611_17855

namespace OMA.R_arxiv_2611_17855_R2

open OMA.S_arxiv_2611_17855
open scoped BigOperators

def H1 : Prop :=
  ∀ s : ℕ, 2 ≤ s → (HasAntipodalPlane s ↔ s = 2 ∨ s = 3)

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ A : Finset (Equiv.Perm (Fin n)),
    IsIndexOneArray A → 4 * A.card ≤ n ^ 2 + 8

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_17855.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2611_17855_R2
