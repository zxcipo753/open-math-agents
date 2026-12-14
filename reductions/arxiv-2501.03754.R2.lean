import OMAStatements.S_arxiv_2501_03754

namespace OMA.R_arxiv_2501_03754_R2

open OMA.S_arxiv_2501_03754

def H1 : Prop :=
  ∀ d : ℕ,
    {n : ℕ | ∃ m : ℕ, |(Fintype.card (Nat.Partition n) : ℤ) - (m : ℤ) ^ 2| ≤ d}.Finite

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ d : ℕ,
    {n : ℕ | ∃ m : ℕ, |(Fintype.card (Nat.Partition n) : ℤ) - (m : ℤ) ^ k| ≤ d}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2501_03754.main := by
  intro hk2 hk3 k hk d
  by_cases h2 : k = 2
  · subst h2
    exact hk2 d
  · exact hk3 k (by omega) d

end OMA.R_arxiv_2501_03754_R2
