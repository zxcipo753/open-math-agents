import OMAStatements.S_arxiv_2311_15334

namespace OMA.R_arxiv_2311_15334_R2

open OMA.S_arxiv_2311_15334

/-- Every sufficiently large even integer is the number of independent sets of some tree. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N < m → Even m →
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree ∧ indepCount T = m

/-- Every sufficiently large odd integer is the number of independent sets of some tree. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N < m → Odd m →
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree ∧ indepCount T = m

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2311_15334.main := by
  intro h1 h2
  rcases h1 with ⟨N1, hN1⟩
  rcases h2 with ⟨N2, hN2⟩
  refine ⟨max N1 N2, fun m hm => ?_⟩
  rcases Nat.even_or_odd m with he | ho
  · exact hN1 m (lt_of_le_of_lt (le_max_left N1 N2) hm) he
  · exact hN2 m (lt_of_le_of_lt (le_max_right N1 N2) hm) ho

end OMA.R_arxiv_2311_15334_R2
