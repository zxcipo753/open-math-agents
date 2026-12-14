import OMAStatements.S_arxiv_2511_19744

namespace OMA.R_arxiv_2511_19744_R4

open OMA.S_arxiv_2511_19744

/-- Every positive even integer has at least two distinct Toda primes. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Even n → ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q

/-- Every positive odd integer has at least two distinct Toda primes. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2511_19744.main := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hn he
  · exact h2 n hn ho

end OMA.R_arxiv_2511_19744_R4
