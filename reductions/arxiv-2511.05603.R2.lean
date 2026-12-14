import OMAStatements.S_arxiv_2511_05603

namespace OMA.R_arxiv_2511_05603_R2

open OMA.S_arxiv_2511_05603

/-- At least two primes lie strictly between n^2 and (n+1)^2 for all even n >= 6. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Even n →
    2 ≤ ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).card

/-- At least two primes lie strictly between n^2 and (n+1)^2 for all odd n >= 6. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Odd n →
    2 ≤ ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).card

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2511_05603.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 5
  · interval_cases n <;> decide
  · rcases Nat.even_or_odd n with he | ho
    · exact h1 n (by omega) he
    · exact h2 n (by omega) ho

end OMA.R_arxiv_2511_05603_R2
