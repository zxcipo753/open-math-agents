import OMAStatements.S_arxiv_2512_22413

namespace OMA.R_arxiv_2512_22413_R2

open OMA.S_arxiv_2512_22413

/-- Prime-square row conjecture for even n >= 2 and upper rows 1 <= i < n. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n → ∀ i : ℕ, 1 ≤ i → i < n →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ (n * (n - i) + j).Prime

/-- Prime-square row conjecture for odd n >= 2 and upper rows 1 <= i < n. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → ∀ i : ℕ, 1 ≤ i → i < n →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ (n * (n - i) + j).Prime

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2512_22413.main := by
  intro h1 h2 n hn i hi1 hin
  rcases eq_or_lt_of_le hin with rfl | hlt
  · refine ⟨2, by omega, hn, ?_⟩
    simpa using Nat.prime_two
  · rcases Nat.even_or_odd n with he | ho
    · exact h1 n hn he i hi1 hlt
    · exact h2 n hn ho i hi1 hlt

end OMA.R_arxiv_2512_22413_R2
