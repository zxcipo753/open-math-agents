import OMAStatements.S_arxiv_2410_17902

namespace OMA.R_arxiv_2410_17902_R1

open OMA.S_arxiv_2410_17902

/-- Upper bound on the number of exceptional groups of order p^6 for primes p >= 5. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    (exceptionalClasses (p ^ 6)).encard ≤ (((11 * p + 107) / 2 : ℕ) : ℕ∞)

/-- Lower bound on the number of exceptional groups of order p^6 for primes p >= 5. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    (((11 * p + 107) / 2 : ℕ) : ℕ∞) ≤ (exceptionalClasses (p ^ 6)).encard

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2410_17902.main := by
  intro h1 h2 p hp h5
  exact le_antisymm (h1 p hp h5) (h2 p hp h5)

end OMA.R_arxiv_2410_17902_R1
