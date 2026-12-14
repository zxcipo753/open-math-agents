import OMAStatements.S_arxiv_2501_07319

namespace OMA.R_arxiv_2501_07319_R3

open OMA.S_arxiv_2501_07319

/-- Persistence of associated primes for the zeroth homological shift (i = 0, k >= 1). -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (G : SimpleGraph (Fin n)) (k : ℕ),
    1 ≤ k →
    associatedToQuotient (shiftIdeal ((edgeIdeal K G) ^ k) 0) ⊆
      associatedToQuotient (shiftIdeal ((edgeIdeal K G) ^ (k + 1)) 0)

/-- Persistence of associated primes for positive homological shifts (1 <= i <= k). -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (G : SimpleGraph (Fin n)) (i k : ℕ),
    1 ≤ i → i ≤ k →
    associatedToQuotient (shiftIdeal ((edgeIdeal K G) ^ k) i) ⊆
      associatedToQuotient (shiftIdeal ((edgeIdeal K G) ^ (k + 1)) i)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2501_07319.main := by
  intro h1 h2 n K _ G i k hik
  by_cases hi : i = 0
  · subst hi
    exact h1 n K G k (by omega)
  · exact h2 n K G i k (by omega) (by omega)

end OMA.R_arxiv_2501_07319_R3
