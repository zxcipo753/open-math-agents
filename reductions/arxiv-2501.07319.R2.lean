import OMAStatements.S_arxiv_2501_07319

namespace OMA.R_arxiv_2501_07319_R2

open OMA.S_arxiv_2501_07319

def H1 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (G : SimpleGraph (Fin n)) (k : ℕ),
    1 ≤ k →
    associatedToQuotient (shiftIdeal ((edgeIdeal K G) ^ k) 0) ⊆
      associatedToQuotient (shiftIdeal ((edgeIdeal K G) ^ (k + 1)) 0)

def H2 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (G : SimpleGraph (Fin n)) (i k : ℕ),
    1 ≤ i → i ≤ k →
    associatedToQuotient (shiftIdeal ((edgeIdeal K G) ^ k) i) ⊆
      associatedToQuotient (shiftIdeal ((edgeIdeal K G) ^ (k + 1)) i)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2501_07319.main := by
  intro hi0 hi1 n K _ G i k hik
  by_cases h0 : i = 0
  · subst h0
    exact hi0 n K G k (by omega)
  · exact hi1 n K G i k (by omega) (by omega)

end OMA.R_arxiv_2501_07319_R2
