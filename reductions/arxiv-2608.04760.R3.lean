import OMAStatements.S_arxiv_2608_04760

namespace OMA.R_arxiv_2608_04760_R3

open OMA.S_arxiv_2608_04760

def H1 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ),
    7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
    l ≤ 2 * A.card - 5 → l + A.card - 2 ≤ (restrictedSumset A).card

def H2 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ),
    7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
    2 * A.card - 5 < l → 3 * A.card - 7 ≤ (restrictedSumset A).card

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2608_04760.main := by
  intro hsmall hlarge A l hcard h0 hl hmax hgcd
  by_cases h : l ≤ 2 * A.card - 5
  · simpa [h] using hsmall A l hcard h0 hl hmax hgcd h
  · simpa [h] using hlarge A l hcard h0 hl hmax hgcd (by omega)

end OMA.R_arxiv_2608_04760_R3
