import OMAStatements.S_arxiv_2506_22564

namespace OMA.R_arxiv_2506_22564_R2

open OMA.S_arxiv_2506_22564
open scoped BigOperators

def H1 : Prop :=
  ∀ n c : ℕ, 1 ≤ c → c ≤ n → momentCount n c ≤ rowCount n c →
    Efficient n (blockRank n c) false

def H2 : Prop :=
  ∀ n r : ℕ,
    (∃ c : ℕ, 1 ≤ c ∧ c ≤ n ∧ r ≤ blockRank n c ∧
      Efficient n (blockRank n c) false) →
    Efficient n r true

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2506_22564.main := by
  intro hfalse htrue
  exact ⟨hfalse, htrue⟩

end OMA.R_arxiv_2506_22564_R2
