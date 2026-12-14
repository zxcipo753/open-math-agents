import OMAStatements.S_arxiv_2005_01272


/-!
Reduction R2 for `arxiv-2005.01272`.
-/

namespace OMA.R_arxiv_2005_01272_R2

open OMA.S_arxiv_2005_01272
open Classical

def H1 : Prop :=
  ∀ n : ℕ,
    (NT 1 11 (11 * n + 6) - NT 10 11 (11 * n + 6) + 3 * NT 2 11 (11 * n + 6) - 3 * NT 9 11 (11 * n + 6)
      - 4 * NT 3 11 (11 * n + 6) + 4 * NT 8 11 (11 * n + 6) + 3 * NT 4 11 (11 * n + 6)
      - 3 * NT 7 11 (11 * n + 6) + 3 * NT 5 11 (11 * n + 6) - 3 * NT 6 11 (11 * n + 6) ≡ 0 [ZMOD 11]) ∧
    (NT 1 11 (11 * n + 1) - NT 10 11 (11 * n + 1) - 3 * NT 2 11 (11 * n + 1) + 3 * NT 9 11 (11 * n + 1)
      + 5 * NT 3 11 (11 * n + 1) - 5 * NT 8 11 (11 * n + 1) - 2 * NT 4 11 (11 * n + 1)
      + 2 * NT 7 11 (11 * n + 1) + 4 * NT 5 11 (11 * n + 1) - 4 * NT 6 11 (11 * n + 1) ≡ 0 [ZMOD 11]) ∧
    (NT 1 13 (13 * n + 1) - NT 12 13 (13 * n + 1) + NT 2 13 (13 * n + 1) - NT 11 13 (13 * n + 1)
      + 6 * NT 3 13 (13 * n + 1) - 6 * NT 10 13 (13 * n + 1) + 3 * NT 6 13 (13 * n + 1)
      - 3 * NT 7 13 (13 * n + 1) ≡ 0 [ZMOD 13]) ∧
    (NT 1 13 (13 * n + 3) - NT 12 13 (13 * n + 3) + 3 * NT 3 13 (13 * n + 3) - 3 * NT 10 13 (13 * n + 3)
      - 4 * NT 4 13 (13 * n + 3) + 4 * NT 9 13 (13 * n + 3) + NT 5 13 (13 * n + 3)
      - NT 8 13 (13 * n + 3) - 2 * NT 6 13 (13 * n + 3) + 2 * NT 7 13 (13 * n + 3) ≡ 0 [ZMOD 13])

def H2 : Prop :=
  ∀ n : ℕ,
    (Mω 1 5 (5 * n + 4) - Mω 4 5 (5 * n + 4) = 2 * Mω 3 5 (5 * n + 4) - 2 * Mω 2 5 (5 * n + 4)) ∧
    (∀ i ∈ ({0, 4} : Finset ℕ),
      Mω 1 5 (5 * n + i) - Mω 4 5 (5 * n + i) + 2 * NT 2 5 (5 * n + i) - 2 * NT 3 5 (5 * n + i)
        ≡ 0 [ZMOD 5]) ∧
    (Mω 1 5 (5 * n + 2) - Mω 4 5 (5 * n + 2) = 2 * NT 3 5 (5 * n + 2) - 2 * NT 2 5 (5 * n + 2)) ∧
    (∀ i ∈ ({1, 2} : Finset ℕ),
      NT 1 5 (5 * n + i) - NT 4 5 (5 * n + i) + 2 * Mω 2 5 (5 * n + i) - 2 * Mω 3 5 (5 * n + i)
        ≡ 0 [ZMOD 5]) ∧
    (Mω 1 5 (5 * n + 4) - Mω 4 5 (5 * n + 4) = 4 * NT 4 5 (5 * n + 4) - 4 * NT 1 5 (5 * n + 4))

def H3 : Prop :=
  ∀ n : ℕ,
    (∀ i ∈ ({0, 2, 5, 6} : Finset ℕ),
      Mω 1 7 (7 * n + i) - Mω 6 7 (7 * n + i) + 2 * Mω 3 7 (7 * n + i) - 2 * Mω 4 7 (7 * n + i)
        ≡ 0 [ZMOD 7]) ∧
    (∀ i ∈ ({0, 1, 4, 5} : Finset ℕ),
      Mω 2 7 (7 * n + i) - Mω 5 7 (7 * n + i) - 3 * Mω 3 7 (7 * n + i) + 3 * Mω 4 7 (7 * n + i)
        ≡ 0 [ZMOD 7])

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2005_01272.main := by
  intro h1113 h5 h7 n
  rcases h1113 n with ⟨a1, a2, a3, a4⟩
  rcases h5 n with ⟨b1, b2, b3, b4, b5⟩
  rcases h7 n with ⟨c1, c2⟩
  exact ⟨a1, a2, a3, a4, b1, b2, b3, b4, b5, c1, c2⟩

end OMA.R_arxiv_2005_01272_R2
