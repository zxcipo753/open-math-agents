import OMAStatements.S_arxiv_1802_04227

/-!
Reduction R1 for `arxiv-1802.04227`.

Splits existence of large sparse Steiner `(n, q, r)`-systems (`2 ≤ r < q`) into:
* `H1`: graph / block designs (`r = 2`);
* `H2`: hypergraph Steiner systems (`3 ≤ r`).
-/

namespace OMA.R_arxiv_1802_04227_R1

open Finset OMA.S_arxiv_1802_04227

/-- Existence of large `k`-sparse Steiner `(n, q, 2)`-systems (`r = 2`). -/
def H1 : Prop :=
  ∀ (q : ℕ), 2 < q → ∀ k : ℕ,
    ∃ nk : ℕ, ∀ n : ℕ, nk < n → Admissible n q 2 →
      ∃ S : Finset (Finset (Fin n)), IsSteinerSystem n q 2 S ∧ IsSparse n q 2 k S

/-- Existence of large `k`-sparse Steiner `(n, q, r)`-systems (`3 ≤ r < q`). -/
def H2 : Prop :=
  ∀ (q r : ℕ), 3 ≤ r → r < q → ∀ k : ℕ,
    ∃ nk : ℕ, ∀ n : ℕ, nk < n → Admissible n q r →
      ∃ S : Finset (Finset (Fin n)), IsSteinerSystem n q r S ∧ IsSparse n q r k S

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1802_04227.main := by
  intro h1 h2 q r hr hrq k
  by_cases hr2 : r = 2
  · subst hr2
    exact h1 q hrq k
  · exact h2 q r (by omega) hrq k

end OMA.R_arxiv_1802_04227_R1
