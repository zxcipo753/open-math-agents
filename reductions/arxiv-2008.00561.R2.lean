import OMAStatements.S_arxiv_2008_00561

/-!
Reduction R2 for `arxiv-2008.00561`.

Splits bounded linear rank-width (`cutRank`) for `P_k`-pivot-minor-free graphs (`k ≥ 1`) into:
* `H1`: base case `k = 1`;
* `H2`: nontrivial excluded paths `k ≥ 2`.
-/

namespace OMA.R_arxiv_2008_00561_R2

open OMA.S_arxiv_2008_00561

/-- Bounded cut-rank for graphs excluding a 1-vertex path pivot-minor (`k = 1`). -/
def H1 : Prop :=
  ∃ bound : ℕ,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ HasPathPivotMinor G 1 →
      ∃ order : Equiv.Perm (Fin n), ∀ j ≤ n, cutRank G order j ≤ bound

/-- Bounded cut-rank for graphs excluding a `k`-vertex path pivot-minor (`k ≥ 2`). -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ bound : ℕ,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ HasPathPivotMinor G k →
      ∃ order : Equiv.Perm (Fin n), ∀ j ≤ n, cutRank G order j ≤ bound

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2008_00561.main := by
  intro h1 h2 k hk
  by_cases hk1 : k = 1
  · subst hk1
    exact h1
  · exact h2 k (by omega)

end OMA.R_arxiv_2008_00561_R2
