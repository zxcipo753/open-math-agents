import OMAStatements.S_arxiv_2007_14716

/-!
Reduction R1 for `arxiv-2007.14716`.

Splits the sharp critical threshold scaling `critical n r = Θ(scale n r)` for `r ≥ 5` into:
* `H1`: base case `r = 5`;
* `H2`: higher parameters `r ≥ 6`.
-/

namespace OMA.R_arxiv_2007_14716_R1

open OMA.S_arxiv_2007_14716

/-- Two-sided critical threshold scaling for `r = 5`. -/
def H1 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
    c * scale n 5 ≤ critical n 5 ∧ critical n 5 ≤ C * scale n 5

/-- Two-sided critical threshold scaling for `r ≥ 6`. -/
def H2 : Prop :=
  ∀ r : ℕ, 6 ≤ r →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * scale n r ≤ critical n r ∧ critical n r ≤ C * scale n r

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2007_14716.main := by
  intro h1 h2 r hr
  by_cases hr5 : r = 5
  · subst hr5
    exact h1
  · exact h2 r (by omega)

end OMA.R_arxiv_2007_14716_R1
