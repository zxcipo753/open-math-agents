import OMAStatements.S_arxiv_1808_00455

/-!
Reduction R2 for `arxiv-1808.00455`.

Splits the edge upper bound for vertex-maximal `r`-uniform hypergraphs (`r ≥ 2`) into:
* `H1`: graphs (`r = 2`);
* `H2`: higher-uniformity hypergraphs (`3 ≤ r`).
-/

namespace OMA.R_arxiv_1808_00455_R2

open OMA.S_arxiv_1808_00455

/-- Edge upper bound for vertex-maximal `2`-uniform graphs (`r = 2`). -/
def H1 : Prop :=
  ∀ (k : ℕ), 2 ≤ k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ E : Finset (Finset (Fin n)),
      (∀ e ∈ E, e.card = 2) → VertexMaximal 2 k E →
      (E.card : ℝ) ≤ (n.choose 2 : ℝ) - ((n - k).choose 2 : ℝ)
        + ((n : ℝ) / (k : ℝ) - 2) * (k.choose 2 : ℝ)

/-- Edge upper bound for vertex-maximal `r`-uniform hypergraphs (`3 ≤ r`). -/
def H2 : Prop :=
  ∀ (k r : ℕ), 2 ≤ k → 3 ≤ r →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ E : Finset (Finset (Fin n)),
      (∀ e ∈ E, e.card = r) → VertexMaximal r k E →
      (E.card : ℝ) ≤ (n.choose r : ℝ) - ((n - k).choose r : ℝ)
        + ((n : ℝ) / (k : ℝ) - 2) * (k.choose r : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1808_00455.main := by
  intro h1 h2 k r hk hr
  by_cases hr2 : r = 2
  · subst hr2
    exact h1 k hk
  · exact h2 k r hk (by omega)

end OMA.R_arxiv_1808_00455_R2
