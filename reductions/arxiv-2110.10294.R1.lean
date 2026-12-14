import OMAStatements.S_arxiv_2110_10294

/-!
Reduction R1 for `arxiv-2110.10294`.

Splits non-uniqueness of invariant measures on `Heights d` (`d ≥ 1`) into:
* `H1`: one-dimensional case (`d = 1`);
* `H2`: higher dimensions (`d ≥ 2`).
-/

namespace OMA.R_arxiv_2110_10294_R1

open Filter MeasureTheory OMA.S_arxiv_2110_10294
open scoped BigOperators Topology

/-- Existence of two distinct invariant measures on `Heights 1` (`d = 1`). -/
def H1 : Prop :=
  ∃ μ ν : Measure (Heights 1), IsInvariant μ ∧ IsInvariant ν ∧ μ ≠ ν

/-- Existence of two distinct invariant measures on `Heights d` (`d ≥ 2`). -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∃ μ ν : Measure (Heights d), IsInvariant μ ∧ IsInvariant ν ∧ μ ≠ ν

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2110_10294.main := by
  intro h1 h2 d hd
  by_cases hd1 : d = 1
  · subst hd1
    exact h1
  · exact h2 d (by omega)

end OMA.R_arxiv_2110_10294_R1
