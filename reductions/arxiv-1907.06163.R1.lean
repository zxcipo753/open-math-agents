import OMAStatements.S_arxiv_1907_06163

/-!
Reduction R1 for `arxiv-1907.06163`.

Splits partition regularity of `(a, b)` (`a ≠ 0, b ≠ 0`) by the sign of `a`:
* `H1`: positive `a > 0`;
* `H2`: negative `a < 0`.
-/

namespace OMA.R_arxiv_1907_06163_R1

open OMA.S_arxiv_1907_06163

/-- Partition regularity for `0 < a` and `b ≠ 0`. -/
def H1 : Prop :=
  ∀ a b : ℤ, 0 < a → b ≠ 0 → PartitionRegular a b

/-- Partition regularity for `a < 0` and `b ≠ 0`. -/
def H2 : Prop :=
  ∀ a b : ℤ, a < 0 → b ≠ 0 → PartitionRegular a b

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1907_06163.main := by
  intro h1 h2 a b ha hb
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · exact h2 a b hneg hb
  · exact h1 a b hpos hb

end OMA.R_arxiv_1907_06163_R1
