import OMAStatements.S_arxiv_2105_04673

/-!
Reduction R1 for `arxiv-2105.04673`.

Splits 2-avoidability of nonempty doubled square-free patterns by pattern-length parity:
* `H1`: even-length patterns;
* `H2`: odd-length patterns.
-/

namespace OMA.R_arxiv_2105_04673_R2

open OMA.S_arxiv_2105_04673

/-- Binary avoidability for even-length nonempty doubled square-free patterns. -/
def H1 : Prop :=
  ∀ p : List ℕ, Even p.length → p ≠ [] → IsDoubled p → SquareFree p → ∃ w : ℕ → Fin 2, Avoids w p

/-- Binary avoidability for odd-length nonempty doubled square-free patterns. -/
def H2 : Prop :=
  ∀ p : List ℕ, Odd p.length → p ≠ [] → IsDoubled p → SquareFree p → ∃ w : ℕ → Fin 2, Avoids w p

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2105_04673.main := by
  intro h1 h2 p hne hdb hsf
  rcases Nat.even_or_odd p.length with hev | hodd
  · exact h1 p hev hne hdb hsf
  · exact h2 p hodd hne hdb hsf

end OMA.R_arxiv_2105_04673_R2
