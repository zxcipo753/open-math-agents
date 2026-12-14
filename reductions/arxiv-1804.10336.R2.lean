import OMAStatements.S_arxiv_1804_10336

/-!
Reduction R2 for `arxiv-1804.10336`.

Decouples the minimum order `30` of a connected cubic graph requiring `12` slopes into:
* `H1`: existence of a 30-vertex connected cubic graph drawable with `12` but not `11` slopes;
* `H2`: no connected cubic graph of order `n < 30` has this property.
-/

namespace OMA.R_arxiv_1804_10336_R2

open OMA.S_arxiv_1804_10336
open scoped Classical

/-- Upper bound: there exists a 30-vertex connected cubic graph needing exactly 12 slopes. -/
def H1 : Prop :=
  ∃ G : SimpleGraph (Fin 30), G.Connected ∧ G.IsRegularOfDegree 3 ∧
    drawsWithAtMost G 12 ∧ ¬ drawsWithAtMost G 11

/-- Lower bound: no connected cubic graph on fewer than 30 vertices requires 12 slopes. -/
def H2 : Prop :=
  ∀ n : ℕ, n < 30 → ¬ ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.IsRegularOfDegree 3 ∧
    drawsWithAtMost G 12 ∧ ¬ drawsWithAtMost G 11

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1804_10336.main := by
  intro h1 h2
  refine ⟨h1, fun n hn => ?_⟩
  by_contra hlt
  exact h2 n (by omega) hn

end OMA.R_arxiv_1804_10336_R2
