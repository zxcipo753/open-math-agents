import OMAStatements.S_arxiv_1909_08373

/-!
Reduction R2 for `arxiv-1909.08373`.

Splits existence of optimal pairs `(F, 𝓑)` in connected loopless directed graphs by edge-set
finiteness:
* `H1`: finite edge sets (`Finite E`);
* `H2`: infinite edge sets (`Infinite E`).
-/

namespace OMA.R_arxiv_1909_08373_R2

open OMA.S_arxiv_1909_08373

/-- Existence of an optimal pair for connected loopless graphs with finitely many edges. -/
def H1 : Prop :=
  ∀ (V E : Type), Finite E → ∀ (tail head : E → V), (∀ e, tail e ≠ head e) →
    (underlying tail head).Connected →
      ∃ (F : Set E) (𝓑 : Set (Set E)), IsOptimalPair tail head F 𝓑

/-- Existence of an optimal pair for connected loopless graphs with infinitely many edges. -/
def H2 : Prop :=
  ∀ (V E : Type), Infinite E → ∀ (tail head : E → V), (∀ e, tail e ≠ head e) →
    (underlying tail head).Connected →
      ∃ (F : Set E) (𝓑 : Set (Set E)), IsOptimalPair tail head F 𝓑

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1909_08373.main := by
  intro h1 h2 V E tail head hloop hconn
  by_cases hfin : Finite E
  · exact h1 V E hfin tail head hloop hconn
  · exact h2 V E (not_finite_iff_infinite.mp hfin) tail head hloop hconn

end OMA.R_arxiv_1909_08373_R2
