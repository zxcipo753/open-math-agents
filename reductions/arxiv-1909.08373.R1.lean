import OMAStatements.S_arxiv_1909_08373
import Mathlib

/-!
# Finite vs Infinite Edge-Set Split of arxiv-1909.08373

Splits existence of an optimal pair `(F, 𝓑)` on a connected loopless digraph into
digraphs with finite edge set (`Finite E`) and digraphs with infinite edge set (`Infinite E`).
-/

namespace OMA.R_arxiv_1909_08373_R1

open OMA.S_arxiv_1909_08373

/-- Optimal pair existence for connected loopless digraphs with finitely many edges. -/
def H1 : Prop :=
  ∀ (V E : Type) [Finite E] (tail head : E → V), (∀ e, tail e ≠ head e) →
    (underlying tail head).Connected →
      ∃ (F : Set E) (𝓑 : Set (Set E)), IsOptimalPair tail head F 𝓑

/-- Optimal pair existence for connected loopless digraphs with infinitely many edges. -/
def H2 : Prop :=
  ∀ (V E : Type) [Infinite E] (tail head : E → V), (∀ e, tail e ≠ head e) →
    (underlying tail head).Connected →
      ∃ (F : Set E) (𝓑 : Set (Set E)), IsOptimalPair tail head F 𝓑

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1909_08373.main := by
  intro h1 h2 V E tail head hloop hconn
  rcases finite_or_infinite E with _ | _
  · exact h1 V E tail head hloop hconn
  · exact h2 V E tail head hloop hconn

end OMA.R_arxiv_1909_08373_R1
