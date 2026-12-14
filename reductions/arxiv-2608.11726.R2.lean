import OMAStatements.S_arxiv_2608_11726

/-!
Reduction R2 for `arxiv-2608.11726`.

Splits the arc-Kakeya lower Minkowski dimension bound on compact connected semisimple Lie groups
of rank `r ≥ 3` into:
* `H1`: base rank `r = 3`;
* `H2`: higher ranks `r ≥ 4`.
-/

namespace OMA.R_arxiv_2608_11726_R2

open OMA.S_arxiv_2608_11726
open scoped Matrix.Norms.Frobenius NNReal

/-- Arc-Kakeya lower Minkowski dimension bound for rank `r = 3`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (H : Subgroup (Matrix.unitaryGroup (Fin n) ℝ))
    (d : ℕ) (A : Set (Mat n)) (ρ : ℝ),
    let G := matrices H
    let L := lieAlgebra G
    IsCompact G → IsConnected G →
    (∀ X ∈ L, (∀ Y ∈ L, Commute X Y) → X = 0) →
    hasDimension L d → hasRank L 3 →
    A ⊆ G → 0 < ρ → isArcKakeya G A ρ →
    lowerMinkowskiAtLeast A (((d : ℝ) + (3 : ℕ)) / 2)

/-- Arc-Kakeya lower Minkowski dimension bound for rank `r ≥ 4`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (H : Subgroup (Matrix.unitaryGroup (Fin n) ℝ))
    (d r : ℕ) (A : Set (Mat n)) (ρ : ℝ),
    let G := matrices H
    let L := lieAlgebra G
    IsCompact G → IsConnected G →
    (∀ X ∈ L, (∀ Y ∈ L, Commute X Y) → X = 0) →
    hasDimension L d → hasRank L r → 4 ≤ r →
    A ⊆ G → 0 < ρ → isArcKakeya G A ρ →
    lowerMinkowskiAtLeast A (((d : ℝ) + r) / 2)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2608_11726.main := by
  intro h1 h2 n H d r A ρ
  dsimp only
  intro hcomp hconn hss hdim hrank hr3 hA hρ hkak
  by_cases hr : r = 3
  · subst hr
    exact h1 n H d A ρ hcomp hconn hss hdim hrank hA hρ hkak
  · exact h2 n H d r A ρ hcomp hconn hss hdim hrank (by omega) hA hρ hkak

end OMA.R_arxiv_2608_11726_R2
