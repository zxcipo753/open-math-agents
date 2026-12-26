import OMAStatements.S_wpc_kalai_3d_conjecture

/-!
# Low-Dimension (`d ≤ 5`) vs. Higher-Dimension (`6 ≤ d`) Split for Kalai's 3^d Conjecture

Splits Kalai's 3^d conjecture for centrally symmetric polytopes into:
1. `H1`: Dimensions `d ≤ 5`.
2. `H2`: Dimensions `6 ≤ d`.
-/

namespace OMA.R_wpc_kalai_3d_conjecture_R2

open OMA.S_wpc_kalai_3d_conjecture

def H1 : Prop :=
  ∀ (d : ℕ) (S : Finset (EuclideanSpace ℝ (Fin d))),
    d ≤ 5 →
    (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Nonempty →
    (∃ c : EuclideanSpace ℝ (Fin d), ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))),
      (2 : ℝ) • c - x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) →
    3 ^ d ≤ (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).ncard

def H2 : Prop :=
  ∀ (d : ℕ) (S : Finset (EuclideanSpace ℝ (Fin d))),
    6 ≤ d →
    (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Nonempty →
    (∃ c : EuclideanSpace ℝ (Fin d), ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))),
      (2 : ℝ) • c - x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) →
    3 ^ d ≤ (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).ncard

theorem main : H1 → H2 → type_of% @OMA.S_wpc_kalai_3d_conjecture.main := by
  intro h1 h2 d S hint hsym
  by_cases hd : d ≤ 5
  · exact h1 d S hd hint hsym
  · exact h2 d S (by omega) hint hsym

end OMA.R_wpc_kalai_3d_conjecture_R2
