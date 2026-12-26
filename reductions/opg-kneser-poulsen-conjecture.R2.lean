import OMAStatements.S_opg_kneser_poulsen_conjecture

/-!
# Low-Cardinality (`m ≤ n + 4`) vs. High-Cardinality (`n + 5 ≤ m`) Split for Kneser-Poulsen

Splits the Kneser-Poulsen conjecture for `m` unit balls in `ℝ^n` by cardinality relative to `n`:
1. `H1`: At most `n + 4` balls (`m ≤ n + 4`).
2. `H2`: At least `n + 5` balls (`n + 5 ≤ m`).
-/

namespace OMA.R_opg_kneser_poulsen_conjecture_R2

open MeasureTheory Metric OMA.S_opg_kneser_poulsen_conjecture

def H1 : Prop :=
  ∀ (n m : ℕ) (p q : Fin m → EuclideanSpace ℝ (Fin n)),
    m ≤ n + 4 →
    (∀ i j, dist (p i) (p j) ≤ dist (q i) (q j)) →
    volume (⋃ i, closedBall (p i) 1) ≤ volume (⋃ i, closedBall (q i) 1)

def H2 : Prop :=
  ∀ (n m : ℕ) (p q : Fin m → EuclideanSpace ℝ (Fin n)),
    n + 5 ≤ m →
    (∀ i j, dist (p i) (p j) ≤ dist (q i) (q j)) →
    volume (⋃ i, closedBall (p i) 1) ≤ volume (⋃ i, closedBall (q i) 1)

theorem main : H1 → H2 → type_of% @OMA.S_opg_kneser_poulsen_conjecture.main := by
  intro h1 h2 n m p q hdist
  by_cases hm : m ≤ n + 4
  · exact h1 n m p q hm hdist
  · exact h2 n m p q (by omega) hdist

end OMA.R_opg_kneser_poulsen_conjecture_R2
