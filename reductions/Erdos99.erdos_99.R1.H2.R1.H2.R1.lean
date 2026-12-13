import OMAReductions.R_Erdos99_erdos_99_R1_H2_R1

/-!
# Split of `Erdos99.erdos_99.R1.H2.R1.H2` by Parity of `n`

Splits the eventually-universal non-optimal triangle-free diameter-critical configuration step
into even cardinalities (`Even n`) and odd cardinalities (`Odd n`), recombining via
`Filter.Eventually.and`.
-/

open Filter Metric
open scoped InnerProductSpace

namespace OMA.R_Erdos99_erdos_99_R1_H2_R1_H2_R1

/-- `Erdos99.R1.H2.R1.H2` for sufficiently large even `n`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n → ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → (∃ p ∈ A, ∃ q ∈ A, dist p q = 1) →
    diam (A : Set (EuclideanSpace ℝ (Fin 2))) ≤ 2 * Real.sqrt n →
    (∀ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
      ∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
        0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
    (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    (∃ p ∈ A, ∃ q ∈ A, ∃ x ∈ A, ∃ y ∈ A,
      dist p q = diam (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
      dist x y = diam (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ ((x = p ∧ y = q) ∨ (x = q ∧ y = p))) →
    ∃ B : Finset (EuclideanSpace ℝ (Fin 2)), B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      diam (B : Set (EuclideanSpace ℝ (Fin 2))) <
        diam (A : Set (EuclideanSpace ℝ (Fin 2)))

/-- `Erdos99.R1.H2.R1.H2` for sufficiently large odd `n`. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, Odd n → ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → (∃ p ∈ A, ∃ q ∈ A, dist p q = 1) →
    diam (A : Set (EuclideanSpace ℝ (Fin 2))) ≤ 2 * Real.sqrt n →
    (∀ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
      ∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
        0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
    (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    (∃ p ∈ A, ∃ q ∈ A, ∃ x ∈ A, ∃ y ∈ A,
      dist p q = diam (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
      dist x y = diam (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ ((x = p ∧ y = q) ∨ (x = q ∧ y = p))) →
    ∃ B : Finset (EuclideanSpace ℝ (Fin 2)), B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      diam (B : Set (EuclideanSpace ℝ (Fin 2))) <
        diam (A : Set (EuclideanSpace ℝ (Fin 2)))

theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R1_H2_R1.H2 := by
  intro h1 h2
  filter_upwards [h1, h2] with n hn1 hn2
  rcases Nat.even_or_odd n with hev | hodd
  · exact hn1 hev
  · exact hn2 hodd

end OMA.R_Erdos99_erdos_99_R1_H2_R1_H2_R1
