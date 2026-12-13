import OMAReductions.R_Erdos604_erdos_604_variants_sqrt_log_R2

/-!
# Split of `Erdos604.erdos_604.variants.sqrt_log.R2.H2` by Parity of `n`

Separates integral planar point configurations avoiding dense polynomial-curve incidences into
even cardinalities (`Even n`) and odd cardinalities (`Odd n`), recombining constants via
`C = min C₁ C₂`.
-/

open Finset Polynomial Filter Erdos604
open scoped EuclideanGeometry Classical

namespace OMA.R_Erdos604_erdos_604_variants_sqrt_log_R2_H2_R2

/-- `Erdos604.sqrt_log.R2.H2` for sufficiently large even `n`. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n → ∀ B : Finset ℝ², B.card = n →
    (∀ b ∈ B, ∀ i : Fin 2, IsIntegral ℤ (b i)) →
    (∀ x ∈ B, ∀ (m : ℕ) (P Q : Fin m → ℝ[X]) (S : Finset ℝ²),
      (∀ i, 0 < (P i).degree ∨ 0 < (Q i).degree) → S ⊆ B.erase x →
      (∀ y ∈ S, ∃ (i : Fin m) (t : ℝ), y = (!₂[(P i).eval t, (Q i).eval t] : ℝ²)) →
      (S.card : ℝ) ≤ ((2 * ∑ i, max (P i).natDegree (Q i).natDegree : ℕ) : ℝ) *
        ((n : ℝ) / (n : ℝ).log.sqrt)) →
    C * ((n : ℝ) / (n : ℝ).log.sqrt) ≤ ((B.sup (distinctDistancesFrom B) : ℕ) : ℝ)

/-- `Erdos604.sqrt_log.R2.H2` for sufficiently large odd `n`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Odd n → ∀ B : Finset ℝ², B.card = n →
    (∀ b ∈ B, ∀ i : Fin 2, IsIntegral ℤ (b i)) →
    (∀ x ∈ B, ∀ (m : ℕ) (P Q : Fin m → ℝ[X]) (S : Finset ℝ²),
      (∀ i, 0 < (P i).degree ∨ 0 < (Q i).degree) → S ⊆ B.erase x →
      (∀ y ∈ S, ∃ (i : Fin m) (t : ℝ), y = (!₂[(P i).eval t, (Q i).eval t] : ℝ²)) →
      (S.card : ℝ) ≤ ((2 * ∑ i, max (P i).natDegree (Q i).natDegree : ℕ) : ℝ) *
        ((n : ℝ) / (n : ℝ).log.sqrt)) →
    C * ((n : ℝ) / (n : ℝ).log.sqrt) ≤ ((B.sup (distinctDistancesFrom B) : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos604_erdos_604_variants_sqrt_log_R2.H2 := by
  rintro ⟨C₁, hC₁, hev₁⟩ ⟨C₂, hC₂, hev₂⟩
  refine ⟨min C₁ C₂, lt_min hC₁ hC₂, ?_⟩
  filter_upwards [hev₁, hev₂] with n hn1 hn2 B hcard hint hpoly
  have hnonneg : 0 ≤ (n : ℝ) / (n : ℝ).log.sqrt :=
    div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  rcases Nat.even_or_odd n with hev | hodd
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hnonneg).trans (hn1 hev B hcard hint hpoly)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hnonneg).trans (hn2 hodd B hcard hint hpoly)

end OMA.R_Erdos604_erdos_604_variants_sqrt_log_R2_H2_R2
