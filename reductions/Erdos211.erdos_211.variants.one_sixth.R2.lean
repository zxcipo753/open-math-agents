import FormalConjectures.ErdosProblems.«211»

/-!
Unconditionally discharges `1 ≤ ε` (where `(1 - ε) / 6 * k * n ≤ 0 ≤ |(determinedLines s)|`),
and splits `0 < ε < 1` across `0 < ε ≤ 1 / 2` (`H1`) and `1 / 2 < ε < 1` (`H2`).
-/

namespace OMA.R_Erdos211_erdos_211_variants_one_sixth_R2

open EuclideanGeometry Erdos211
open scoped Classical

/-- Small positive tolerances `0 < ε ≤ 1 / 2`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ N : ℕ, ∀ (n k : ℕ), N ≤ n → 1 ≤ k → k < n →
    ∀ s : Finset ℝ², s.card = n →
      (∀ L : AffineSubspace ℝ ℝ², IsLine L → (s.filter fun p => p ∈ L).card ≤ n - k) →
      (1 - ε) / 6 * (k : ℝ) * (n : ℝ) ≤ ((determinedLines s).card : ℝ)

/-- Moderate positive tolerances `1 / 2 < ε < 1`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 1 / 2 < ε → ε < 1 → ∃ N : ℕ, ∀ (n k : ℕ), N ≤ n → 1 ≤ k → k < n →
    ∀ s : Finset ℝ², s.card = n →
      (∀ L : AffineSubspace ℝ ℝ², IsLine L → (s.filter fun p => p ∈ L).card ≤ n - k) →
      (1 - ε) / 6 * (k : ℝ) * (n : ℝ) ≤ ((determinedLines s).card : ℝ)

theorem main : H1 → H2 → type_of% @Erdos211.erdos_211.variants.one_sixth := by
  intro h1 h2 ε hε
  by_cases hh : ε ≤ 1 / 2
  · exact h1 ε hε hh
  · by_cases hlt1 : ε < 1
    · exact h2 ε (lt_of_not_ge hh) hlt1
    · refine ⟨0, fun n k _ _ _ s _ _ => ?_⟩
      have hle0 : (1 - ε) / 6 ≤ 0 := by linarith
      have hkn : (0 : ℝ) ≤ (k : ℝ) * (n : ℝ) := by positivity
      have hlhs : (1 - ε) / 6 * (k : ℝ) * (n : ℝ) ≤ 0 := by
        rw [mul_assoc]
        exact mul_nonpos_of_nonpos_of_nonneg hle0 hkn
      exact le_trans hlhs (Nat.cast_nonneg _)

end OMA.R_Erdos211_erdos_211_variants_one_sixth_R2
