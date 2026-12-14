import FormalConjectures.ErdosProblems.«233»

/-!
# Parity Split (`Even N` vs. `Odd N`) for Erdős Problem 233 (`R3`)

Splits `Erdos233.erdos_233` (`∑_{n < N} (primeGap n)^2 = O(N (log N)^2)`) into:
- `H1`: even upper bounds `N = 2 * k`,
- `H2`: odd upper bounds `N = 2 * k + 1`.

Recombines constants via `max C₁ C₂` in `Asymptotics.isBigO_iff`.
-/

namespace OMA.R_Erdos233_erdos_233_R3

open Filter Real Asymptotics

/-- Even-index regime of Erdős Problem 233. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
    ((∑ n ∈ Finset.range (2 * k), (primeGap n) ^ 2) : ℝ) ≤
      C * ((2 * k : ℕ) : ℝ) * (log ((2 * k : ℕ) : ℝ)) ^ 2

/-- Odd-index regime of Erdős Problem 233. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
    ((∑ n ∈ Finset.range (2 * k + 1), (primeGap n) ^ 2) : ℝ) ≤
      C * ((2 * k + 1 : ℕ) : ℝ) * (log ((2 * k + 1 : ℕ) : ℝ)) ^ 2

theorem main : H1 → H2 → type_of% @Erdos233.erdos_233 := by
  rintro ⟨C1, h1⟩ ⟨C2, h2⟩
  rw [Asymptotics.isBigO_iff]
  rcases Filter.eventually_atTop.mp h1 with ⟨K1, hK1⟩
  rcases Filter.eventually_atTop.mp h2 with ⟨K2, hK2⟩
  let C : ℝ := max (max C1 C2) 0
  refine ⟨C, Filter.eventually_atTop.mpr ⟨2 * max K1 K2 + 4, fun N hN => ?_⟩⟩
  have hnonneg : (0 : ℝ) ≤ (N : ℝ) * (log (N : ℝ)) ^ 2 := by positivity
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity), Real.norm_of_nonneg hnonneg]
  have hC1 : C1 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : C2 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  by_cases hev : N % 2 = 0
  · have hEq : 2 * (N / 2) = N := by omega
    have hb := hK1 (N / 2) (by omega)
    rw [hEq] at hb
    calc
      ((∑ n ∈ Finset.range N, (primeGap n) ^ 2) : ℝ)
          ≤ C1 * ((N : ℝ) * (log (N : ℝ)) ^ 2) := by linarith [hb]
      _ ≤ C * ((N : ℝ) * (log (N : ℝ)) ^ 2) := mul_le_mul_of_nonneg_right hC1 hnonneg
  · have hEq : 2 * (N / 2) + 1 = N := by omega
    have hb := hK2 (N / 2) (by omega)
    rw [hEq] at hb
    calc
      ((∑ n ∈ Finset.range N, (primeGap n) ^ 2) : ℝ)
          ≤ C2 * ((N : ℝ) * (log (N : ℝ)) ^ 2) := by linarith [hb]
      _ ≤ C * ((N : ℝ) * (log (N : ℝ)) ^ 2) := mul_le_mul_of_nonneg_right hC2 hnonneg

end OMA.R_Erdos233_erdos_233_R3
