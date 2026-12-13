import FormalConjectures.ErdosProblems.«872»

/-!
# Parity Split (`Even n` vs. `Odd n`) with Constant Recombination for Erdős Problem 872(i) (`R3`)

Splits `Erdos872.erdos_872.parts.i` (`∃ ε > 0, ∀ᶠ n, (L n : ℝ) ≥ ε * n`) into:
- `H1`: even integers `n = 2 * k`,
- `H2`: odd integers `n = 2 * k + 1`.

Recombines the linear constants `ε₁, ε₂ > 0` via `ε = min ε₁ ε₂ > 0`.
-/

namespace OMA.R_Erdos872_erdos_872_parts_i_R3

open Filter Erdos872

/-- Even-order linear lower bound for Erdős Problem 872(i). -/
def H1 : Prop :=
  ∃ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, (L (2 * k) : ℝ) ≥ ε * ((2 * k : ℕ) : ℝ)

/-- Odd-order linear lower bound for Erdős Problem 872(i). -/
def H2 : Prop :=
  ∃ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, (L (2 * k + 1) : ℝ) ≥ ε * ((2 * k + 1 : ℕ) : ℝ)

theorem main : H1 → H2 → type_of% @Erdos872.erdos_872.parts.i := by
  rintro ⟨ε1, hε1, h1⟩ ⟨ε2, hε2, h2⟩
  rcases Filter.eventually_atTop.mp h1 with ⟨K1, hK1⟩
  rcases Filter.eventually_atTop.mp h2 with ⟨K2, hK2⟩
  refine ⟨min ε1 ε2, lt_min hε1 hε2,
    Filter.eventually_atTop.mpr ⟨2 * max K1 K2 + 2, fun n hn => ?_⟩⟩
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  by_cases hev : n % 2 = 0
  · have hEq : 2 * (n / 2) = n := by omega
    have hb := hK1 (n / 2) (by omega)
    rw [hEq] at hb
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left ε1 ε2) hn0) hb
  · have hEq : 2 * (n / 2) + 1 = n := by omega
    have hb := hK2 (n / 2) (by omega)
    rw [hEq] at hb
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right ε1 ε2) hn0) hb

end OMA.R_Erdos872_erdos_872_parts_i_R3
