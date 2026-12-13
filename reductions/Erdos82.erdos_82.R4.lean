import FormalConjectures.ErdosProblems.«82»

/-!
# Parity Split (`Even n` vs. `Odd n`) for Erdős Problem 82 (`R4`)

Splits `Erdos82.erdos_82` (`Tendsto (fun n => F n / Real.log n) atTop atTop`) into:
- `H1`: even integers (`n = 2 * k`),
- `H2`: odd integers (`n = 2 * k + 1`).

Recombines the two subsequences cleanly via `Filter.tendsto_atTop_atTop`.
-/

namespace OMA.R_Erdos82_erdos_82_R4

open Filter Erdos82

/-- Even-order divergence of `F(2k) / log(2k)`. -/
def H1 : Prop :=
  Tendsto (fun k : ℕ => (F (2 * k) : ℝ) / Real.log ((2 * k : ℕ) : ℝ)) atTop atTop

/-- Odd-order divergence of `F(2k + 1) / log(2k + 1)`. -/
def H2 : Prop :=
  Tendsto (fun k : ℕ => (F (2 * k + 1) : ℝ) / Real.log ((2 * k + 1 : ℕ) : ℝ)) atTop atTop

theorem main : H1 → H2 → type_of% @Erdos82.erdos_82 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rw [Filter.tendsto_atTop_atTop] at h1 h2 ⊢
  intro b
  obtain ⟨K1, hK1⟩ := h1 b
  obtain ⟨K2, hK2⟩ := h2 b
  refine ⟨2 * max K1 K2 + 2, fun n hn => ?_⟩
  by_cases hev : n % 2 = 0
  · have hEq : 2 * (n / 2) = n := by omega
    have hk : K1 ≤ n / 2 := by omega
    have hb := hK1 (n / 2) hk
    rwa [hEq] at hb
  · have hEq : 2 * (n / 2) + 1 = n := by omega
    have hk : K2 ≤ n / 2 := by omega
    have hb := hK2 (n / 2) hk
    rwa [hEq] at hb

end OMA.R_Erdos82_erdos_82_R4
