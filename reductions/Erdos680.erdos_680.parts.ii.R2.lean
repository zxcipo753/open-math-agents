import FormalConjectures.ErdosProblems.«680»

/-!
Unconditionally discharges `1 < ε` from the `ε = 1` case by exponential monotonicity
`exp (2 * √k) ≤ exp ((1 + ε) * √k)`, and splits `0 < ε ≤ 1` at `ε = 1 / 2`.
-/

namespace OMA.R_Erdos680_erdos_680_parts_ii_R2

open Real Filter

/-- Small positive exponents `0 < ε ≤ 1 / 2`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ C > 0,
    ¬ ∀ᶠ (n : ℕ) in Filter.atTop, ∃ k ≠ 0,
      (Nat.minFac (n + k) : ℝ) > exp ((1 + ε) * √k) + C

/-- Moderate positive exponents `1 / 2 < ε ≤ 1`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 1 / 2 < ε → ε ≤ 1 → ∃ C > 0,
    ¬ ∀ᶠ (n : ℕ) in Filter.atTop, ∃ k ≠ 0,
      (Nat.minFac (n + k) : ℝ) > exp ((1 + ε) * √k) + C

theorem main : H1 → H2 → type_of% @Erdos680.erdos_680.parts.ii := by
  intro h1 h2 ε hε
  by_cases hhalf : ε ≤ 1 / 2
  · exact h1 ε hε hhalf
  · by_cases hle1 : ε ≤ 1
    · exact h2 ε (lt_of_not_ge hhalf) hle1
    · have hgt1 : 1 < ε := lt_of_not_ge hle1
      obtain ⟨C, hC, hneg⟩ := h2 1 (by norm_num) le_rfl
      refine ⟨C, hC, fun hall => hneg ?_⟩
      refine hall.mono fun n ⟨k, hk, hmin⟩ => ⟨k, hk, ?_⟩
      have hexp : exp ((1 + (1 : ℝ)) * √k) ≤ exp ((1 + ε) * √k) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
      linarith

end OMA.R_Erdos680_erdos_680_parts_ii_R2
