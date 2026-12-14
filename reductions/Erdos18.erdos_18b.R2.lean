import FormalConjectures.ErdosProblems.«18»

/-!
# Unconditional `1 < ε` Monotonicity Discharge and Parity Split for Erdős 18b (`R2`)

Unconditionally proves that for every `1 < ε`, the eventual inequality
`(practicalH n.factorial : ℝ) < (n : ℝ) ^ ε` follows from the `ε = 1` case via
`(n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ ε` for `n ≥ 1`.

Splits the remaining `0 < ε ≤ 1` regime into even `n = 2 * k` (`H1`) and odd `n = 2 * k + 1` (`H2`).
-/

namespace OMA.R_Erdos18_erdos_18b_R2

open Filter Erdos18

/-- Even-index `n = 2 * k` bound for `0 < ε ≤ 1`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∀ᶠ k : ℕ in atTop, (practicalH (2 * k).factorial : ℝ) < ((2 * k : ℕ) : ℝ) ^ ε

/-- Odd-index `n = 2 * k + 1` bound for `0 < ε ≤ 1`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∀ᶠ k : ℕ in atTop, (practicalH (2 * k + 1).factorial : ℝ) < ((2 * k + 1 : ℕ) : ℝ) ^ ε

theorem main : H1 → H2 → type_of% @Erdos18.erdos_18b := by
  intro h1 h2
  have eventually_of_le_one : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ᶠ n : ℕ in atTop, (practicalH n.factorial : ℝ) < (n : ℝ) ^ ε := by
    intro ε hε0 hε1
    rcases Filter.eventually_atTop.mp (h1 ε hε0 hε1) with ⟨K₁, hK₁⟩
    rcases Filter.eventually_atTop.mp (h2 ε hε0 hε1) with ⟨K₂, hK₂⟩
    rw [Filter.eventually_atTop]
    refine ⟨2 * max K₁ K₂, fun n hn => ?_⟩
    by_cases hev : n % 2 = 0
    · have hnk : 2 * (n / 2) = n := by omega
      have hge : K₁ ≤ n / 2 := by omega
      simpa [hnk] using hK₁ (n / 2) hge
    · have hnk : 2 * (n / 2) + 1 = n := by omega
      have hge : K₂ ≤ n / 2 := by omega
      simpa [hnk] using hK₂ (n / 2) hge
  intro ε hε
  by_cases hle1 : ε ≤ 1
  · exact eventually_of_le_one hε hle1
  · have h1lt : (1 : ℝ) < ε := lt_of_not_ge hle1
    have hbase := eventually_of_le_one (by norm_num : (0 : ℝ) < 1) le_rfl
    filter_upwards [hbase, Filter.eventually_ge_atTop 1] with n hn hge1
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge1
    exact lt_of_lt_of_le hn (Real.rpow_le_rpow_of_exponent_le hn1 h1lt.le)

end OMA.R_Erdos18_erdos_18b_R2
