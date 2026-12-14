import OMAReductions.R_Erdos693_erdos_693_R1

/-!
# Vacuous Discharge of `k = 2`, Exponent Monotonicity, and Cubic vs. Higher Cutoff Split for `Erdos693.erdos_693.R1.H2`

Unconditionally proves that for `k = 2`, `3 ≤ B` and `n ^ 2 - 1 ≤ m` force `n ^ 2 + 2 ≤ m + B`,
contradicting `m + B ≤ n ^ 2`, so `k = 2` holds vacuously for all `n ≥ 2` with `B = 3` once
`3 ≤ Real.log n`. Combines exponents via `max (max C₁ C₂) 1` (since `1 ≤ Real.log n` for `n ≥ 3`).

Splits the remaining `3 ≤ k` regime cleanly into:
- `H1`: cubic cutoff `k = 3`;
- `H2`: higher polynomial cutoffs `4 ≤ k`.
-/

namespace OMA.R_Erdos693_erdos_693_R1_H2_R1

open Filter

/-- Cubic cutoff (`k = 3`) divisor-crossing bound. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ B : ℕ,
    3 ≤ B ∧ (B : ℝ) ≤ (Real.log n) ^ C ∧
    ∀ m : ℕ, B ∣ m → n ^ 2 - 1 ≤ m → m + B ≤ n ^ 3 →
      ∃ d : ℕ, n < d ∧ d < 2 * n ∧ m / d < (m + B) / d

/-- Higher polynomial cutoffs (`4 ≤ k`) divisor-crossing bound. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ k : ℕ, 4 ≤ k → ∀ᶠ n : ℕ in atTop, ∃ B : ℕ,
    3 ≤ B ∧ (B : ℝ) ≤ (Real.log n) ^ C ∧
    ∀ m : ℕ, B ∣ m → n ^ 2 - 1 ≤ m → m + B ≤ n ^ k →
      ∃ d : ℕ, n < d ∧ d < 2 * n ∧ m / d < (m + B) / d

theorem main : H1 → H2 → OMA.R_Erdos693_erdos_693_R1.H2 := by
  rintro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
  refine ⟨max (max C₁ C₂) 1, fun k hk => ?_⟩
  by_cases hk2 : k = 2
  · subst hk2
    have hev : ∀ᶠ n : ℕ in atTop, (3 : ℝ) ≤ Real.log (n : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3
    filter_upwards [hev, eventually_ge_atTop 2] with n hn3 hn2
    refine ⟨3, le_rfl, ?_, fun m _ hm1 hm2 => ?_⟩
    · have h1le : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
      calc (3 : ℝ) ≤ Real.log (n : ℝ) := hn3
        _ = (Real.log (n : ℝ)) ^ 1 := (pow_one _).symm
        _ ≤ (Real.log (n : ℝ)) ^ (max (max C₁ C₂) 1) :=
          pow_le_pow_right₀ h1le (le_max_right _ 1)
    · exfalso
      have hn1 : 1 ≤ n ^ 2 := by nlinarith
      omega
  · by_cases hk3 : k = 3
    · subst hk3
      filter_upwards [h₁, eventually_ge_atTop 3] with n hn hn3
      obtain ⟨B, hB3, hBlog, hcross⟩ := hn
      have h1le : (1 : ℝ) ≤ Real.log (n : ℝ) := by
        have he : Real.exp 1 < (n : ℝ) := by
          have hlt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
          have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
          linarith
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (n : ℝ) := (Real.log_lt_log (Real.exp_pos 1) he).le
      refine ⟨B, hB3, hBlog.trans (pow_le_pow_right₀ h1le
        (le_trans (le_max_left C₁ C₂) (le_max_left _ 1))), hcross⟩
    · filter_upwards [h₂ k (by omega), eventually_ge_atTop 3] with n hn hn3
      obtain ⟨B, hB3, hBlog, hcross⟩ := hn
      have h1le : (1 : ℝ) ≤ Real.log (n : ℝ) := by
        have he : Real.exp 1 < (n : ℝ) := by
          have hlt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
          have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
          linarith
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (n : ℝ) := (Real.log_lt_log (Real.exp_pos 1) he).le
      refine ⟨B, hB3, hBlog.trans (pow_le_pow_right₀ h1le
        (le_trans (le_max_right C₁ C₂) (le_max_left _ 1))), hcross⟩

end OMA.R_Erdos693_erdos_693_R1_H2_R1
