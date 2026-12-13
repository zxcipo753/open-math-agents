import OMAReductions.R_DirichletCharacter_distinct_prop_lt_R2

/-!
# Precision Monotonicity (`j = 2^m`) and Modulus Split (`M = 1` vs. `M ≥ 2`) for Distinct Zeros Proportion of `L(s, χ)` (`R2.H2`)

Unconditionally proves that the integer-ratio bound `j * a * N ≤ j * b * Nd + b * N` is monotone
in the precision parameter `j ≥ 1` (`1 ≤ j ≤ k` and `k * a * N ≤ k * b * Nd + b * N` imply
`j * a * N ≤ j * b * Nd + b * N`), collapsing `∀ j ≥ 1` to dyadic precisions `j = 2 ^ m`, and
splits `DirichletCharacter.distinct_prop_lt.R2.H2` by conductor modulus:
- `H1`: conductor `M = 1` (the trivial character / Riemann zeta case, dyadic `j = 2 ^ m`);
- `H2`: conductors `2 ≤ M` (genuine non-trivial primitive Dirichlet characters, dyadic `j = 2 ^ m`).
-/

namespace OMA.R_DirichletCharacter_distinct_prop_lt_R2_H2_R2

open ZetaZeros

private lemma prec_mono {j k a b n nd : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    (h : k * a * n ≤ k * b * nd + b * n) : j * a * n ≤ j * b * nd + b * n := by
  have hk0 : 0 < k := lt_of_lt_of_le hj hjk
  have hmul : k * (j * a * n) ≤ k * (j * b * nd + b * n) := by
    calc k * (j * a * n) = j * (k * a * n) := by ring
      _ ≤ j * (k * b * nd + b * n) := Nat.mul_le_mul_left j h
      _ = k * (j * b * nd) + j * (b * n) := by ring
      _ ≤ k * (j * b * nd) + k * (b * n) := Nat.add_le_add_left (Nat.mul_le_mul_right (b * n) hjk) _
      _ = k * (j * b * nd + b * n) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hk0

/-- Conductor `M = 1` (Riemann zeta case) at dyadic precisions `j = 2 ^ m`. -/
def H1 : Prop :=
  ∀ (χ : DirichletCharacter ℂ 1), χ.IsPrimitive →
    ∃ a b : ℕ, 0 < b ∧ (3 - montgomeryTaylorConst⁻¹) / 2 < (a : ℝ) / b ∧
      ∀ m : ℕ, ∃ T₀ : ℝ, ∀ T ≥ T₀,
        2 ^ m * a * N (DirichletCharacter.LFunction χ) T (2 * T) ≤
          2 ^ m * b * Nd (DirichletCharacter.LFunction χ) T (2 * T) +
            b * N (DirichletCharacter.LFunction χ) T (2 * T)

/-- Non-trivial conductors `2 ≤ M` (genuine primitive Dirichlet characters) at dyadic precisions
`j = 2 ^ m`. -/
def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M], 2 ≤ M → ∀ (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∃ a b : ℕ, 0 < b ∧ (3 - montgomeryTaylorConst⁻¹) / 2 < (a : ℝ) / b ∧
      ∀ m : ℕ, ∃ T₀ : ℝ, ∀ T ≥ T₀,
        2 ^ m * a * N (DirichletCharacter.LFunction χ) T (2 * T) ≤
          2 ^ m * b * Nd (DirichletCharacter.LFunction χ) T (2 * T) +
            b * N (DirichletCharacter.LFunction χ) T (2 * T)

theorem main :
    H1 → H2 → OMA.R_DirichletCharacter_distinct_prop_lt_R2.H2 := by
  intro h1 h2 M hM χ hχ
  have hM0 : M ≠ 0 := hM.out
  have hdyadic : ∃ a b : ℕ, 0 < b ∧ (3 - montgomeryTaylorConst⁻¹) / 2 < (a : ℝ) / b ∧
      ∀ m : ℕ, ∃ T₀ : ℝ, ∀ T ≥ T₀,
        2 ^ m * a * N (DirichletCharacter.LFunction χ) T (2 * T) ≤
          2 ^ m * b * Nd (DirichletCharacter.LFunction χ) T (2 * T) +
            b * N (DirichletCharacter.LFunction χ) T (2 * T) := by
    by_cases hM1 : M = 1
    · subst hM1
      exact h1 χ hχ
    · exact h2 M (by omega) χ hχ
  obtain ⟨a, b, hb, hrat, hdy⟩ := hdyadic
  refine ⟨a, b, hb, hrat, fun j hj => ?_⟩
  let m : ℕ := Nat.log 2 j + 1
  have hj_le : j ≤ 2 ^ m := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) j).le
  obtain ⟨T₀, hT₀⟩ := hdy m
  exact ⟨T₀, fun T hT => prec_mono hj hj_le (hT₀ T hT)⟩

end OMA.R_DirichletCharacter_distinct_prop_lt_R2_H2_R2
