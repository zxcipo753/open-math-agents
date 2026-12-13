import OMAReductions.R_DirichletCharacter_distinct_prop_one_hundred_R2

/-!
# Discharge of `j = 1`, Ratio Monotonicity to Dyadic `j = 2^m`, and Modulus Split (`M = 1` vs. `M ≥ 2`) for Distinct Zeros of `L(s, χ)` (`R2.H2`)

Unconditionally establishes two arithmetic reductions for
`DirichletCharacter.distinct_prop_one_hundred.R2.H2`:
1. `j = 1` holds trivially (`(1 - 1) * N = 0 ≤ 1 * Nd` with `T₀ = 0`).
2. For `1 ≤ j ≤ k`, `(k - 1) * N ≤ k * Nd` implies `(j - 1) * N ≤ j * Nd`, collapsing `∀ j ≥ 2`
   to dyadic multipliers `j = 2 ^ m` (`1 ≤ m`).

Splits the primitive Dirichlet characters by conductor modulus:
- `H1`: conductor `M = 1` (the trivial character / Riemann zeta case, dyadic `j = 2 ^ m`);
- `H2`: conductors `2 ≤ M` (genuine non-trivial primitive Dirichlet characters, dyadic `j = 2 ^ m`).
-/

namespace OMA.R_DirichletCharacter_distinct_prop_one_hundred_R2_H2_R1

open ZetaZeros

private lemma ratio_mono {j k a b : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    (h : (k - 1) * a ≤ k * b) : (j - 1) * a ≤ j * b := by
  have hk0 : 0 < k := lt_of_lt_of_le hj hjk
  have h1 : (j - 1) * k ≤ j * (k - 1) := by
    have hjk1 : j * (k - 1) + j = j * k := by
      have : j * (k - 1) + j * 1 = j * ((k - 1) + 1) := (Nat.mul_add j (k - 1) 1).symm
      rw [mul_one, Nat.sub_add_cancel hk0] at this
      exact this
    have hjk2 : (j - 1) * k + k = j * k := by
      have : (j - 1) * k + 1 * k = ((j - 1) + 1) * k := (Nat.add_mul (j - 1) 1 k).symm
      rw [one_mul, Nat.sub_add_cancel hj] at this
      exact this
    omega
  have hmul : k * ((j - 1) * a) ≤ k * (j * b) := by
    calc k * ((j - 1) * a) = ((j - 1) * k) * a := by ring
      _ ≤ (j * (k - 1)) * a := Nat.mul_le_mul_right a h1
      _ = j * ((k - 1) * a) := by ring
      _ ≤ j * (k * b) := Nat.mul_le_mul_left j h
      _ = k * (j * b) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hk0

/-- Conductor `M = 1` (Riemann zeta case) at dyadic multipliers `j = 2 ^ m` (`1 ≤ m`). -/
def H1 : Prop :=
  ∀ (χ : DirichletCharacter ℂ 1), χ.IsPrimitive →
    ∀ m : ℕ, 1 ≤ m → ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (2 ^ m - 1) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤
        2 ^ m * Nd (DirichletCharacter.LFunction χ) T (2 * T)

/-- Non-trivial conductors `2 ≤ M` (genuine primitive Dirichlet characters) at dyadic multipliers
`j = 2 ^ m` (`1 ≤ m`). -/
def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M], 2 ≤ M → ∀ (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∀ m : ℕ, 1 ≤ m → ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (2 ^ m - 1) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤
        2 ^ m * Nd (DirichletCharacter.LFunction χ) T (2 * T)

theorem main :
    H1 → H2 → OMA.R_DirichletCharacter_distinct_prop_one_hundred_R2.H2 := by
  intro h1 h2 M hM χ hχ j hj
  by_cases hj1 : j = 1
  · subst hj1
    exact ⟨0, fun _ _ => by simp⟩
  · let m : ℕ := Nat.log 2 j + 1
    have hm1 : 1 ≤ m := by omega
    have hj_le : j ≤ 2 ^ m := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) j).le
    have hM0 : M ≠ 0 := hM.out
    by_cases hM1 : M = 1
    · subst hM1
      obtain ⟨T₀, hT₀⟩ := h1 χ hχ m hm1
      exact ⟨T₀, fun T hT => ratio_mono hj hj_le (hT₀ T hT)⟩
    · obtain ⟨T₀, hT₀⟩ := h2 M (by omega) χ hχ m hm1
      exact ⟨T₀, fun T hT => ratio_mono hj hj_le (hT₀ T hT)⟩

end OMA.R_DirichletCharacter_distinct_prop_one_hundred_R2_H2_R1
