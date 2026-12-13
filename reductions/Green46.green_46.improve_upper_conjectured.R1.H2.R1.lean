import OMAReductions.R_Green46_green_46_improve_upper_conjectured_R1

/-!
# Exponent Monotonicity and Dyadic-Precision Reduction (`x^(1 + 2⁻ᵐ)`) for Green's Problem 46 (`R1.H2`)

Unconditionally proves that for `x ≥ 1`, the upper bound `Green46.maxY x ≤ x ^ (1 + 1 / (k + 1))`
is monotone in `1 / (k + 1)`, collapsing `∀ k : ℕ` to dyadic exponents `1 + (1 / 2) ^ m` (`m : ℕ`),
and splits `Green46.green_46.improve_upper_conjectured.R1.H2` into:
- `H1`: the quadratic bound (`m = 0`, `Green46.maxY x ≤ x ^ 2` for sufficiently large `x`);
- `H2`: strictly sub-quadratic dyadic bounds (`1 ≤ m`, `Green46.maxY x ≤ x ^ (1 + (1 / 2) ^ m)`).
-/

namespace OMA.R_Green46_green_46_improve_upper_conjectured_R1_H2_R1

/-- Quadratic eventual bound (`m = 0`): `Green46.maxY x ≤ x ^ 2`. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ x : ℕ, N ≤ x → Green46.maxY x ≤ (x : ℝ) ^ (2 : ℕ)

/-- Strictly sub-quadratic dyadic bounds (`1 ≤ m`): `Green46.maxY x ≤ x ^ (1 + (1 / 2) ^ m)`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    Green46.maxY x ≤ (x : ℝ) ^ (1 + (1 / 2 : ℝ) ^ m)

theorem main :
    H1 → H2 → OMA.R_Green46_green_46_improve_upper_conjectured_R1.H2 := by
  intro h1 h2 k
  by_cases hk0 : k = 0
  · subst hk0
    obtain ⟨N, hN⟩ := h1
    refine ⟨N, fun x hx => ?_⟩
    have h2' : (1 : ℝ) + 1 / ((0 : ℕ) + 1 : ℝ) = (2 : ℝ) := by norm_num
    rw [h2', Real.rpow_two]
    exact hN x hx
  · have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hpos (show (1 / 2 : ℝ) < 1 by norm_num)
    let m : ℕ := max 1 r
    have hm1 : 1 ≤ m := le_max_left 1 r
    have hmr : r ≤ m := le_max_right 1 r
    have hpow_le : (1 / 2 : ℝ) ^ m ≤ 1 / ((k : ℝ) + 1) :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmr).trans hr.le
    obtain ⟨N, hN⟩ := h2 m hm1
    refine ⟨max 1 N, fun x hx => ?_⟩
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast le_trans (le_max_left 1 N) hx
    have hxb := hN x (le_trans (le_max_right 1 N) hx)
    have hrpow : (x : ℝ) ^ (1 + (1 / 2 : ℝ) ^ m) ≤ (x : ℝ) ^ (1 + 1 / ((k : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    exact le_trans hxb hrpow

end OMA.R_Green46_green_46_improve_upper_conjectured_R1_H2_R1
