import OMAReductions.R_Constant7b_c7b_upper_bound_improved_R1
import Mathlib

/-!
An integer separation bound for the square gives an irrationality exponent
bound for the original value by testing square denominators.
-/

namespace OMA.R_Constant7b_c7b_upper_bound_improved_R1_H2_R1

open Filter NNReal ENNReal

/-- Evaluation of the complete elliptic integral at parameter one half. -/
def H1 : Prop :=
  Real.Gamma (1 / 4) ^ 2 = 4 * Real.sqrt Real.pi *
    (∫ t in (0 : ℝ)..Real.pi / 2, (Real.sqrt (1 - Real.sin t ^ 2 / 2))⁻¹)

/-- A separation estimate for integer linear forms in the period.
Only the coefficient of the period enters the height bound. -/
def H2 : Prop :=
  ∃ k : ℕ, 2 * k + 4 < 10 ^ 143 ∧
    ∀ᶠ b : ℕ in atTop, ∀ a : ℤ,
      1 ≤ (b : ℝ) ^ k * |(b : ℝ) * (4 * Real.sqrt Real.pi *
        (∫ t in (0 : ℝ)..Real.pi / 2, (Real.sqrt (1 - Real.sin t ^ 2 / 2))⁻¹)) - a|

lemma transfer (x : ℝ) (k : ℕ)
    (sep : ∀ᶠ b : ℕ in atTop, ∀ a : ℤ, 1 ≤ (b : ℝ)^k * |(b : ℝ) * x^2 - a|) :
    ¬ LiouvilleWith ((2*k+4 : ℕ) : ℝ) x := by
  intro h
  obtain ⟨B,hB⟩ := eventually_atTop.1 sep
  have freq := h.frequently_lt_rpow_neg
    (show ((2*k+3 : ℕ) : ℝ) < ((2*k+4 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨n, ⟨hn, hn'⟩, m, -, he⟩ := (((eventually_ge_atTop B).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 * |x| + 1)))).and_frequently freq).exists
  have hn1 : 1 ≤ (n : ℝ) := by linarith [abs_nonneg x]
  have hn0 : (0 : ℝ) < n := by linarith
  rw [Real.rpow_neg hn0.le, Real.rpow_natCast, ← one_div, lt_div_iff₀ (by positivity)] at he
  have small : |x - (m : ℝ) / n| < 1 := by
    exact lt_of_le_of_lt (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hn1)) he
  have plus : |x + (m : ℝ) / n| ≤ n := by
    rw [show x + (m : ℝ) / n = x + x - (x - m / n) by ring]
    exact (abs_sub _ _).trans (by linarith [abs_add_le x x])
  have low := hB (n^2) (hn.trans (Nat.le_self_pow (by decide) n)) (m^2)
  push_cast at low
  rw [show (n : ℝ)^2 * x^2 - (m : ℝ)^2 =
    (n : ℝ)^2 * (x - m / n) * (x + m / n) by field_simp; ring,
    abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)] at low
  apply he.not_ge
  refine low.trans ?_
  rw [pow_add, pow_mul]
  calc
    _ ≤ ((n : ℝ)^2)^k * (n^2 * |x - (m : ℝ) / n| * n) := by gcongr
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Constant7b_c7b_upper_bound_improved_R1.H2 := by
  rintro eval ⟨k, hk, sep⟩
  refine ⟨((2*k+4 : ℕ) : ℝ≥0), ?_, ?_⟩
  · rw [ENNReal.coe_natCast]
    exact_mod_cast hk
  · rw [NNReal.coe_natCast]
    apply transfer
    rw [show Real.Gamma (1 / 4) ^ 2 = _ from eval]
    exact sep

end OMA.R_Constant7b_c7b_upper_bound_improved_R1_H2_R1
