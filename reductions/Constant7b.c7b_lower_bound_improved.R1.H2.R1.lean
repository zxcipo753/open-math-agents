import OMAReductions.R_Constant7b_c7b_lower_bound_improved_R1
import Mathlib

/-! Approximation from adjacent rational endpoints with a large denominator gap. -/

namespace OMA.R_Constant7b_c7b_lower_bound_improved_R1_H2_R1

open Filter NNReal

/-- Exclude equality at the endpoint with the smaller denominator. -/
def H1 : Prop :=
  Irrational (Real.Gamma (1 / 4))

/-- Infinitely often a unimodular interval containing the value has a
power gap between its two denominators, in either orientation. -/
def H2 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ q : ℕ in atTop, ∃ (r : ℕ) (a b : ℤ),
    (q : ℝ) ^ (1 + δ) < r ∧ |a * (r : ℤ) - b * (q : ℤ)| = 1 ∧
    Real.Gamma (1 / 4) ∈ Set.uIcc ((a : ℝ) / q) ((b : ℝ) / r)

lemma gap {x a b q r δ : ℝ} (hq : 0 < q) (hr : q ^ (1 + δ) < r)
    (det : |a*r-b*q| = 1) (h : x ∈ Set.uIcc (a/q) (b/r)) :
    |x - a/q| < 1 / q ^ (2 + δ) := by
  have rp : 0 < r := lt_trans (by positivity) hr
  have bound : |x - a/q| ≤ |a/q - b/r| := by
    rcases Set.mem_uIcc.mp h with ⟨l, u⟩ | ⟨l, u⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr l), abs_of_nonpos (sub_nonpos.mpr (l.trans u))]
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr u), abs_of_nonneg (sub_nonneg.mpr (l.trans u))]
      linarith
  apply bound.trans_lt
  rw [show a/q - b/r = (a*r-b*q)/(q*r) by field_simp, abs_div, det,
    abs_of_pos (mul_pos hq rp), show (2:ℝ) + δ = 1 + (1 + δ) by ring,
    Real.rpow_add hq, Real.rpow_one]
  exact one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_left hr hq)

theorem main : H1 → H2 → OMA.R_Constant7b_c7b_lower_bound_improved_R1.H2 := by
  intro irr h
  obtain ⟨δ, hd, many⟩ := h
  refine ⟨⟨2 + δ, by positivity⟩, ?_, 1, ?_⟩
  · change (2 : ℝ) < 2 + δ
    linarith
  apply (many.and_eventually (eventually_gt_atTop 0)).mono
  rintro q ⟨⟨r, a, b, hr, det, inside⟩, hq⟩
  refine ⟨a, ?_, gap (by exact_mod_cast hq) hr (by exact_mod_cast det) inside⟩
  exact irr.ne_rational a q

end OMA.R_Constant7b_c7b_lower_bound_improved_R1_H2_R1
