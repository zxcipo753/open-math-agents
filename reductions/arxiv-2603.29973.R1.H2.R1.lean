import OMAReductions.R_arxiv_2603_29973_R1
import Mathlib

namespace OMA.R_arxiv_2603_29973_R1_H2_R1
open MeasureTheory OMA.S_arxiv_2603_29973

/-- The three cosine moments produce the central binomial coefficient and
two signed trinomial coefficients. The imaginary factors encode the negative
constant terms. The product of the three modulus bounds is at most 4·10·85. -/
def H1 : Prop :=
  let Z := fun x : Fin 3 → ℝ =>
    (2 + 2 * (Real.cos (Real.pi * x 0) : ℂ)) *
    (8 + 6 * Complex.I * (Real.cos (Real.pi * x 1) : ℂ)) *
    (7 + 6 * Complex.I * (Real.cos (Real.pi * x 2) : ℂ))^2 / (-7225)
  (∀ x, ‖Z x‖ ≤ 1/2) ∧
  ∀ k : ℕ, (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, Z x ^ k).re =
    (Nat.choose (2*k) k : ℝ) * trinomial k 8 (-9) * trinomial (2*k) 7 (-9) /
      (-((85 : ℝ)^2))^k

/-- A single period integral with no infinite series. -/
def H2 : Prop :=
  let Z := fun x : Fin 3 → ℝ =>
    (2 + 2 * (Real.cos (Real.pi * x 0) : ℂ)) *
    (8 + 6 * Complex.I * (Real.cos (Real.pi * x 1) : ℂ)) *
    (7 + 6 * Complex.I * (Real.cos (Real.pi * x 2) : ℂ))^2 / (-7225)
  (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1,
    585 * (Z x / (1-Z x)^2) + 136 * (1-Z x)⁻¹).re =
      85 * Real.sqrt 255 / (6 * Real.pi)

theorem main : H1 → H2 → OMA.R_arxiv_2603_29973_R1.H2 := by
  intro moments period
  let Z := fun x : Fin 3 → ℝ =>
    (2 + 2 * (Real.cos (Real.pi * x 0) : ℂ)) *
    (8 + 6 * Complex.I * (Real.cos (Real.pi * x 1) : ℂ)) *
    (7 + 6 * Complex.I * (Real.cos (Real.pi * x 2) : ℂ))^2 / (-7225)
  obtain ⟨bound,coeff⟩ := moments
  let μ := volume.restrict (Set.Icc (0 : Fin 3 → ℝ) 1)
  have : IsFiniteMeasure μ := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top
  let f := fun (k : ℕ) (x : Fin 3 → ℝ) => ((585:ℂ) * k + 136) * Z x ^ k
  have integr (k : ℕ) : Integrable (f k) μ := by
    have hc : Continuous (f k) := by unfold f Z; fun_prop
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  have maj : Summable (fun k : ℕ => (585 * (k:ℝ) + 136) * (1/2 : ℝ)^k) := by
    have h : ‖(1/2:ℝ)‖ < 1 := by norm_num
    have a := (hasSum_coe_mul_geometric_of_norm_lt_one h).summable
    have b := summable_geometric_of_norm_lt_one h
    exact ((a.mul_left 585).add (b.mul_left 136)).congr fun k => by ring
  have absSum : Summable (fun k => ∫ x, ‖f k x‖ ∂μ) := by
    apply (maj.mul_left (μ.real Set.univ)).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _)
    intro k
    have hb (x) : ‖f k x‖ ≤ (585 * (k:ℝ) + 136) * (1/2 : ℝ)^k := by
      unfold f
      rw [norm_mul, norm_pow]
      have hw : ‖(585:ℂ) * k + 136‖ = 585 * (k:ℝ) + 136 := by
        simpa [abs_of_nonneg (show 0 ≤ 585 * (k:ℝ) + 136 by positivity)] using Complex.norm_real (585 * (k:ℝ) + 136)
      rw [hw]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (bound x) k)
        (by positivity)
    simpa only [integral_const, smul_eq_mul] using
      integral_mono (integr k).norm (integrable_const _) hb
  have eval (x : Fin 3 → ℝ) : (∑' k, f k x) =
      585 * (Z x / (1-Z x)^2) + 136 * (1-Z x)⁻¹ := by
    have h : ‖Z x‖ < 1 := (bound x).trans_lt (by norm_num)
    have a := (hasSum_coe_mul_geometric_of_norm_lt_one h).mul_left 585
    have b := (hasSum_geometric_of_norm_lt_one h).mul_left 136
    exact ((a.add b).congr_fun (fun k => by unfold f; ring)).tsum_eq
  have h := Complex.reCLM.hasSum (hasSum_integral_of_summable_integral_norm integr absSum)
  have val : Complex.reCLM (∫ x, ∑' k, f k x ∂μ) =
      85 * Real.sqrt 255 / (6 * Real.pi) := by
    simp_rw [eval]
    exact period
  rw [val] at h
  apply h.congr_fun
  intro k
  unfold f
  rw [integral_const_mul]
  symm
  change (_ * _ : ℂ).re = _
  have hr := coeff k
  change (∫ x, Z x ^ k ∂μ).re = _ at hr
  rw [show (585:ℂ) * k + 136 = ((585 * (k:ℝ) + 136 : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hr]
  unfold term
  push_cast
  ring

end OMA.R_arxiv_2603_29973_R1_H2_R1
