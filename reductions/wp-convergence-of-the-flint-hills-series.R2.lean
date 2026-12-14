import OMAStatements.S_wp_convergence_of_the_flint_hills_series

/-!
# Reduce convergence of the Flint Hills series via Jordan's inequality and unconditional generic `p`-series comparison

Defines the distance `distToPiZ m = |m - round(m / π) * π|` to the lattice `πℤ`, proves Jordan's
trigonometric lower bound `|sin m| ≥ (2 / π) * distToPiZ m`, and proves unconditionally that the
Flint Hills series is summable on the generic set `{n | 1 ≤ (n + 1) * distToPiZ(n + 1)²}` via
comparison with `∑ (π² / 4) / (n + 1)²`. Reduces global convergence strictly to the exceptional
Diophantine approximation set split into intermediate approximations (`H1`) and Dirichlet
continued-fraction convergents (`H2`).
-/

namespace OMA.R_wp_convergence_of_the_flint_hills_series_R2

open OMA.S_wp_convergence_of_the_flint_hills_series

/-- Distance from a positive real `x` to the nearest integer multiple of `π`. -/
private noncomputable def distToPiZ (m : ℕ) : ℝ :=
  |((m : ℝ) - (round ((m : ℝ) / Real.pi) : ℝ) * Real.pi)|

private theorem distToPiZ_nonneg (m : ℕ) : 0 ≤ distToPiZ m :=
  abs_nonneg _

private theorem distToPiZ_le_pi_div_two (m : ℕ) : distToPiZ m ≤ Real.pi / 2 := by
  unfold distToPiZ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrew : (m : ℝ) - (round ((m : ℝ) / Real.pi) : ℝ) * Real.pi =
      ((m : ℝ) / Real.pi - (round ((m : ℝ) / Real.pi) : ℝ)) * Real.pi := by
    field_simp [ne_of_gt hpi]
  rw [hrew, abs_mul, abs_of_pos hpi]
  have hround : |(m : ℝ) / Real.pi - (round ((m : ℝ) / Real.pi) : ℝ)| ≤ 1 / 2 :=
    abs_sub_round ((m : ℝ) / Real.pi)
  nlinarith

private theorem jordan_sin_lower (m : ℕ) :
    2 / Real.pi * distToPiZ m ≤ |Real.sin (m : ℝ)| := by
  let k : ℤ := round ((m : ℝ) / Real.pi)
  let t : ℝ := (m : ℝ) - (k : ℝ) * Real.pi
  have hsin_eq : |Real.sin (m : ℝ)| = |Real.sin (|t|)| := by
    have hshift : Real.sin t = (-1 : ℝ) ^ k * Real.sin (m : ℝ) :=
      Real.sin_sub_int_mul_pi (m : ℝ) k
    have habs_t : |Real.sin t| = |Real.sin (m : ℝ)| := by
      rw [hshift, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rw [← habs_t]
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, Real.sin_neg, abs_neg]
  have hle : |t| ≤ Real.pi / 2 := distToPiZ_le_pi_div_two m
  have hjordan : 2 / Real.pi * |t| ≤ Real.sin |t| := Real.mul_le_sin (abs_nonneg t) hle
  have hnonneg : 0 ≤ 2 / Real.pi * |t| :=
    mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) (abs_nonneg t)
  rw [hsin_eq, abs_of_nonneg (le_trans hnonneg hjordan)]
  exact hjordan

private theorem flintHills_nonneg (n : ℕ) : 0 ≤ flintHillsSeries n := by
  unfold flintHillsSeries
  positivity

private theorem flintHills_le_generic (n : ℕ)
    (hgen : 1 ≤ ((n : ℝ) + 1) * (distToPiZ (n + 1)) ^ 2) :
    flintHillsSeries n ≤ (Real.pi ^ 2 / 4) * (1 / ((n : ℝ) + 1) ^ 2) := by
  unfold flintHillsSeries
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hd_pos : 0 < distToPiZ (n + 1) := by
    by_contra hle
    have hd0 : distToPiZ (n + 1) = 0 := le_antisymm (not_lt.mp hle) (distToPiZ_nonneg _)
    rw [hd0] at hgen
    norm_num at hgen
  have hj := jordan_sin_lower (n + 1)
  have hj_cast : 2 / Real.pi * distToPiZ (n + 1) ≤ |Real.sin ((n : ℝ) + 1)| := by
    simpa [Nat.cast_add, Nat.cast_one] using hj
  have hsin_sq : (2 / Real.pi * distToPiZ (n + 1)) ^ 2 ≤ (Real.sin ((n : ℝ) + 1)) ^ 2 := by
    have hnn : 0 ≤ 2 / Real.pi * distToPiZ (n + 1) := by positivity
    have hsq := mul_self_le_mul_self hnn hj_cast
    simpa [sq, abs_mul_abs_self] using hsq
  have hden_pos : 0 < (4 / Real.pi ^ 2) * ((n : ℝ) + 1) ^ 2 := by positivity
  have hden_le : (4 / Real.pi ^ 2) * ((n : ℝ) + 1) ^ 2 ≤
      ((n : ℝ) + 1) ^ 3 * (Real.sin ((n : ℝ) + 1)) ^ 2 := by
    have h1 : (4 / Real.pi ^ 2) * ((n : ℝ) + 1) ^ 2 ≤
        (4 / Real.pi ^ 2) * ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) * (distToPiZ (n + 1)) ^ 2) := by
      nlinarith
    have h2 : (4 / Real.pi ^ 2) * ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) * (distToPiZ (n + 1)) ^ 2) =
        ((n : ℝ) + 1) ^ 3 * (2 / Real.pi * distToPiZ (n + 1)) ^ 2 := by
      ring
    have h3 : ((n : ℝ) + 1) ^ 3 * (2 / Real.pi * distToPiZ (n + 1)) ^ 2 ≤
        ((n : ℝ) + 1) ^ 3 * (Real.sin ((n : ℝ) + 1)) ^ 2 := by
      exact mul_le_mul_of_nonneg_left hsin_sq (by positivity)
    linarith
  have hrec := one_div_le_one_div_of_le hden_pos hden_le
  refine hrec.trans_eq ?_
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := ne_of_gt hn1
  field_simp [hpi_ne, hn1_ne]

private theorem summable_generic_part :
    Summable (fun n : ℕ =>
      if 1 ≤ ((n : ℝ) + 1) * (distToPiZ (n + 1)) ^ 2 then flintHillsSeries n else 0) := by
  have hp2 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h0 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hshift := (summable_nat_add_iff 1).mpr h0
    simpa [Nat.cast_add, Nat.cast_one] using hshift
  have hmaj : Summable (fun n : ℕ => (Real.pi ^ 2 / 4) * (1 / ((n : ℝ) + 1) ^ 2)) :=
    hp2.mul_left _
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hmaj
  · split_ifs
    · exact flintHills_nonneg n
    · exact le_rfl
  · split_ifs with hgen
    · exact flintHills_le_generic n hgen
    · positivity

/-- Summability of the Flint Hills series over intermediate Diophantine approximations
`1 / (n + 1) ≤ distToPiZ(n + 1) < 1 / √(n + 1)`. -/
def H1 : Prop :=
  Summable (fun n : ℕ =>
    let d := |(((n + 1 : ℕ) : ℝ) - (round (((n + 1 : ℕ) : ℝ) / Real.pi) : ℝ) * Real.pi)|
    if ((n : ℝ) + 1)⁻¹ ≤ d ∧ ((n : ℝ) + 1) * d ^ 2 < 1
    then flintHillsSeries n else 0)

/-- Summability of the Flint Hills series over Dirichlet continued-fraction convergents
`distToPiZ(n + 1) < 1 / (n + 1)`. -/
def H2 : Prop :=
  Summable (fun n : ℕ =>
    let d := |(((n + 1 : ℕ) : ℝ) - (round (((n + 1 : ℕ) : ℝ) / Real.pi) : ℝ) * Real.pi)|
    if d < ((n : ℝ) + 1)⁻¹ then flintHillsSeries n else 0)

theorem main : H1 → H2 → type_of% @OMA.S_wp_convergence_of_the_flint_hills_series.main := by
  intro h1 h2
  have hsum : Summable (fun n : ℕ =>
      (if 1 ≤ ((n : ℝ) + 1) * (distToPiZ (n + 1)) ^ 2 then flintHillsSeries n else 0) +
      ((if ((n : ℝ) + 1)⁻¹ ≤ distToPiZ (n + 1) ∧ ((n : ℝ) + 1) * (distToPiZ (n + 1)) ^ 2 < 1
        then flintHillsSeries n else 0) +
       (if distToPiZ (n + 1) < ((n : ℝ) + 1)⁻¹ then flintHillsSeries n else 0))) :=
    summable_generic_part.add (h1.add h2)
  refine Summable.of_nonneg_of_le flintHills_nonneg (fun n => ?_) hsum
  by_cases hgen : 1 ≤ ((n : ℝ) + 1) * (distToPiZ (n + 1)) ^ 2
  · have hnn1 : 0 ≤ (if ((n : ℝ) + 1)⁻¹ ≤ distToPiZ (n + 1) ∧ ((n : ℝ) + 1) * (distToPiZ (n + 1)) ^ 2 < 1
        then flintHillsSeries n else 0) := by
      split_ifs <;> [exact flintHills_nonneg n; exact le_rfl]
    have hnn2 : 0 ≤ (if distToPiZ (n + 1) < ((n : ℝ) + 1)⁻¹ then flintHillsSeries n else 0) := by
      split_ifs <;> [exact flintHills_nonneg n; exact le_rfl]
    simp only [hgen, if_true]
    linarith
  · have hlt1 : ((n : ℝ) + 1) * (distToPiZ (n + 1)) ^ 2 < 1 := not_le.mp hgen
    by_cases hdir : distToPiZ (n + 1) < ((n : ℝ) + 1)⁻¹
    · have hnotint : ¬ (((n : ℝ) + 1)⁻¹ ≤ distToPiZ (n + 1) ∧ ((n : ℝ) + 1) * (distToPiZ (n + 1)) ^ 2 < 1) :=
        fun h => not_lt.mpr h.1 hdir
      simp [hgen, hdir, hnotint]
    · have hint : ((n : ℝ) + 1)⁻¹ ≤ distToPiZ (n + 1) ∧ ((n : ℝ) + 1) * (distToPiZ (n + 1)) ^ 2 < 1 :=
        ⟨not_lt.mp hdir, hlt1⟩
      simp [hgen, hdir, hint]

end OMA.R_wp_convergence_of_the_flint_hills_series_R2
