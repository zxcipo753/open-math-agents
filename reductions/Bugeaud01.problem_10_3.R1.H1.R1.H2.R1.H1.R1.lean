import OMAReductions.R_Bugeaud01_problem_10_3_R1_H1_R1_H2_R1

/-!
# A factorial residue test for even exponents

Use the Taylor polynomial at one, with numerator A over the common
denominator L!. Raising to the nth power costs at most n times 4^n
in the approximation error. Taking L = 3n + 2 + k absorbs that loss
and gives another factor n for each extra term.

The remaining arithmetic test uses a single residue for each even n.
Its distances to the two ends of the residue interval control the
distance to every integer, with one extra power of n for the error.
-/

namespace OMA.R_Bugeaud01_problem_10_3_R1_H1_R1_H2_R1_H1_R1

open Finset

/-- Uniform error after raising the rational approximation to the nth power. -/
def H1 : Prop :=
  ∀ n k : ℕ, 2 ≤ n →
    let L := 3 * n + 2 + k
    let A := ∑ i ∈ range (L + 1), L.factorial / i.factorial
    (n : ℝ) ^ k * |Real.exp n - ((A : ℝ) / L.factorial) ^ n| ≤ 1 / 2

/-- Separation of the powered numerator from both endpoints modulo the
powered factorial. All operations in this condition are on natural numbers. -/
def H2 : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∀ n : ℕ, 2 ≤ n → Even n →
    let L := 3 * n + 2 + k
    let D := L.factorial ^ n
    let A := ∑ i ∈ range (L + 1), L.factorial / i.factorial
    let r := A ^ n % D
    D < n ^ k * min r (D - r)

theorem polynomial (L : ℕ) :
    (((∑ i ∈ range (L + 1), L.factorial / i.factorial) : ℕ) : ℝ) / L.factorial =
      ∑ i ∈ range (L + 1), (1 : ℝ) ^ i / i.factorial := by
  rw [Nat.cast_sum, sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.cast_div_charZero (Nat.factorial_dvd_factorial (Nat.le_of_lt_succ (mem_range.mp hi))),
    one_pow]
  have h : (0 : ℝ) < L.factorial := by positivity
  field_simp

private lemma base_error (L : ℕ) :
    |Real.exp 1 - (((∑ i ∈ range (L + 1), L.factorial / i.factorial) : ℕ) : ℝ) / L.factorial| ≤
      2 / ((L + 1).factorial : ℝ) := by
  rw [polynomial]
  refine le_trans (Real.exp_bound (by norm_num : |(1 : ℝ)| ≤ 1) (Nat.succ_pos L)) ?_
  rw [abs_one, one_pow, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L)
    (Nat.cast_nonneg (α := ℝ) (L + 1).factorial)]

private lemma budget (n k : ℕ) :
    4 * n ^ k * n * 4 ^ n ≤ (3 * n + 2 + k + 1).factorial := by
  induction k with
  | zero =>
    have aux (j : ℕ) : 2 ^ j ≤ (j + 1).factorial := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, Nat.factorial_succ (j + 1), mul_comm]
        exact Nat.mul_le_mul (by omega) ih
    calc
      _ ≤ 4 * 1 * 2 ^ n * 4 ^ n := by
        rw [pow_zero]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
      _ = 2 ^ (3 * n + 2) := by
        rw [pow_add, pow_mul, show (2 : ℕ) ^ 3 = 2 * 4 by decide, mul_pow]
        ring
      _ ≤ _ := aux _
  | succ k ih =>
    rw [show 3 * n + 2 + (k + 1) + 1 = (3 * n + 2 + k + 1) + 1 by omega,
      Nat.factorial_succ (3 * n + 2 + k + 1), pow_succ]
    calc
      _ = n * (4 * n ^ k * n * 4 ^ n) := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) ih

/-- The factorial cutoff suffices uniformly in the requested precision. -/
theorem approximation : H1 := by
  intro n k hn
  let L := 3 * n + 2 + k
  let a : ℝ := (((∑ i ∈ range (L + 1), L.factorial / i.factorial) : ℕ) : ℝ) / L.factorial
  let F : ℝ := (L + 1).factorial
  have hF : 2 ≤ F := by
    dsimp [F]
    exact_mod_cast (show 2 ≤ L + 1 by dsimp [L]; omega).trans (Nat.self_le_factorial _)
  have hp : 0 < F := by linarith
  have he : |Real.exp 1 - a| ≤ 2 / F := base_error L
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hm : max |Real.exp 1| |a| ≤ 4 := by
    rw [abs_of_pos (Real.exp_pos _), abs_of_nonneg ha]
    have h1 : 2 / F ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
    exact max_le (by linarith [Real.exp_one_lt_three])
      (by linarith [(abs_le.mp he).1, Real.exp_one_lt_three])
  have hb : 4 * (n : ℝ) ^ k * n * 4 ^ n ≤ F := by
    dsimp [F, L]
    exact_mod_cast budget n k
  change (n : ℝ) ^ k * |Real.exp n - a ^ n| ≤ 1 / 2
  rw [show Real.exp n = Real.exp 1 ^ n by simp]
  calc
    _ ≤ (n : ℝ) ^ k * (2 / F * n * (4 : ℝ) ^ n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (abs_pow_sub_pow_le _ _ n).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_right he (by positivity))
        ((pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hm _).trans
          (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1))) (by positivity) (by positivity)
    _ ≤ _ := by
      field_simp
      nlinarith

private lemma residue_gap (X D m : ℕ) (hD : 0 < D) :
    (min (X % D) (D - X % D) : ℕ) ≤ |(X : ℝ) - (m : ℝ) * D| := by
  have he := Nat.div_add_mod X D
  have hr := Nat.mod_lt X hD
  by_cases hm : m ≤ X / D
  · have h : min (X % D) (D - X % D) + m * D ≤ X := by
      have hl := Nat.mul_le_mul_left D hm
      rw [mul_comm m D]
      omega
    exact le_trans (le_sub_iff_add_le.mpr (by exact_mod_cast h)) (le_abs_self _)
  · have h : min (X % D) (D - X % D) + X ≤ m * D := by
      have hl := Nat.mul_le_mul_left D (show X / D + 1 ≤ m by omega)
      rw [mul_add, mul_one] at hl
      rw [mul_comm m D]
      omega
    rw [abs_sub_comm]
    exact le_trans (le_sub_iff_add_le.mpr (by exact_mod_cast h)) (le_abs_self _)

theorem main : H1 → H2 → OMA.R_Bugeaud01_problem_10_3_R1_H1_R1_H2_R1.H1 := by
  intro approx sep
  obtain ⟨k, _, hk⟩ := sep
  refine ⟨k + 1, Nat.succ_pos _, ?_⟩
  intro n hn hpar m _
  let L := 3 * n + 2 + k
  let X := (∑ i ∈ range (L + 1), L.factorial / i.factorial) ^ n
  let D := L.factorial ^ n
  let a : ℝ := ((((∑ i ∈ range (L + 1), L.factorial / i.factorial) : ℕ) : ℝ) / L.factorial) ^ n
  have hd : 0 < D := pow_pos (Nat.factorial_pos _) _
  have hD : (0 : ℝ) < D := by exact_mod_cast hd
  have hs : D < n ^ k * min (X % D) (D - X % D) := hk n hn hpar
  have gap : 1 < (n : ℝ) ^ k * |a - m| := by
    have ha : a - m = ((X : ℝ) - m * (D : ℝ)) / D := by
      have he : a = (X : ℝ) / D := by simp [X, D, a, div_pow]
      rw [he, sub_div, mul_div_cancel_right₀ _ hD.ne']
    rw [ha, abs_div, abs_of_pos hD, ← mul_div_assoc, lt_div_iff₀ hD, one_mul]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (residue_gap X D m hd) (by positivity))
    exact_mod_cast hs
  have err : (n : ℝ) ^ k * |Real.exp n - a| ≤ 1 / 2 := approx n k hn
  have tri := abs_sub_le a (Real.exp n) (m : ℝ)
  rw [abs_sub_comm a (Real.exp n)] at tri
  have ht := mul_le_mul_of_nonneg_left tri (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) k)
  rw [mul_add] at ht
  have hh : 1 / 2 < (n : ℝ) ^ k * |Real.exp n - m| := by linarith
  rw [pow_succ, mul_right_comm]
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

end OMA.R_Bugeaud01_problem_10_3_R1_H1_R1_H2_R1_H1_R1
