import OMAReductions.R_OeisA238281_conjecture_1_R1_H2_R1
import Mathlib

/-!
Count congruent prime counts by finite Fourier inversion. The zero mode
alone falls just short of the required count. The second moment of jumps
controls both first harmonics. The remaining input is a one-sided estimate
on the aggregate of the higher frequencies.
-/

open Finset
open private blockCount modulus cutoff from OMAReductions.R_OeisA238281_conjecture_1_R1_H2_R1

namespace OMA.R_OeisA238281_conjecture_1_R1_H2_R1_H1_R1

private def jump (n k : ℕ) := Nat.dist (blockCount n k) (blockCount n (k+1))

private noncomputable def wave (s d j : ℕ) : ℝ :=
  Real.cos (j * (d * (2 * Real.pi) / (2 * (s : ℝ))))

private lemma orthogonal (s d : ℕ) (hs : 0 < s) :
    ∑ j ∈ range (2*s), wave s d j = if 2*s ∣ d then ((2*s : ℕ) : ℝ) else 0 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / ((2*s : ℕ) : ℂ))
  have hz : IsPrimitiveRoot z (2*s) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hgeom : ∑ j ∈ range (2*s), (z^d)^j =
      if 2*s ∣ d then ((2*s : ℕ) : ℂ) else 0 := by
    split_ifs with h
    · rw [(hz.pow_eq_one_iff_dvd d).mpr h]
      simp
    · have hne : z^d - 1 ≠ 0 := sub_ne_zero.mpr (mt (hz.pow_eq_one_iff_dvd d).mp h)
      apply mul_right_cancel₀ hne
      rw [geom_sum_mul, ← pow_mul, mul_comm d, pow_mul, hz.pow_eq_one, one_pow, sub_self,
        zero_mul]
  have hre := congrArg Complex.re hgeom
  rw [Complex.re_sum, apply_ite Complex.re, Complex.natCast_re, Complex.zero_re] at hre
  refine Eq.trans (sum_congr rfl ?_) hre
  intro j _
  unfold wave
  dsimp only [z]
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_ofReal_mul_I_re]
  push_cast
  congr 2
  ring

private lemma modes (s d : ℕ) (hs : 2 ≤ s) :
    (if 2*s ∣ d then ((2*s : ℕ) : ℝ) else 0) =
      1 + 2 * wave s d 1 + ∑ j ∈ Ico 2 (2*s-1), wave s d j := by
  have hlast : wave s d (2*s-1) = wave s d 1 := by
    unfold wave
    rw [Nat.cast_sub (by omega : 1 ≤ 2*s)]
    push_cast
    rw [one_mul, show (2*(s:ℝ)-1)*(d*(2*Real.pi)/(2*s)) =
      d*(2*Real.pi) - d*(2*Real.pi)/(2*s) by
        have : (s:ℝ) ≠ 0 := by positivity
        field_simp]
    exact Real.cos_nat_mul_two_pi_sub _ d
  rw [← orthogonal s d (by omega), ← sum_range_add_sum_Ico _ (by omega : 2 ≤ 2*s)]
  have htail : ∑ j ∈ Ico 2 (2*s), wave s d j =
      (∑ j ∈ Ico 2 (2*s-1), wave s d j) + wave s d 1 := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ 2*s), hlast] using
      sum_Ico_succ_top (by omega : 2 ≤ 2*s-1) (wave s d)
  rw [htail, sum_range_succ, sum_range_one, show wave s d 0 = 1 by simp [wave]]
  ring

private lemma first_loss (s d : ℕ) (hs : 2 ≤ s) :
    (s : ℝ)^2 * (1 - wave s d 1) ≤ 5 * (d : ℝ)^2 := by
  have hp : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  unfold wave
  rw [Nat.cast_one, one_mul]
  have hs0 : (s:ℝ) ≠ 0 := by positivity
  calc
    _ ≤ (s : ℝ)^2 * ((d * (2 * Real.pi) / (2*s))^2 / 2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      linarith only [Real.one_sub_sq_div_two_le_cos (x := d * (2 * Real.pi) / (2*s))]
    _ = (Real.pi ^ 2 / 2) * (d:ℝ)^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

private lemma match_iff (n k : ℕ) :
    blockCount n k ≡ blockCount n (k+1) [MOD modulus n] ↔ 2*n.sqrt ∣ jump n k := by
  unfold modulus jump
  rcases le_total (blockCount n k) (blockCount n (k+1)) with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, Nat.ModEq.comm, Nat.modEq_iff_dvd' h]

private lemma inversion (n : ℕ) (hs : 2 ≤ n.sqrt) :
    ((2*n.sqrt : ℕ) : ℝ) * (((Ico 1 n).filter fun k =>
      blockCount n k ≡ blockCount n (k+1) [MOD modulus n]).card : ℝ) =
    ((Ico 1 n).card : ℝ) + 2 * (∑ k ∈ Ico 1 n, wave n.sqrt (jump n k) 1) +
      ∑ k ∈ Ico 1 n, ∑ j ∈ Ico 2 (2*n.sqrt-1), wave n.sqrt (jump n k) j := by
  rw [← sum_boole, mul_sum, mul_sum]
  conv_rhs =>
    lhs
    lhs
    rw [show ((Ico 1 n).card : ℝ) = ∑ _k ∈ Ico 1 n, (1 : ℝ) by simp]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← modes _ _ hs]
  simp only [match_iff, mul_ite, mul_one, mul_zero]

/-- A mean square bound for the variation between consecutive blocks. -/
def H1 : Prop :=
  ∀ n : ℕ, 5000 < n →
    8 * (∑ k ∈ Ico 1 n, (jump n k : ℝ)^2) ≤ (n : ℝ) * (n.sqrt : ℝ)^2

/-- One-sided cancellation away from the constant and first harmonics.
The estimate is on the sum over frequencies, with no absolute values. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n →
    -(n : ℝ) / 2 ≤ ∑ k ∈ Ico 1 n, ∑ j ∈ Ico 2 (2*n.sqrt-1), wave n.sqrt (jump n k) j

theorem main : H1 → H2 → OMA.R_OeisA238281_conjecture_1_R1_H2_R1.H1 := by
  intro h₁ h₂ n hn
  have hs : 2 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hc : ((Ico 1 n).card : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.card_Ico, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hsum := sum_le_sum (s := Ico 1 n) (fun k _ => first_loss n.sqrt (jump n k) hs)
  rw [← mul_sum, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hc] at hsum
  have hlow : (3 : ℝ) * n / 8 - 1 ≤ ∑ k ∈ Ico 1 n, wave n.sqrt (jump n k) 1 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n.sqrt : ℝ)^2)
    linarith only [hsum, h₁ n hn]
  have hcap : 2*n.sqrt * cutoff n ≤ n := by
    unfold cutoff
    have h := Nat.mul_le_mul_left n.sqrt (Nat.div_mul_le_self n.sqrt 2)
    nlinarith [Nat.sqrt_le n]
  by_contra! hbad
  have hm := Nat.mul_le_mul_left (2*n.sqrt) hbad
  have hreal := (Nat.cast_le (α := ℝ)).mpr (hm.trans hcap)
  rw [Nat.cast_mul, inversion n hs, hc] at hreal
  linarith only [hreal, hlow, h₂ n hn, show (5000 : ℝ) < n by exact_mod_cast hn]

end OMA.R_OeisA238281_conjecture_1_R1_H2_R1_H1_R1
