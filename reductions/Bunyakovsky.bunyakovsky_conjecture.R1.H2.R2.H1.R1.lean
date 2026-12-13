import OMAReductions.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2

/-!
# Divisor and bilinear estimates for quadratic values

On a block of length t³ keep the squarefree values. Truncating the inverse
of the constant arithmetic function at t produces a divisor weight D.
It agrees with the convolution unit up to t. Thus the error in replacing
the unit by D, convolved with the part of Λ above t, involves only
factorizations with both factors above t.

The first estimate uses divisors of size at most t². The second asks for
one-sided cancellation along a subsequence in the remaining bilinear sum.
Both estimates are open. The exact identity and the removal of higher
prime powers are unconditional.
-/

namespace OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2_H1_R1

open Polynomial Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Restrict an arithmetic function to indices at most t. -/
private noncomputable def cut (t : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ t then f n else 0, by simp⟩

/-- Sum of the truncated inverse over divisors. -/
private noncomputable def weight (t : ℕ) : ArithmeticFunction ℝ :=
  (zeta : ArithmeticFunction ℝ) * cut t (μ : ArithmeticFunction ℝ)

/-- The two terms with short convolution coefficients. -/
private noncomputable def shortSum (t : ℕ) : ArithmeticFunction ℝ :=
  cut t (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log -
    (cut t (μ : ArithmeticFunction ℝ) * cut t Λ) * (zeta : ArithmeticFunction ℝ)

/-- The part with two factors larger than t. -/
private noncomputable def bilinear (t m : ℕ) : ℝ :=
  ∑ ab ∈ m.divisorsAntidiagonal.filter (fun ab => t < ab.1 ∧ t < ab.2),
    weight t ab.1 * Λ ab.2

/-- Absolute value at a natural argument. -/
private def value (g : ℤ[X]) (n : ℕ) := (g.eval (n : ℤ)).natAbs

/-- Squarefree values on the interval from t³ to 2t³, indexed by their arguments. -/
private noncomputable def block (g : ℤ[X]) (t : ℕ) : Finset ℕ := by
  classical
  exact (Ioc (t ^ 3) (2 * t ^ 3)).filter fun n => Squarefree (value g n)

/-- A positive mean for the two short divisor sums combined. -/
def H1 : Prop :=
  ∀ g : ℤ[X], g.natDegree = 2 → Irreducible g → 0 < g.coeff 2 →
    g.coeff 2 < g.coeff 1 → g.coeff 1 < g.coeff 0 → ¬ (2 : ℤ) ∣ g.coeff 0 →
    let v (n : ℕ) := (g.eval (n : ℤ)).natAbs
    let trunc (t : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
      ⟨fun n => if n ≤ t then f n else 0, by simp⟩
    let u (t : ℕ) := trunc t (μ : ArithmeticFunction ℝ)
    ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      c * (t : ℝ) ^ 3 ≤
        ∑ n ∈ (Ioc (t ^ 3) (2 * t ^ 3)).filter (fun n => Squarefree (v n)),
          (u t * ArithmeticFunction.log -
            (u t * trunc t Λ) * (zeta : ArithmeticFunction ℝ)) (v n)

/-- A nonpositive lower limit for the normalized bilinear sum. -/
def H2 : Prop :=
  ∀ g : ℤ[X], g.natDegree = 2 → Irreducible g → 0 < g.coeff 2 →
    g.coeff 2 < g.coeff 1 → g.coeff 1 < g.coeff 0 → ¬ (2 : ℤ) ∣ g.coeff 0 →
    let v (n : ℕ) := (g.eval (n : ℤ)).natAbs
    let u (t : ℕ) : ArithmeticFunction ℝ :=
      ⟨fun n => if n ≤ t then (μ : ArithmeticFunction ℝ) n else 0, by simp⟩
    ∀ ε : ℝ, 0 < ε → ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧
      (∑ n ∈ (Ioc (t ^ 3) (2 * t ^ 3)).filter (fun n => Squarefree (v n)),
        ∑ ab ∈ (v n).divisorsAntidiagonal.filter (fun ab => t < ab.1 ∧ t < ab.2),
          ((zeta : ArithmeticFunction ℝ) * u t) ab.1 * Λ ab.2) < ε * (t : ℝ) ^ 3

/-- The coefficient of the second divisor sum vanishes beyond t². -/
theorem short_support {t d : ℕ} (hd : t ^ 2 < d) :
    (cut t (μ : ArithmeticFunction ℝ) * cut t Λ) d = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun ⟨a,b⟩ hab => ?_
  have he : a * b = d := (Nat.mem_divisorsAntidiagonal.mp hab).1
  by_cases ha : a ≤ t
  · have hb : ¬ b ≤ t := by
      intro hb
      exact hd.not_ge (by rw [← he, pow_two]; exact Nat.mul_le_mul ha hb)
    exact mul_eq_zero_of_right _ (if_neg hb)
  · exact mul_eq_zero_of_left (if_neg ha) _

private theorem weight_small {a t : ℕ} (ha : a ≤ t) :
    weight t a = (1 : ArithmeticFunction ℝ) a := by
  have h : (zeta : ArithmeticFunction ℝ) * (μ : ArithmeticFunction ℝ) = 1 := by
    rw [mul_comm, coe_moebius_mul_coe_zeta]
  unfold weight
  rw [← h, coe_zeta_mul_apply, coe_zeta_mul_apply]
  refine sum_congr rfl fun d hd => ?_
  exact if_pos ((Nat.divisor_le hd).trans ha)

private theorem bilinear_eq (t m : ℕ) (ht : 1 ≤ t) :
    bilinear t m = ((weight t - 1) * (Λ - cut t Λ)) m := by
  rw [bilinear, sum_filter, ArithmeticFunction.mul_apply]
  refine sum_congr rfl fun ⟨a,b⟩ _ => ?_
  change (if t < a ∧ t < b then weight t a * Λ b else 0) =
    (weight t a - (1 : ArithmeticFunction ℝ) a) *
      (Λ b - if b ≤ t then Λ b else 0)
  by_cases ha : a ≤ t
  · simp [weight_small ha, not_lt.mpr ha]
  have hne : a ≠ 1 := by omega
  by_cases hb : b ≤ t
  · simp [hb, not_lt.mpr hb]
  · simp [lt_of_not_ge ha, lt_of_not_ge hb, hb, one_apply_ne hne]

/-- Exact decomposition of the part of Λ above the cutoff. -/
theorem detect (t m : ℕ) (ht : 1 ≤ t) :
    shortSum t m - bilinear t m = Λ m - cut t Λ m := by
  have hs : shortSum t = weight t * (Λ - cut t Λ) := by
    unfold shortSum weight
    rw [← zeta_mul_vonMangoldt]
    ring
  rw [hs, bilinear_eq t m ht, sub_mul, one_mul]
  change _ - (_ - (Λ m - cut t Λ m)) = _
  ring

private theorem prime_of_detect {t m : ℕ} (ht : 1 ≤ t) (hm : Squarefree m)
    (hne : shortSum t m - bilinear t m ≠ 0) : m.Prime := by
  rw [detect t m ht] at hne
  have hv : Λ m ≠ 0 := by
    intro hz
    apply hne
    change Λ m - (if m ≤ t then Λ m else 0) = 0
    simp [hz]
  obtain ⟨p, k, hp, hk, rfl⟩ := vonMangoldt_ne_zero_iff.mp hv
  have hp' := Nat.prime_iff.mpr hp
  by_cases hk1 : k = 1
  · simpa [hk1] using hp'
  exact False.elim (Nat.squarefree_iff_prime_squarefree.mp hm p hp'
    (by rw [← pow_two]; exact pow_dvd_pow p (by omega)))

theorem main : H1 → H2 → OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2.H1 := by
  intro hsmall hbil g hd hi ha hb hc ho
  obtain ⟨c, hpos, T, hT⟩ := hsmall g hd hi ha hb hc ho
  obtain ⟨t, ht, hlt⟩ := hbil g hd hi ha hb hc ho c hpos (max T 1)
  obtain ⟨hTt, ht1⟩ := max_le_iff.mp ht
  have hsum := sub_pos.mpr (hlt.trans_le (hT t hTt))
  change 0 < (∑ n ∈ block g t, shortSum t (value g n)) -
    (∑ n ∈ block g t, bilinear t (value g n)) at hsum
  rw [← sum_sub_distrib] at hsum
  obtain ⟨n, hn, hne⟩ := exists_ne_zero_of_sum_ne_zero hsum.ne'
  exact ⟨n, prime_of_detect ht1 (mem_filter.mp hn).2 hne⟩

end OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2_H1_R1
