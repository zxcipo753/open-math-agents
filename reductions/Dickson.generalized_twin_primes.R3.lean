import FormalConjectures.Wikipedia.Dickson
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Fixed even gaps from two logarithmic correlations

At the shifted integer, use the divisor transform of the squared logarithm.
Its convolution identity separates a product of two prime-power weights
from the term supported on prime powers. The correction uses the split
(p, p^(k-1)) for each proper power p^k. It vanishes unless the first
factor is prime and the second is a power of that same prime.

The two open estimates use the same finite local factor for the gap.
The lower estimate only needs to hold on a cofinal set of scales.
-/

namespace OMA.R_Dickson_generalized_twin_primes_R3

open ArithmeticFunction Finset

noncomputable section

private def L (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => Real.log n * f n, by simp⟩

private theorem product_rule (f g : ArithmeticFunction ℝ) :
    L (f * g) = L f * g + f * L g := by
  ext n
  rw [ArithmeticFunction.add_apply, mul_apply, mul_apply, ← sum_add_distrib]
  change Real.log n * ((f * g) n) = _
  rw [mul_apply, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨he, hn⟩ := Nat.mem_divisorsAntidiagonal.mp ht
  have hne : t.1 * t.2 ≠ 0 := he.symm ▸ hn
  have ha : (t.1 : ℝ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hne
  have hb : (t.2 : ℝ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul hne
  change Real.log n * (f t.1 * g t.2) =
    Real.log t.1 * f t.1 * g t.2 + f t.1 * (Real.log t.2 * g t.2)
  rw [← he, Nat.cast_mul, Real.log_mul ha hb]
  ring

private theorem transform :
    L ArithmeticFunction.log * (moebius : ArithmeticFunction ℝ) =
      L vonMangoldt + vonMangoldt * vonMangoldt := by
  have hu : (zeta : ArithmeticFunction ℝ) * moebius = 1 := by
    rw [mul_comm, coe_moebius_mul_coe_zeta]
  have hz : L zeta = ArithmeticFunction.log := by
    ext n
    by_cases hn : n = 0
    · simp [hn]
    · simp [L, hn, ArithmeticFunction.zeta_apply, log_apply]
  rw [← vonMangoldt_mul_zeta, product_rule, hz, ← vonMangoldt_mul_zeta,
    add_mul, mul_assoc (L vonMangoldt), hu, mul_one,
    mul_assoc vonMangoldt (vonMangoldt * _), mul_assoc vonMangoldt, hu, mul_one]

private def secondWeight (n : ℕ) : ℝ :=
  ∑ t ∈ n.divisorsAntidiagonal, (Real.log t.1) ^ 2 * (moebius t.2 : ℝ)

theorem secondWeight_eq (n : ℕ) :
    secondWeight n = Real.log n * vonMangoldt n +
      ∑ t ∈ n.divisorsAntidiagonal, vonMangoldt t.1 * vonMangoldt t.2 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) transform
  change (L ArithmeticFunction.log * (moebius : ArithmeticFunction ℝ)) n =
    (L vonMangoldt + vonMangoldt * vonMangoldt) n at h
  rw [ArithmeticFunction.add_apply, mul_apply, mul_apply] at h
  simpa [secondWeight, L, log_apply, sq] using h

private def correction (n : ℕ) (t : ℕ × ℕ) : ℝ :=
  if t.1.Prime ∧ t.2.minFac = t.1 then Real.log n * vonMangoldt t.2 else 0

private def pairWeight (n : ℕ) : ℝ :=
  ∑ t ∈ n.divisorsAntidiagonal,
    (vonMangoldt t.1 * vonMangoldt t.2 + correction n t)

private theorem correction_nonneg {n : ℕ} (hn : 1 ≤ n) (t : ℕ × ℕ) :
    0 ≤ correction n t := by
  unfold correction
  split
  · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hn)) vonMangoldt_nonneg
  · exact le_rfl

theorem composite_bound {n : ℕ} (hn : 1 ≤ n) (hc : ¬ n.Prime) :
    secondWeight n ≤ pairWeight n := by
  rw [secondWeight_eq, pairWeight, sum_add_distrib, add_comm]
  apply add_le_add_right
  by_cases h : IsPrimePow n
  · obtain ⟨p, k, hp, hk, he⟩ := (isPrimePow_nat_iff _).mp h
    have hk2 : 2 ≤ k := by
      by_contra! hlt
      rw [show k = 1 by omega, pow_one] at he
      exact hc (he ▸ hp)
    have ht : (p, p ^ (k - 1)) ∈ n.divisorsAntidiagonal := by
      apply Nat.mem_divisorsAntidiagonal.mpr
      refine ⟨?_, by omega⟩
      change p * p ^ (k - 1) = n
      rw [← pow_succ', Nat.sub_add_cancel hk, he]
    have hfac : (p ^ (k - 1)).minFac = p := by
      rw [Nat.pow_minFac (by omega), hp.minFac_eq]
    have hval : vonMangoldt n = vonMangoldt (p ^ (k - 1)) := by
      rw [← he, vonMangoldt_apply_pow (by omega), vonMangoldt_apply_pow (by omega)]
    have hle := single_le_sum (f := correction n)
      (fun t _ => correction_nonneg hn t) ht
    rw [hval]
    simpa only [correction, if_pos (And.intro hp hfac)] using hle
  · rw [vonMangoldt_eq_zero_iff.mpr h, mul_zero]
    exact sum_nonneg fun t _ => correction_nonneg hn t

private def localFactor (m : ℕ) : ℝ :=
  ∏ q ∈ m.primeFactors with 2 < q, ((q : ℝ) - 1) / ((q : ℝ) - 2)

theorem localFactor_pos (m : ℕ) : 0 < localFactor m := by
  apply prod_pos
  intro q hq
  have h : (2 : ℝ) < q := by exact_mod_cast (mem_filter.mp hq).2
  exact div_pos (by linarith) (by linarith)

private def correlation (m X : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (Ioc X (2 * X)).filter Nat.Prime, Real.log p * w (p + 2 * m)

/-- A lower bound for the shifted squared-logarithm transform. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ B : ℕ, ∃ X : ℕ, B < X ∧
    let C := ∏ q ∈ m.primeFactors with 2 < q, ((q : ℝ) - 1) / ((q : ℝ) - 2)
    2 * C * X ≤ ∑ p ∈ (Ioc X (2 * X)).filter Nat.Prime, Real.log p *
      ∑ t ∈ (p + 2 * m).divisorsAntidiagonal, (Real.log t.1) ^ 2 * (moebius t.2 : ℝ)

/-- An upper bound for the ordered factor pairs, including the common-factor correction. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ A : ℕ, ∀ X : ℕ, A ≤ X →
    let C := ∏ q ∈ m.primeFactors with 2 < q, ((q : ℝ) - 1) / ((q : ℝ) - 2)
    (∑ p ∈ (Ioc X (2 * X)).filter Nat.Prime, Real.log p *
      ∑ t ∈ (p + 2 * m).divisorsAntidiagonal,
        (vonMangoldt t.1 * vonMangoldt t.2 +
          if t.1.Prime ∧ t.2.minFac = t.1 then
            Real.log (↑(p + 2 * m : ℕ) : ℝ) * vonMangoldt t.2 else 0)) ≤ (7 / 4 : ℝ) * C * X

theorem main : H1 → H2 → type_of% @Dickson.generalized_twin_primes := by
  intro lower upper m hm
  rw [Set.infinite_coe_iff, Set.infinite_iff_exists_gt]
  intro B
  obtain ⟨A, hA⟩ := upper m hm
  obtain ⟨X, hX, hlow⟩ := lower m hm (max A B)
  change 2 * localFactor m * X ≤ correlation m X secondWeight at hlow
  have hupp : correlation m X pairWeight ≤ (7 / 4 : ℝ) * localFactor m * X :=
    hA X (by omega)
  by_contra hnone
  have hle : correlation m X secondWeight ≤ correlation m X pairWeight := by
    apply sum_le_sum
    intro p hp
    obtain ⟨hr, hprime⟩ := mem_filter.mp hp
    have hXp := (mem_Ioc.mp hr).1
    have hcomp : ¬ (p + 2 * m).Prime :=
      fun h => hnone ⟨p, ⟨hprime, h⟩, by omega⟩
    exact mul_le_mul_of_nonneg_left (composite_bound (by omega) hcomp)
      (Real.log_nonneg (by exact_mod_cast hprime.one_le))
  have hprod : 0 < localFactor m * (X : ℝ) :=
    mul_pos (localFactor_pos m) (by exact_mod_cast (show 0 < X by omega))
  linarith only [hlow, hle, hupp, hprod]

end

end OMA.R_Dickson_generalized_twin_primes_R3
