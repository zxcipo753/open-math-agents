import OMAReductions.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R2
import Mathlib

/-!
# Counting semiprimes by a signed sum of floor differences

In the lower interval, a pair with smaller factor p and p³ ≥ x² has
log p ≥ (2/3) log x and log q ≥ log x. Weighting both factors by the
von Mangoldt function therefore allows us to include proper powers for
free. Expanding the second weight and counting multiples gives an exact
bilinear sum. Subtracting the interval length divided by p d separates
two one-dimensional sums from a signed remainder. Only an upper bound
on the aggregate remainder is needed, with no absolute values inside.
-/

namespace OMA.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R2_H3_R1

open Finset ArithmeticFunction

noncomputable section

private def coeff (d : ℕ) : ℝ := -(moebius d : ℝ) * Real.log d

private def band (x : ℕ) := (Ico 1 x).filter (fun p => x ^ 2 ≤ p ^ 3)

private def window (x p : ℕ) := Ioc (x * (x - 1) / p) ((x ^ 2 - 1) / p)

private def mass (x : ℕ) : ℝ :=
  ∑ p ∈ band x, vonMangoldt p * ∑ q ∈ window x p, vonMangoldt q

private def jump (x p d : ℕ) : ℝ :=
  ((((x ^ 2 - 1) / (p * d)) : ℕ) : ℝ) - (((x * (x - 1) / (p * d)) : ℕ) : ℝ)

private theorem initial_sum (y z : ℕ) (hy : y ≤ z) :
    ∑ q ∈ Ioc 0 y, vonMangoldt q =
      ∑ d ∈ Ioc 0 z, coeff d * ((y / d : ℕ) : ℝ) := by
  have expand (q : ℕ) (hq : q ∈ Ioc 0 y) :
      vonMangoldt q = ∑ d ∈ Ioc 0 z, if d ∣ q then coeff d else 0 := by
    obtain ⟨hq0, hqy⟩ := mem_Ioc.mp hq
    have hd : (Ioc 0 z).filter (fun d => d ∣ q) = q.divisors := by
      ext d
      simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2, hq0.ne'⟩, fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 hq0, (Nat.le_of_dvd hq0 h.1).trans (hqy.trans hy)⟩, h.1⟩⟩
    rw [← sum_filter, hd]
    simp only [coeff, neg_mul, sum_neg_distrib]
    have h : ∑ d ∈ q.divisors, (moebius d : ℝ) * Real.log d = -vonMangoldt q :=
      sum_moebius_mul_log_eq
    rw [h, neg_neg]
  rw [sum_congr rfl expand, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div, mul_comm]

private theorem row (x p : ℕ) (hx : 1 ≤ x) :
    ∑ q ∈ window x p, vonMangoldt q =
      ∑ d ∈ Ioc 0 (x ^ 2), coeff d * jump x p d := by
  have h : x * (x - 1) ≤ x ^ 2 - 1 := by
    rw [Nat.mul_sub, Nat.mul_one, pow_two]
    omega
  have hle : x * (x - 1) / p ≤ (x ^ 2 - 1) / p := Nat.div_le_div_right h
  have htop : (x ^ 2 - 1) / p ≤ x ^ 2 := (Nat.div_le_self _ _).trans (by omega)
  have split_at (a b : ℕ) (hab : a ≤ b) :
      (∑ q ∈ Ioc 0 a, vonMangoldt q) + ∑ q ∈ Ioc a b, vonMangoldt q =
        ∑ q ∈ Ioc 0 b, vonMangoldt q := by
    have hd : Disjoint (Ioc 0 a) (Ioc a b) := by
      rw [disjoint_left]
      simp only [mem_Ioc]
      omega
    have hu : Ioc 0 a ∪ Ioc a b = Ioc 0 b := by
      ext q
      simp only [mem_union, mem_Ioc]
      omega
    rw [← sum_union hd, hu]
  have he := split_at _ _ hle
  unfold window
  rw [eq_sub_of_add_eq' he, initial_sum _ _ htop, initial_sum _ _ (hle.trans htop), ← sum_sub_distrib]
  simp only [jump, mul_sub, Nat.div_div_eq_div_mul]

private def remainder (x : ℕ) : ℝ :=
  ∑ p ∈ band x, vonMangoldt p *
    ∑ d ∈ Ioc 0 (x ^ 2), coeff d * (jump x p d - ((x : ℝ) - 1) / (p * (d : ℝ)))

private theorem factor_mass (x : ℕ) (hx : 1 ≤ x) :
    mass x = remainder x + ((x : ℝ) - 1) *
      (∑ p ∈ band x, vonMangoldt p / (p : ℝ)) *
      (∑ d ∈ Ioc 0 (x ^ 2), coeff d / d) := by
  unfold mass remainder
  rw [mul_sum (s := band x), sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [row x p hx, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The harmonic mass of prime powers in the band from x^(2/3) to x. -/
def H1 : Prop :=
  ∀ x : ℕ, 2 ^ 46 < x →
    (∑ p ∈ (Ico 1 x).filter (fun p => x ^ 2 ≤ p ^ 3),
      vonMangoldt p / (p : ℝ)) ≤ 9 / 25 * Real.log x

/-- A one-sided estimate for a logarithmically weighted reciprocal sum. -/
def H2 : Prop :=
  ∀ x : ℕ, 2 ^ 46 < x →
    (∑ d ∈ Ioc 0 (x ^ 2), (-(moebius d : ℝ) * Real.log d) / d) ≤ 25 / 24

/-- Cancellation of the rounding errors, averaged over both factors. -/
def H3 : Prop :=
  ∀ x : ℕ, 2 ^ 46 < x →
    (∑ p ∈ (Ico 1 x).filter (fun p => x ^ 2 ≤ p ^ 3), vonMangoldt p *
      ∑ d ∈ Ioc 0 (x ^ 2), (-(moebius d : ℝ) * Real.log d) *
        (((((x ^ 2 - 1) / (p * d)) : ℕ) : ℝ) -
          (((x * (x - 1) / (p * d)) : ℕ) : ℝ) - ((x : ℝ) - 1) / (p * (d : ℝ)))) ≤
      (x : ℝ) * Real.log x / 16

theorem mass_upper (h1 : H1) (h2 : H2) (h3 : H3) (x : ℕ) (hx : 2 ^ 46 < x) :
    mass x ≤ 7 / 16 * x * Real.log x := by
  have hX : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hL := Real.log_nonneg hX
  have ha : (∑ p ∈ band x, vonMangoldt p / (p : ℝ)) ≤ 9 / 25 * Real.log x := h1 x hx
  have hb : (∑ d ∈ Ioc 0 (x ^ 2), coeff d / d) ≤ 25 / 24 := h2 x hx
  have hr : remainder x ≤ (x : ℝ) * Real.log x / 16 := h3 x hx
  have ha0 : 0 ≤ ∑ p ∈ band x, vonMangoldt p / (p : ℝ) :=
    sum_nonneg fun _ _ => div_nonneg vonMangoldt_nonneg (by positivity)
  rw [factor_mass x (by omega)]
  calc
    _ ≤ (x : ℝ) * Real.log x / 16 +
        ((x : ℝ) - 1) * (∑ p ∈ band x, vonMangoldt p / (p : ℝ)) * (25 / 24) :=
      add_le_add hr (mul_le_mul_of_nonneg_left hb (mul_nonneg (sub_nonneg.mpr hX) ha0))
    _ ≤ (x : ℝ) * Real.log x / 16 + x * (9 / 25 * Real.log x) * (25 / 24) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) ha ha0 (by positivity)) (by norm_num))
    _ = _ := by ring

private def smallPrimes (x : ℕ) := (range x).filter (fun p => p.Prime ∧ x ^ 2 ≤ p ^ 3)

private def pairs (x : ℕ) : ℕ :=
  ∑ p ∈ smallPrimes x, ((window x p).filter Nat.Prime).card

private theorem mass_lower (x : ℕ) (hx : 2 ≤ x) :
    (pairs x : ℝ) * (2 / 3 * Real.log x * Real.log x) ≤ mass x := by
  have hxpos : (0 : ℝ) < x := by positivity
  have hl : 0 ≤ Real.log x :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  have sub : smallPrimes x ⊆ band x := by
    intro p hp
    obtain ⟨hpx, hpr, hc⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hpr.pos, mem_range.mp hpx⟩, hc⟩
  unfold mass pairs
  rw [Nat.cast_sum, sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => mul_nonneg vonMangoldt_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hpx, hpr, hc⟩ := mem_filter.mp hp
  have hp0 := hpr.pos
  have hpx' := mem_range.mp hpx
  have hlog : 2 / 3 * Real.log x ≤ Real.log p := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (x : ℝ) ^ 2)
      (show (x : ℝ) ^ 2 ≤ (p : ℝ) ^ 3 by exact_mod_cast hc)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    linarith
  rw [← nsmul_eq_mul, ← sum_const, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset Nat.Prime (window x p))
    (fun _ _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg))
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hqmem, hqr⟩ := mem_filter.mp hq
  have hqlo := (mem_Ioc.mp hqmem).1
  have hqbig : x < q := lt_of_le_of_lt
    ((Nat.le_div_iff_mul_le hp0).mpr (Nat.mul_le_mul_left x (by omega))) hqlo
  rw [vonMangoldt_apply_prime hpr, vonMangoldt_apply_prime hqr]
  exact mul_le_mul hlog (Real.log_le_log hxpos (by exact_mod_cast hqbig.le)) hl
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p from hp0)))

theorem main : H1 → H2 → H3 → OMA.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R2.H3 := by
  intro h1 h2 h3 x hx
  have hx2 : 2 ≤ x := by omega
  have hlog := Real.log_pos (show (1 : ℝ) < x by exact_mod_cast (show 1 < x by omega))
  have hmass := (mass_lower x hx2).trans (mass_upper h1 h2 h3 x hx)
  rw [← mul_assoc, mul_le_mul_iff_left₀ hlog] at hmass
  have hscale : (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log x := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ Nat.log 2 x)
      (show (2 : ℝ) ^ Nat.log 2 x ≤ x by
        exact_mod_cast Nat.pow_log_le_self 2 (show x ≠ 0 by omega))
    rwa [Real.log_pow] at h
  have hbase : 7 / 16 * (Nat.log 2 x : ℝ) ≤ 2 / 3 * Real.log x := by
    have ht : (21 : ℝ) / 32 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (Nat.log 2 x))]
  have hcount : (pairs x : ℝ) * Nat.log 2 x ≤ x := by
    linarith only [hmass, mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg (α := ℝ) (pairs x))]
  change pairs x ≤ x / Nat.log 2 x
  exact (Nat.le_div_iff_mul_le (Nat.log_pos (by decide) hx2)).mpr (by exact_mod_cast hcount)

end

end OMA.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R2_H3_R1
