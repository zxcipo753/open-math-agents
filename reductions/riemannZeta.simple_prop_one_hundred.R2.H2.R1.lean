import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R2
import Mathlib

/-!
# A discrete Fourier criterion for simple zeros on the critical line

On the window (T,2T] count each ordinate with its full multiplicity. Summing
squared Fourier coefficients over differences of two indices in [0,K) gives
a nonnegative kernel on pairs of zeros. A repeated zero contributes at least
twice its weight after normalization. Each off-line zero has a second zero
at exactly the same ordinate by reflection, so it also contributes at least
twice its weight. This gives the lower bound K²(2N - Ns) without assuming
that all zeros lie on the line.

H1 controls the zero frequency by a coarse zero count. H2 concerns only
nonzero frequencies, sampled at multiples of 1/T with triangular weights.
The bandwidth multiplier may depend on the target precision but is fixed
before T tends to infinity.
-/

namespace OMA.R_riemannZeta_simple_prop_one_hundred_R2_H2_R1

open Finset Filter ZetaZeros
open scoped Classical ComplexConjugate
noncomputable section

private def powerSum {α : Type} (s : Finset α) (m x : α → ℝ) : ℝ :=
  (∑ a ∈ s, m a * Real.cos (x a)) ^ 2 + (∑ a ∈ s, m a * Real.sin (x a)) ^ 2

private lemma expand_power {α : Type} (s : Finset α) (m x : α → ℝ) :
    powerSum s m x =
      ∑ a ∈ s, ∑ b ∈ s, m a * m b * Real.cos (x a - x b) := by
  unfold powerSum
  rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [Real.cos_sub]
  ring

private def kernel (K : ℕ) (u : ℝ) : ℝ :=
  powerSum (range K) (fun _ => 1) (fun i => i * u)

private lemma kernel_nonneg (K : ℕ) (u : ℝ) : 0 ≤ kernel K u := by
  unfold kernel powerSum
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma kernel_zero (K : ℕ) : kernel K 0 = (K : ℝ)^2 := by
  simp [kernel, powerSum]

private def mode (Z : Finset ℂ) (m x : ℂ → ℝ) (i k : ℕ) : ℝ :=
  powerSum Z m (fun z => ((i : ℝ) - k) * x z)

private lemma duality (K : ℕ) (Z : Finset ℂ) (m x : ℂ → ℝ) :
    ∑ i ∈ range K, ∑ k ∈ range K, mode Z m x i k =
      ∑ z ∈ Z, ∑ w ∈ Z, m z * m w * kernel K (x z - x w) := by
  simp only [mode, kernel, expand_power, one_mul, mul_sum]
  rw [← sum_product', ← sum_product' (s := Z) (t := Z)]
  simp_rw [← sum_product' (s := Z) (t := Z), ← sum_product' (s := range K) (t := range K)]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  congr 2
  ring

private def weight (z : ℂ) : ℝ := analyticOrderNatAt riemannZeta z

private def phase (T : ℝ) (z : ℂ) : ℝ := 2 * Real.pi * z.im / T

private def good (z : ℂ) : Prop := z.re = 1/2 ∧ analyticOrderAt riemannZeta z = 1

private lemma reflect_zero {T : ℝ} {z : ℂ}
    (hz : z ∈ nontrivialZeros riemannZeta T (2*T)) :
    1 - conj z ∈ nontrivialZeros riemannZeta T (2*T) := by
  obtain ⟨hz, h0, h1, ha, hb⟩ := hz
  have hneg (n : ℕ) : conj z ≠ -(n : ℂ) := by
    intro he
    have hr := congrArg Complex.re he
    simp only [Complex.conj_re, Complex.neg_re, Complex.natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hne : conj z ≠ 1 := by
    intro he
    have hr := congrArg Complex.re he
    simp only [Complex.conj_re, Complex.one_re] at hr
    exact h1.ne hr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [riemannZeta_one_sub hneg hne, riemannZeta_conj, hz, map_zero, mul_zero]
  · simp [h1]
  · simp [h0]
  · simpa using ha
  · simpa using hb

private lemma weight_pos {T : ℝ} {z : ℂ}
    (hz : z ∈ nontrivialZeros riemannZeta T (2*T)) : 1 ≤ weight z := by
  have hz1 : z ≠ 1 := by
    intro h
    have := hz.2.2.1
    simp [h] at this
  let U : Set ℂ := {(1 : ℂ)}ᶜ
  have ha : AnalyticOnNhd ℂ riemannZeta U :=
    DifferentiableOn.analyticOnNhd
      (fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt)
      isOpen_compl_singleton
  have hc : IsPreconnected U :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by simp [Complex.rank_real_complex] : 1 < Module.rank ℝ ℂ) (1 : ℂ)).isPreconnected
  have h2 : (2 : ℂ) ∈ U := by norm_num [U]
  have hf : analyticOrderAt riemannZeta z ≠ ⊤ := by
    apply ha.analyticOrderAt_ne_top_of_isPreconnected hc h2 (show z ∈ U from hz1)
    rw [(ha 2 h2).analyticOrderAt_eq_zero.mpr (riemannZeta_ne_zero_of_one_le_re (by norm_num))]
    exact ENat.zero_ne_top
  have hp := (ha z hz1).analyticOrderAt_ne_zero.mpr hz.1
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hf
  unfold weight analyticOrderNatAt
  rw [← hn] at hp ⊢
  simp only [ne_eq, Nat.cast_eq_zero, ENat.toNat_natCast] at hp ⊢
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp

private lemma row_bound (K : ℕ) (T : ℝ) (Z : Finset ℂ)
    (hZ : (Z : Set ℂ) = nontrivialZeros riemannZeta T (2*T)) (z : ℂ) (hz : z ∈ Z) :
    (K : ℝ)^2 * (2 * weight z - if good z then 1 else 0) ≤
      ∑ w ∈ Z, weight z * weight w * kernel K (phase T z - phase T w) := by
  have hz' : z ∈ nontrivialZeros riemannZeta T (2*T) := by rwa [← hZ]
  let f := fun w => weight z * weight w * kernel K (phase T z - phase T w)
  have hf (w : ℂ) : 0 ≤ f w := by
    unfold f weight
    exact mul_nonneg (by positivity) (kernel_nonneg _ _)
  have hd : f z = weight z ^ 2 * (K : ℝ)^2 := by
    simp [f, kernel_zero, sq]
  change _ ≤ ∑ w ∈ Z, f w
  rw [← sum_erase_add _ _ hz, hd]
  have hrem : 0 ≤ ∑ w ∈ Z.erase z, f w := sum_nonneg fun w _ => hf w
  have hm := weight_pos hz'
  split_ifs with hg
  · apply le_trans _ (le_add_of_nonneg_left hrem)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (weight z - 1)]) (sq_nonneg _)
  by_cases hline : z.re = 1/2
  · have hne : analyticOrderNatAt riemannZeta z ≠ 1 := by
      intro he
      apply hg
      refine ⟨hline, ?_⟩
      unfold analyticOrderNatAt at he
      cases h : analyticOrderAt riemannZeta z with
      | top => simp [h] at he
      | coe n =>
        simp only [h, ENat.toNat_natCast] at he
        simp [he]
    have hm' : 1 ≤ analyticOrderNatAt riemannZeta z := by
      unfold weight at hm
      exact_mod_cast hm
    have htwo : 2 ≤ weight z := by
      unfold weight
      exact_mod_cast (show 2 ≤ analyticOrderNatAt riemannZeta z by omega)
    apply le_trans _ (le_add_of_nonneg_left hrem)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  · have hr := reflect_zero hz'
    have hne : 1 - conj z ≠ z := by
      intro he
      have h := congrArg Complex.re he
      simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at h
      exact hline (by linarith)
    have hw : 1 - conj z ∈ Z.erase z := mem_erase.mpr ⟨hne, by rwa [← hZ] at hr⟩
    have hlow := single_le_sum (f := f) (fun w _ => hf w) hw
    have hx : phase T (1 - conj z) = phase T z := by simp [phase]
    dsimp only [f] at hlow
    rw [hx, sub_self, kernel_zero] at hlow
    apply le_trans _ (add_le_add_left hlow _)
    rw [← add_mul, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith [weight_pos hr, mul_nonneg (show 0 ≤ weight z by linarith)
      (sub_nonneg.mpr (weight_pos hr))]

private lemma spectral_lower (K : ℕ) (T : ℝ) (Z : Finset ℂ)
    (hZ : (Z : Set ℂ) = nontrivialZeros riemannZeta T (2*T)) :
    (K : ℝ)^2 * (2 * (N riemannZeta T (2*T) : ℝ) - Ns riemannZeta T (2*T)) ≤
      ∑ i ∈ range K, ∑ k ∈ range K, mode Z weight (phase T) i k := by
  rw [duality]
  have hn : (N riemannZeta T (2*T) : ℝ) = ∑ z ∈ Z, weight z := by
    unfold N Complex.zeroCountOn weight
    rw [← hZ, finsum_mem_coe_finset, Nat.cast_sum]
  have hs : Ns riemannZeta T (2*T) = (Z.filter good).card := by
    unfold Ns
    rw [← hZ, ← Set.ncard_coe_finset, coe_filter]
    rfl
  rw [hn, hs, ← sum_boole, mul_sum, ← sum_sub_distrib, mul_sum]
  exact sum_le_sum (row_bound K T Z hZ)

private lemma split_modes (K : ℕ) (T : ℝ) (Z : Finset ℂ)
    (hZ : (Z : Set ℂ) = nontrivialZeros riemannZeta T (2*T)) :
    ∑ i ∈ range K, ∑ k ∈ range K, mode Z weight (phase T) i k =
      (∑ i ∈ range K, ∑ k ∈ (range K).erase i, mode Z weight (phase T) i k) +
        K * (N riemannZeta T (2*T) : ℝ)^2 := by
  have hn : (N riemannZeta T (2*T) : ℝ) = ∑ z ∈ Z, weight z := by
    unfold N Complex.zeroCountOn weight
    rw [← hZ, finsum_mem_coe_finset, Nat.cast_sum]
  have diag (i : ℕ) : mode Z weight (phase T) i i = (N riemannZeta T (2*T) : ℝ)^2 := by
    simp [mode, powerSum, hn]
  rw [show (K : ℝ) * (N riemannZeta T (2*T) : ℝ)^2 =
      ∑ _i ∈ range K, (N riemannZeta T (2*T) : ℝ)^2 by simp, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← diag i, sum_erase_add _ _ hi]

private lemma balance {j n s K : ℕ} {E : ℝ} (hj : 1 ≤ j) (hk : 0 < K)
    (hsize : 2*j*n ≤ K)
    (hl : (K : ℝ)^2 * (2 * (n : ℝ) - s) ≤ E + K * (n : ℝ)^2)
    (hu : 2 * (j : ℝ) * E ≤ (2 * (j : ℝ) + 1) * (K : ℝ)^2 * n) :
    (j - 1)*n ≤ j*s := by
  have hsize' : 2 * (j : ℝ) * n ≤ K := by exact_mod_cast hsize
  have hzero := mul_le_mul_of_nonneg_right hsize' (show 0 ≤ (K : ℝ) * n by positivity)
  have htotal := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * (j : ℝ) by positivity)
  have h : ((j : ℝ) - 1) * n ≤ (j : ℝ) * s := by
    apply le_of_mul_le_mul_left _ (show 0 < (K : ℝ)^2 by positivity)
    linarith only [hzero, htotal, hu]
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hj] at h
  exact_mod_cast h

/-- An eventual upper bound for the number of zeros with multiplicity. -/
def H1 : Prop :=
  ∀ᶠ T : ℝ in atTop, N riemannZeta T (2*T) ≤ ⌈T * Real.log T⌉₊ + 1

/-- A mean square bound for nonzero Fourier modes of the ordinate measure.
A difference of size d occurs K - d times in each orientation. -/
def H2 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ A : ℕ, 2*j ≤ A ∧ ∀ᶠ T : ℝ in atTop,
    ∀ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros riemannZeta T (2*T) →
    let K := A * (⌈T * Real.log T⌉₊ + 1)
    let m := fun z => (analyticOrderNatAt riemannZeta z : ℝ)
    let x := fun z : ℂ => 2 * Real.pi * z.im / T
    2 * (j : ℝ) * (∑ i ∈ range K, ∑ k ∈ (range K).erase i,
      ((∑ z ∈ Z, m z * Real.cos (((i : ℝ) - k) * x z))^2 +
       (∑ z ∈ Z, m z * Real.sin (((i : ℝ) - k) * x z))^2)) ≤
      (2 * (j : ℝ) + 1) * (K : ℝ)^2 * N riemannZeta T (2*T)

theorem main : H1 → H2 → OMA.R_riemannZeta_simple_prop_one_hundred_R2.H2 := by
  intro count modes j hj
  obtain ⟨A, ha, bound⟩ := modes j hj
  unfold H1 at count
  apply eventually_atTop.1
  filter_upwards [count, bound, eventually_gt_atTop (0 : ℝ)] with T hcount hbound hT
  have hfin : (nontrivialZeros riemannZeta T (2*T)).Finite := by
    apply (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 + 2*T)).finite_riemannZeta_zeros.subset
    rintro z ⟨hz, h0, h1, hlo, hhi⟩
    refine ⟨?_, hz⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hn := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos h0, abs_of_pos (hT.trans hlo)] at hn
    linarith
  let Z := hfin.toFinset
  have hZ : (Z : Set ℂ) = nontrivialZeros riemannZeta T (2*T) := hfin.coe_toFinset
  let K := A * (⌈T * Real.log T⌉₊ + 1)
  have hK : 0 < K := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have low := spectral_lower K T Z hZ
  rw [split_modes K T Z hZ] at low
  exact balance hj hK (Nat.mul_le_mul ha hcount) low (hbound Z hZ)

end
end OMA.R_riemannZeta_simple_prop_one_hundred_R2_H2_R1
