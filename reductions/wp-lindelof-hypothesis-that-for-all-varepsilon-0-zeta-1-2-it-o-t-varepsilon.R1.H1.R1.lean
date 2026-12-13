import OMAReductions.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R1

/-!
# A square test on the distinct nontrivial zeros

Use the reciprocal coordinate w = i / (s - 1/2). A zero at the center
has coordinate zero and contributes nothing. H1 is the inverse-square
summability estimate. H2 tests the real part of the sum of squares of
real-coefficient polynomials with zero constant term. Writing these as
F(z) + conj(F(conj z)) lets the interpolating polynomial F have complex
coefficients. Each zero is counted once.

For a nonreal coordinate a, annihilate all other coordinates of modulus
at least ‖a‖ and their reflections, keeping a itself. Multiplication by
(z/a)^n then removes every smaller coordinate in the limit. The surviving
test values are i and -i, so their squares violate H2. The linear factor
in F gives a summable majorant independent of n.
-/

namespace OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R1_H1_R1

open Complex Filter Polynomial
open scoped Topology ComplexConjugate

private abbrev Zeros := {s : ℂ // riemannZeta s = 0 ∧
  (¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) ∧ s ≠ 1}

private noncomputable def coord (s : Zeros) : ℂ := I * (s.val - 1 / 2)⁻¹

private lemma isolate (S : Finset ℂ) (a : ℂ) (ha : a ≠ 0) :
    ∃ B : ℂ[X], a * B.eval a = I ∧ ∀ z ∈ S, z ≠ a → B.eval z = 0 := by
  classical
  let Q : ℂ[X] := ∏ b ∈ S.erase a, (X - C b)
  have hQ : Q.eval a ≠ 0 := by
    simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun b hb =>
      sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm
  refine ⟨Q * C (I / (a * Q.eval a)), ?_, ?_⟩
  · rw [eval_mul, eval_C, ← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero ha hQ)]
  · intro z hz hne
    have h : Q.eval z = 0 := by
      simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hz⟩) (sub_self z)
    rw [eval_mul, h, zero_mul]

private noncomputable def test (a : ℂ) (B : ℂ[X]) (n : ℕ) : ℂ[X] :=
  B * (X * C a⁻¹) ^ n

private lemma test_eval (a : ℂ) (B : ℂ[X]) (n : ℕ) (z : ℂ) :
    z * (test a B n).eval z = z * B.eval z * (z / a) ^ n := by
  simp only [test, eval_mul, eval_pow, eval_X, eval_C, div_eq_mul_inv, mul_assoc]

private lemma concentrate (a : ℂ) (ha : a ≠ 0) (B : ℂ[X]) (hB : a * B.eval a = I)
    (z : ℂ) (hz : ¬ ‖z‖ < ‖a‖ → z ≠ a → B.eval z = 0) :
    Tendsto (fun n => z * (test a B n).eval z) atTop (𝓝 (if z = a then I else 0)) := by
  simp_rw [test_eval]
  by_cases e : z = a
  · subst z
    simp [div_self ha, hB]
  rw [if_neg e]
  by_cases h : ‖z‖ < ‖a‖
  · have hlt : ‖z / a‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.mpr ha)]
      exact h
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).const_mul (z * B.eval z)
  · simp [hz h e]

private lemma test_bound (a : ℂ) (ha : a ≠ 0) (B : ℂ[X]) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ z ∈ Metric.closedBall (0 : ℂ) ‖a‖, ‖B.eval z‖ ≤ M)
    (z : ℂ) (hz : ¬ ‖z‖ < ‖a‖ → z ≠ a → B.eval z = 0) (n : ℕ) :
    ‖z * (test a B n).eval z‖ ≤ ‖z‖ * M := by
  rw [test_eval]
  by_cases h : ‖z‖ ≤ ‖a‖
  · have hle : ‖z / a‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.mpr ha)]
      exact h
    rw [norm_mul, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hle)).trans
      (mul_le_mul_of_nonneg_left (hb z (by simpa [Metric.mem_closedBall] using h)) (norm_nonneg _))
  · have e : z ≠ a := fun e => h (le_of_eq (congrArg norm e))
    rw [hz (fun t => h t.le) e, mul_zero, zero_mul, norm_zero]
    positivity

def H1 : Prop := Summable fun s : Zeros => ‖coord s‖ ^ 2

def H2 : Prop :=
  ∀ P : ℂ[X], 0 ≤ ∑' s : Zeros,
    ((coord s * P.eval (coord s) + conj (conj (coord s) * P.eval (conj (coord s)))) ^ 2).re

theorem main : H1 → H2 → OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R1.H1 := by
  intro hs hp s hz ht h1
  have real_coord (s₀ : Zeros) :
      conj (coord s₀) = coord s₀ := by
    classical
    let a := coord s₀
    by_contra hne
    change conj a ≠ a at hne
    have ha : a ≠ 0 := by
      intro h
      apply hne
      rw [h, map_zero]
    have small : ∀ᶠ s : Zeros in cofinite, ‖coord s‖ < ‖a‖ := by
      have hsum : Summable (fun s : Zeros => ‖coord s‖ ^ 2) := hs
      filter_upwards [hsum.tendsto_cofinite_zero.eventually
        (gt_mem_nhds (show 0 < ‖a‖ ^ 2 by positivity))] with s h
      change ‖coord s‖ ^ 2 < ‖a‖ ^ 2 at h
      nlinarith [norm_nonneg a, norm_nonneg (coord s)]
    let T := (eventually_cofinite.mp small).toFinset
    obtain ⟨B, hB, vanish⟩ := isolate (T.image coord ∪ T.image (fun s => conj (coord s))) a ha
    have left (s : Zeros) (h : ¬ ‖coord s‖ < ‖a‖) (e : coord s ≠ a) : B.eval (coord s) = 0 :=
      vanish _ (Finset.mem_union_left _ (Finset.mem_image_of_mem coord
        (show s ∈ T by simpa [T] using h))) e
    have right (s : Zeros) (h : ¬ ‖conj (coord s)‖ < ‖a‖) (e : conj (coord s) ≠ a) :
        B.eval (conj (coord s)) = 0 := by
      rw [norm_conj] at h
      exact vanish _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun t => conj (coord t))
        (show s ∈ T by simpa [T] using h))) e
    obtain ⟨M, hb⟩ := (isCompact_closedBall (0 : ℂ) ‖a‖).exists_bound_of_continuousOn
      B.continuous.continuousOn
    have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 (by simp))
    let F (n : ℕ) (z : ℂ) := z * (test a B n).eval z
    let L (z : ℂ) := if z = a then I else 0
    let f (n : ℕ) (s : Zeros) := -((F n (coord s) + conj (F n (conj (coord s)))) ^ 2).re
    let g (s : Zeros) := -((L (coord s) + conj (L (conj (coord s)))) ^ 2).re
    have pointwise (s : Zeros) : Tendsto (fun n => f n s) atTop (𝓝 (g s)) := by
      have h₁ := concentrate a ha B hB _ (left s)
      have h₂ := concentrate a ha B hB _ (right s)
      exact (continuous_re.continuousAt.tendsto.comp
        ((h₁.add (continuous_conj.continuousAt.tendsto.comp h₂)).pow 2)).neg
    let bound (s : Zeros) := (2 * M) ^ 2 * ‖coord s‖ ^ 2
    have hbound : Summable bound := Summable.mul_left _ hs
    have major (n : ℕ) (s : Zeros) : ‖f n s‖ ≤ bound s := by
      have hl := test_bound a ha B M hM hb _ (left s) n
      have hr := test_bound a ha B M hM hb _ (right s) n
      rw [norm_conj] at hr
      have hu : ‖F n (coord s) + conj (F n (conj (coord s)))‖ ≤ 2 * M * ‖coord s‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_conj]
        exact (add_le_add hl hr).trans (by ring_nf; exact le_rfl)
      dsimp only [f, bound]
      rw [norm_neg, Real.norm_eq_abs, ← mul_pow]
      refine (abs_re_le_norm _).trans ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hu 2
    have hg : Summable g := hbound.of_norm_bounded fun s =>
      le_of_tendsto (pointwise s).norm (Eventually.of_forall fun n => major n s)
    have limit : Tendsto (fun n => ∑' s, f n s) atTop (𝓝 (∑' s, g s)) :=
      tendsto_tsum_of_dominated_convergence hbound pointwise (Eventually.of_forall major)
    have nonpos : ∑' s, g s ≤ 0 := by
      apply le_of_tendsto limit
      refine Eventually.of_forall fun n => ?_
      dsimp only [f, F]
      rw [tsum_neg]
      exact neg_nonpos.mpr (hp (test a B n))
    have nonneg (s : Zeros) : 0 ≤ g s := by
      dsimp only [g, L]
      split_ifs <;> norm_num [Complex.I_sq]
    have pos : 0 < g s₀ := by
      change 0 < -((L a + conj (L (conj a))) ^ 2).re
      norm_num [L, hne, Complex.I_sq]
    exact (not_lt_of_ge nonpos) (hg.tsum_pos nonneg s₀ pos)
  have h := Complex.conj_eq_iff_im.mp (real_coord ⟨s, hz, ht, h1⟩)
  change (I * (s - 1 / 2)⁻¹).im = 0 at h
  rw [Complex.I_mul_im, Complex.inv_re, div_eq_zero_iff] at h
  rcases h with h | h
  · exact sub_eq_zero.mp (show s.re - 1 / 2 = 0 by simpa using h)
  · rw [sub_eq_zero.mp (Complex.normSq_eq_zero.mp h)]
    simp

end OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R1_H1_R1

