import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R4

/-!
For a prime p, weight the sample at 1 + 1/p by the index of p times the
rational point group. The two analytic tests concern the same nonnegative
series. Its partial sums must be unbounded, but need only have a linear
upper bound on an unbounded sequence of cutoffs.

If the order exceeds the rank, the tail is dominated by a multiple of
the inverse squares. If it falls short, a single prime in the upper half
of each large interval contributes a quadratic lower bound. Neither test
uses an order of vanishing or a prescribed leading coefficient.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4_H3_R2

open Filter Topology

/-- Away from the primes supporting torsion, reduction modulo p counts the free part. -/
def H1 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Module.Finite ℤ A], ∀ᶠ p : ℕ in atTop, p.Prime →
    Nat.card (A ⧸ (nsmulAddMonoidHom p : A →+ A).range) = p ^ Module.finrank ℤ A

/-- A subsequence of cutoffs with bounded mean square over integer indices. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point →
    ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L →
      let Q := fun p : ℕ => Nat.card (E.Point ⧸ (nsmulAddMonoidHom p : E.Point →+ E.Point).range)
      ∃ C : ℝ, ∃ᶠ N : ℕ in atTop, (∑ p ∈ Finset.Icc 1 N,
        if p.Prime then ((Q p : ℝ) * ‖L (1 + (p : ℂ)⁻¹)‖)^2 else 0) ≤ C * N

/-- Divergence of the total squared mass on primes. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point →
    ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L →
      let Q := fun p : ℕ => Nat.card (E.Point ⧸ (nsmulAddMonoidHom p : E.Point →+ E.Point).range)
      ¬ Summable (fun p : ℕ =>
        if p.Prime then ((Q p : ℝ) * ‖L (1 + (p : ℂ)⁻¹)‖)^2 else 0)

section Estimates

private theorem sample_path :
    Tendsto (fun p : ℕ => (1 : ℂ) + (p : ℂ)⁻¹) atTop (𝓝[≠] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun p : ℕ => (p : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h).const_add (1 : ℂ)
  · filter_upwards [eventually_ne_atTop (0 : ℕ)] with p hp
    simp [hp]

private theorem large_samples (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p)
    (C : ℝ) (hC : ∃ᶠ N : ℕ in atTop, ∑ p ∈ Finset.Icc 1 N, a p ≤ C * N)
    (c : ℝ) (hc : 0 < c)
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → ((p : ℝ) * c)^2 ≤ a p) : False := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  have ht : ∀ᶠ N : ℕ in atTop, 4 * C / c^2 < (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨N, ⟨hN, hlarge⟩, hsize⟩ :=
    ((hC.and_eventually ht).and_eventually (eventually_ge_atTop (2 * M + 2))).exists
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (N / 2) (by omega)
  have hmem : p ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hupper := (hM p (by omega) hp).trans
    ((Finset.single_le_sum (f := a) (fun i _ => ha i) hmem).trans hN)
  have hhalf : (N : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast (show N ≤ 2 * p by omega)
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlow := mul_lt_mul_of_pos_right ((div_lt_iff₀ (sq_pos_of_pos hc)).mp hlarge) hpos
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos.le hhalf 2) (sq_nonneg c)
  nlinarith only [hupper, hlow, hs]

private theorem small_samples (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) (B : ℝ)
    (h : ∀ᶠ p : ℕ in atTop, a p ≤ (p : ℝ)⁻¹ ^ 2 * B^2) : Summable a := by
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_right (B^2)
  apply Summable.of_norm_bounded_eventually hs
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h] with p hp
  simpa [Real.norm_eq_abs, abs_of_nonneg (ha p), one_div, inv_pow] using hp

private theorem order_from_samples (L : ℂ → ℂ) (hL : MeromorphicAt L 1)
    (Q : ℕ → ℕ) (r : ℕ) (hQ : ∀ᶠ p : ℕ in atTop, p.Prime → Q p = p^r)
    (a : ℕ → ℝ) (ha : ∀ p : ℕ, a p =
      if p.Prime then ((Q p : ℝ) * ‖L (1 + (p : ℂ)⁻¹)‖)^2 else 0)
    (C : ℝ) (hC : ∃ᶠ N : ℕ in atTop, ∑ p ∈ Finset.Icc 1 N, a p ≤ C * N)
    (hdiv : ¬ Summable a) : meromorphicOrderAt L 1 = (r : WithTop ℤ) := by
  have hnn : ∀ p, 0 ≤ a p := by
    intro p
    rw [ha]
    split <;> positivity
  have hfinite : meromorphicOrderAt L 1 ≠ ⊤ := by
    intro ht
    apply hdiv
    apply (summable_zero : Summable (fun _ : ℕ => (0 : ℝ))).congr_atTop
    filter_upwards [sample_path.eventually (meromorphicOrderAt_eq_top_iff.mp ht)] with p hp
    simp [ha, hp]
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hfinite
  obtain ⟨g, hg, hg0, he⟩ := (meromorphicOrderAt_eq_int_iff hL).mp hd.symm
  let u (p : ℕ) := ‖g (1 + (p : ℂ)⁻¹)‖
  have hu : Tendsto u atTop (𝓝 ‖g 1‖) :=
    (hg.continuousAt.tendsto.comp (sample_path.mono_right nhdsWithin_le_nhds)).norm
  have hform : ∀ᶠ p : ℕ in atTop, p.Prime →
      a p = ((p : ℝ) ^ ((r : ℤ) - d) * u p)^2 := by
    filter_upwards [hQ, sample_path.eventually he] with p hq hp
    intro hprime
    have hpr : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
    rw [ha, if_pos hprime, hq hprime, hp, sub_eq_add_neg (r : ℤ), zpow_add₀ hpr]
    simp [u, norm_zpow, zpow_neg, mul_assoc]
  rcases lt_trichotomy d (r : ℤ) with hlt | heq | hgt
  · have hpos := norm_pos_iff.mpr hg0
    exfalso
    apply large_samples a hnn C hC (‖g 1‖ / 2) (by positivity)
    filter_upwards [hform, hu.eventually (lt_mem_nhds (half_lt_self hpos))] with p hp hl
    intro hprime
    rw [hp hprime]
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_le
    have hpow : (p : ℝ) ≤ (p : ℝ)^((r : ℤ)-d) := by
      simpa using zpow_le_zpow_right₀ hp1 (show (1 : ℤ) ≤ (r : ℤ)-d by omega)
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul hpow (le_of_lt hl) (by positivity) (by positivity)) 2
  · rw [← hd, heq]
    norm_cast
  · exfalso
    apply hdiv
    apply small_samples a hnn (‖g 1‖ + 1)
    filter_upwards [hform, hu.eventually (gt_mem_nhds (lt_add_one ‖g 1‖))] with p hp hb
    by_cases hprime : p.Prime
    · rw [hp hprime, ← mul_pow]
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_le
      have hpow : (p : ℝ)^((r : ℤ)-d) ≤ (p : ℝ)⁻¹ := by
        simpa using zpow_le_zpow_right₀ hp1 (show (r : ℤ)-d ≤ -1 by omega)
      have h0 : 0 ≤ u p := norm_nonneg _
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul hpow (le_of_lt hb) h0 (by positivity)) 2
    · rw [ha, if_neg hprime]
      positivity

end Estimates

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4.H3 := by
  intro h₁ h₂ h₃ E _ hfg L hL
  let _ := hfg
  obtain ⟨C, hC⟩ := h₂ E hfg L hL
  exact order_from_samples L (hL.1 1)
    (fun p => Nat.card (E.Point ⧸ (nsmulAddMonoidHom p : E.Point →+ E.Point).range))
    (Module.finrank ℤ E.Point) (h₁ E.Point) _ (fun _ => rfl) C hC (h₃ E hfg L hL)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4_H3_R2

