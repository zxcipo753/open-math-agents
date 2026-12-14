import OMAStatements.S_wp_danzer_set

namespace OMA.R_wp_danzer_set_R1

open OMA.S_wp_danzer_set
open MeasureTheory Set
open scoped Pointwise

/-- Hypothesis 1 (John inscribed ellipsoid volume bound): in every dimension d >= 2, there is a
positive constant c such that every compact convex body of unit volume contains an affine image
of the closed Euclidean unit ball whose volume is at least c. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ c : ℝ, 0 < c ∧
    ∀ K : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ K → IsCompact K → volume K = 1 →
      ∃ A : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
        A '' Metric.closedBall 0 1 ⊆ K ∧
        ENNReal.ofReal c ≤ volume (A '' Metric.closedBall 0 1)

/-- Hypothesis 2 (Planar ellipsoid Danzer set): in dimension 2, there exists a bounded-density
set intersecting every affine image of the closed unit disk of volume 1. -/
def H2 : Prop :=
  ∃ S : Set (EuclideanSpace ℝ (Fin 2)),
    (∀ A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      volume (A '' Metric.closedBall 0 1) = 1 →
      (S ∩ (A '' Metric.closedBall 0 1)).Nonempty) ∧
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      (S ∩ Metric.ball 0 r).Finite ∧ ((S ∩ Metric.ball 0 r).ncard : ℝ) ≤ C * r ^ 2

/-- Hypothesis 3 (Higher-dimensional ellipsoid Danzer set): in every dimension d >= 3, there
exists a bounded-density set intersecting every affine image of the closed unit ball of
volume 1. -/
def H3 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ S : Set (EuclideanSpace ℝ (Fin d)),
    (∀ A : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
      volume (A '' Metric.closedBall 0 1) = 1 →
      (S ∩ (A '' Metric.closedBall 0 1)).Nonempty) ∧
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      (S ∩ Metric.ball 0 r).Finite ∧ ((S ∩ Metric.ball 0 r).ncard : ℝ) ≤ C * r ^ d

lemma finrank_euclidean (d : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
  simp

lemma volume_smul_euclidean {d : ℕ} (t : ℝ) (ht : 0 < t)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    volume (t • E) = ENNReal.ofReal (t ^ d) * volume E := by
  rw [Measure.addHaar_smul, finrank_euclidean, abs_of_pos (pow_pos ht d)]

lemma volume_affine_scale {d : ℕ} (A : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (s : ℝ) (hs : 0 < s) :
    let B : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
      AffineMap.lineMap (AffineMap.const ℝ _ (A 0)) A s
    B '' Metric.closedBall 0 1 ⊆ A '' Metric.closedBall 0 1 ∨ 1 < s := by
  intro B
  by_cases hs1 : s ≤ 1
  · left
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨s • x, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      nlinarith
    · change A (s • x) = s • (A x - A 0) + A 0
      symm
      calc
        s • (A x - A 0) + A 0 = s • (A.linear x) + A 0 := by
          have hsub : A x - A 0 = A.linear x := by
            simpa [vsub_eq_sub] using (A.linearMap_vsub x 0).symm
          rw [hsub]
        _ = A.linear (s • x) + A 0 := by rw [map_smul]
        _ = A (s • x) := by
          have := A.map_vadd 0 (s • x)
          simpa [vadd_eq_add] using this.symm
  · right
    linarith

lemma ellipsoid_danzer_implies_convex_danzer {d : ℕ} (hd : 2 ≤ d)
    (hJohn : ∃ c : ℝ, 0 < c ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ K → IsCompact K → volume K = 1 →
        ∃ A : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
          A '' Metric.closedBall 0 1 ⊆ K ∧
          ENNReal.ofReal c ≤ volume (A '' Metric.closedBall 0 1))
    (hEll : ∃ S : Set (EuclideanSpace ℝ (Fin d)),
      (∀ A : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
        volume (A '' Metric.closedBall 0 1) = 1 →
        (S ∩ (A '' Metric.closedBall 0 1)).Nonempty) ∧
      ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
        (S ∩ Metric.ball 0 r).Finite ∧ ((S ∩ Metric.ball 0 r).ncard : ℝ) ≤ C * r ^ d) :
    ∃ S : Set (EuclideanSpace ℝ (Fin d)),
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ K → IsCompact K → volume K = 1 →
        (S ∩ K).Nonempty) ∧
      ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
        (S ∩ Metric.ball 0 r).Finite ∧ ((S ∩ Metric.ball 0 r).ncard : ℝ) ≤ C * r ^ d := by
  rcases hJohn with ⟨c, hc_pos, hJohn⟩
  rcases hEll with ⟨S0, hS0_hit, C0, hS0_dens⟩
  have hd_pos : (0 : ℝ) < d := by positivity
  let lam : ℝ := c ^ (-(1 / (d : ℝ)))
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hc_pos _
  have hlam_pow : lam ^ d = c⁻¹ := by
    dsimp [lam]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le]
    have hmul : -(1 / (d : ℝ)) * (d : ℝ) = -1 := by field_simp
    rw [hmul, Real.rpow_neg_one]
  refine ⟨lam⁻¹ • S0, ?_, ?_⟩
  · intro K hK_conv hK_comp hK_vol
    obtain ⟨A, hA_sub, hA_vol⟩ := hJohn K hK_conv hK_comp hK_vol
    have hE_le : volume (A '' Metric.closedBall 0 1) ≤ 1 := by
      calc volume (A '' Metric.closedBall 0 1) ≤ volume K := measure_mono hA_sub
        _ = 1 := hK_vol
    have hE_ne_top : volume (A '' Metric.closedBall 0 1) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top hE_le
    let v : ℝ := (volume (A '' Metric.closedBall 0 1)).toReal
    have hv_ge : c ≤ v := by
      have h1 := ENNReal.toReal_mono hE_ne_top hA_vol
      simpa [v, ENNReal.toReal_ofReal hc_pos.le] using h1
    have hv_pos : 0 < v := lt_of_lt_of_le hc_pos hv_ge
    let s : ℝ := (c / v) ^ (1 / (d : ℝ))
    have hs_pos : 0 < s := Real.rpow_pos_of_pos (div_pos hc_pos hv_pos) _
    have hs_le_one : s ≤ 1 := by
      dsimp [s]
      exact Real.rpow_le_one (div_pos hc_pos hv_pos).le ((div_le_one hv_pos).2 hv_ge) (by positivity)
    have hs_pow : s ^ d = c / v := by
      dsimp [s]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hc_pos hv_pos).le]
      have hmul : (1 / (d : ℝ)) * (d : ℝ) = 1 := by field_simp
      rw [hmul, Real.rpow_one]
    let B : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
      AffineMap.lineMap (AffineMap.const ℝ _ (A 0)) A s
    have hB_sub : B '' Metric.closedBall 0 1 ⊆ A '' Metric.closedBall 0 1 := by
      rcases volume_affine_scale A s hs_pos with hsub | hgt
      · exact hsub
      · linarith
    have hB_img : B '' Metric.closedBall 0 1 =
        (fun x => A 0 + x) '' (s • ((fun x => -A 0 + x) '' (A '' Metric.closedBall 0 1))) := by
      ext y
      simp only [Set.mem_image, Set.mem_smul_set]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨s • (A x - A 0), ⟨A x - A 0, ⟨A x, ⟨x, hx, rfl⟩, by abel⟩, rfl⟩, ?_⟩
        change A 0 + s • (A x - A 0) = s • (A x - A 0) + A 0
        abel
      · rintro ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        change s • (A x - A 0) + A 0 = A 0 + s • (-A 0 + A x)
        have h1 : -A 0 + A x = A x - A 0 := by abel
        rw [h1]
        abel
    have hB_vol : volume (B '' Metric.closedBall 0 1) = ENNReal.ofReal c := by
      rw [hB_img, Set.image_add_left, measure_preimage_add, volume_smul_euclidean s hs_pos,
        Set.image_add_left, measure_preimage_add, hs_pow]
      have hv_eq : volume (A '' Metric.closedBall 0 1) = ENNReal.ofReal v :=
        (ENNReal.ofReal_toReal hE_ne_top).symm
      rw [hv_eq, ← ENNReal.ofReal_mul (div_pos hc_pos hv_pos).le]
      congr 1
      field_simp
    let lamMap : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
      (lam • LinearMap.id).toAffineMap
    let B' : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) := lamMap.comp B
    have hB'_img : B' '' Metric.closedBall 0 1 = lam • (B '' Metric.closedBall 0 1) := by
      ext y
      simp [B', lamMap, Set.mem_image, Set.mem_smul_set]
    have hB'_vol : volume (B' '' Metric.closedBall 0 1) = 1 := by
      rw [hB'_img, volume_smul_euclidean lam hlam_pos, hB_vol, hlam_pow,
        ← ENNReal.ofReal_mul (inv_pos.2 hc_pos).le, inv_mul_cancel₀ hc_pos.ne', ENNReal.ofReal_one]
    obtain ⟨y, hyS0, hyB'⟩ := hS0_hit B' hB'_vol
    rw [hB'_img] at hyB'
    rcases hyB' with ⟨z, hzB, rfl⟩
    refine ⟨z, ?_, hA_sub (hB_sub hzB)⟩
    refine ⟨lam • z, hyS0, ?_⟩
    dsimp
    rw [inv_smul_smul₀ hlam_pos.ne']
  · let M : ℝ := max 1 lam
    have hM_ge1 : 1 ≤ M := le_max_left _ _
    have hM_ge_lam : lam ≤ M := le_max_right _ _
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
    refine ⟨max C0 0 * M ^ d, fun r hr => ?_⟩
    have hMr_ge1 : 1 ≤ M * r := by nlinarith
    have hS0_Mr := hS0_dens (M * r) hMr_ge1
    have hsub : (lam⁻¹ • S0) ∩ Metric.ball 0 r ⊆
        (fun x => lam⁻¹ • x) '' (S0 ∩ Metric.ball 0 (M * r)) := by
      rintro y ⟨⟨x, hxS, rfl⟩, hyb⟩
      refine ⟨x, ⟨hxS, ?_⟩, rfl⟩
      rw [Metric.mem_ball, dist_zero_right] at hyb ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hlam_pos)] at hyb
      have hxlt : ‖x‖ < lam * r := by
        have := mul_lt_mul_of_pos_left hyb hlam_pos
        rwa [mul_inv_cancel_left₀ hlam_pos.ne'] at this
      have hlr : lam * r ≤ M * r := mul_le_mul_of_nonneg_right hM_ge_lam (by linarith)
      linarith
    refine ⟨(hS0_Mr.1.image _).subset hsub, ?_⟩
    have hcard_le : ((lam⁻¹ • S0) ∩ Metric.ball 0 r).ncard ≤
        (S0 ∩ Metric.ball 0 (M * r)).ncard := by
      calc ((lam⁻¹ • S0) ∩ Metric.ball 0 r).ncard
          ≤ ((fun x => lam⁻¹ • x) '' (S0 ∩ Metric.ball 0 (M * r))).ncard :=
            Set.ncard_le_ncard hsub (hS0_Mr.1.image _)
        _ ≤ (S0 ∩ Metric.ball 0 (M * r)).ncard := Set.ncard_image_le hS0_Mr.1
    have hcard_cast : (((lam⁻¹ • S0) ∩ Metric.ball 0 r).ncard : ℝ) ≤
        ((S0 ∩ Metric.ball 0 (M * r)).ncard : ℝ) := by exact_mod_cast hcard_le
    calc (((lam⁻¹ • S0) ∩ Metric.ball 0 r).ncard : ℝ)
        ≤ ((S0 ∩ Metric.ball 0 (M * r)).ncard : ℝ) := hcard_cast
      _ ≤ C0 * (M * r) ^ d := hS0_Mr.2
      _ ≤ max C0 0 * (M * r) ^ d :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = max C0 0 * M ^ d * r ^ d := by rw [mul_pow]; ring

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_danzer_set.main := by
  intro h1 h2 h3 d hd
  by_cases hd2 : d = 2
  · subst hd2
    exact ellipsoid_danzer_implies_convex_danzer hd (h1 2 hd) h2
  · have hd3 : 3 ≤ d := by omega
    exact ellipsoid_danzer_implies_convex_danzer hd (h1 d hd) (h3 d hd3)

end OMA.R_wp_danzer_set_R1
