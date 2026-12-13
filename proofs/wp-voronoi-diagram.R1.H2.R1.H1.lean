import OMAReductions.R_wp_voronoi_diagram_R1_H2_R1

/-!
The doubled coordinate basis gives a nearest-point test for the closed cube.
For a point in the cube, each even integer translation can only increase
the squared distance in each coordinate. Conversely the two adjacent translates on each axis
already impose both bounds on that coordinate.
-/

open OMA.R_wp_voronoi_diagram_R1_H2_R1

private lemma coord_sq (t : ℝ) (ht : |t| ≤ 1) (m : ℤ) :
    t ^ 2 ≤ (t - 2 * (m : ℝ)) ^ 2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  rcases lt_trichotomy m 0 with hn | rfl | hp
  · have h : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show (m : ℝ) ≤ 0 by linarith)
      (show (m : ℝ) - t ≤ 0 by linarith)]
  · simp
  · have h : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ m by linarith)
      (show 0 ≤ (m : ℝ) - t by linarith)]

theorem OMA.solution : OMA.R_wp_voronoi_diagram_R1_H2_R1.H1 := by
  rintro d _ F ⟨A, hA⟩
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.unitsSMul
    (fun _ => Units.mk0 (2 : ℝ) (by norm_num))
  have hb (i : Fin d) : b i = EuclideanSpace.single i (2 : ℝ) := by
    rw [show b i = (2 : ℝ) • (EuclideanSpace.basisFun (Fin d) ℝ) i from
      Module.Basis.unitsSMul_apply i, EuclideanSpace.basisFun_apply]
    ext j
    simp [EuclideanSpace.single]
  refine ⟨A.symm, b, ?_⟩
  rw [hA, Set.image_image]
  simp only [AffineEquiv.symm_apply_apply, Set.image_id']
  ext x
  constructor
  · intro hx v hv
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    have evenCoord : ∃ m : ℤ, v i = 2 * (m : ℝ) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨j, rfl⟩
        exact ⟨if i = j then 1 else 0, by simp [hb, EuclideanSpace.single]⟩
      · exact ⟨0, by simp⟩
      · rintro u w _ _ ⟨m, hm⟩ ⟨n, hn⟩
        exact ⟨m+n, by simp [hm, hn, mul_add]⟩
      · rintro n w _ ⟨m, hm⟩
        exact ⟨n*m, by simp [hm]; ring⟩
    obtain ⟨m, hm⟩ := evenCoord
    simpa [Real.norm_eq_abs, hm] using coord_sq (x i) (hx i) m
  · intro hx i
    have upper (y : EuclideanSpace ℝ (Fin d))
        (hy : ∀ l ∈ Submodule.span ℤ (Set.range b), ‖y‖ ≤ ‖y - l‖) : y i ≤ 1 := by
      have h := pow_le_pow_left₀ (norm_nonneg y)
        (hy (b i) (Submodule.subset_span ⟨i, rfl⟩)) 2
      rw [hb, norm_sub_sq_real, EuclideanSpace.inner_single_right,
        EuclideanSpace.single, PiLp.norm_single] at h
      norm_num at h
      linarith
    have hn := upper (-x) (voronoi_neg_mem b hx)
    exact abs_le.mpr ⟨by simpa using neg_le.mp hn, upper x hx⟩
