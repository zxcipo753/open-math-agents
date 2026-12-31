import OMAStatements.S_wp_birkhoff

/-
Full Euclidean similarity-rotation normalization and central-symmetry decomposition
for the Birkhoff billiard conjecture.

Proves directly in Lean 4 on `EuclideanSpace ℝ (Fin 2)`:
1. Explicit 2D proper rotation-similarity invariance: for any interior basepoint `x₀`,
   scale `r = ‖γ 0 - x₀‖ > 0`, and proper rotation sending `r⁻¹ • (γ 0 - x₀)` to `(1, 0)`,
   the resulting positive Euclidean similarity preserves compactness, strict convexity,
   interiors, frontiers, infimum distances (scaled by `r⁻¹`), smooth regular 1-periodic
   boundary parametrizations, 2D cross products (scaled by `r⁻²`), supporting lines,
   tangent reflections, billiard steps, convex caustics, and collar integrability.
2. Symmetry-center interiority: any convex set with nonempty interior that is centrally
   symmetric about `c` necessarily contains `c` in its interior, so applying the similarity
   at `x₀ = c` yields an origin-symmetric normalized integrable table with `0 ∈ interior Ω`
   and `γ 0 = (1, 0)`.

This eliminates arbitrary position, scale, and orientation directly inside the reduction and
splits the Birkhoff conjecture into:
- `H1`: Birkhoff's conjecture for origin-symmetric normalized integrable tables
  (`0 ∈ interior Ω`, `γ 0 = (1, 0)`, `∀ x, x ∈ Ω ↔ -x ∈ Ω`).
- `H2`: every normalized integrable strictly convex table is centrally symmetric about
  some point `c`.
-/

namespace OMA.R_wp_birkhoff_R2

open Set Metric OMA.S_wp_birkhoff
open scoped ContDiff BigOperators

private lemma euclid2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma euclid2_inner (v w : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v w = v 0 * w 0 + v 1 * w 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma similarity_transform
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (x₀ : EuclideanSpace ℝ (Fin 2)) (hx₀ : x₀ ∈ interior Ω)
    (hcomp : IsCompact Ω) (hstrict : StrictConvex ℝ Ω)
    (hsmooth : SmoothBoundary γ (frontier Ω))
    (hcollar : ∃ δ > 0, ∀ x ∈ interior Ω, infDist x (frontier Ω) < δ →
      ∃ D, IsCaustic Ω γ D ∧ x ∈ frontier D) :
    ∃ (T : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)),
      T x₀ = 0 ∧
      T (γ 0) = WithLp.toLp 2 ![1, 0] ∧
      (∀ x, T (2 • x₀ - x) = -T x) ∧
      IsCompact (T '' Ω) ∧
      StrictConvex ℝ (T '' Ω) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (T '' Ω) ∧
      SmoothBoundary (T ∘ γ) (frontier (T '' Ω)) ∧
      (∃ δ > 0, ∀ x ∈ interior (T '' Ω), infDist x (frontier (T '' Ω)) < δ →
        ∃ D, IsCaustic (T '' Ω) (T ∘ γ) D ∧ x ∈ frontier D) := by
  have hγ0_fr : γ 0 ∈ frontier Ω := hsmooth.2.2.2.2 ▸ Set.mem_range_self 0
  have hne_x0 : γ 0 - x₀ ≠ 0 := by
    intro h0
    have heq : γ 0 = x₀ := sub_eq_zero.mp h0
    have hnot : γ 0 ∉ interior Ω := hγ0_fr.2
    exact hnot (heq ▸ hx₀)
  set r : ℝ := ‖γ 0 - x₀‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hne_x0
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  set u : EuclideanSpace ℝ (Fin 2) := r⁻¹ • (γ 0 - x₀)
  have hu_norm : ‖u‖ = 1 := by
    rw [show u = r⁻¹ • (γ 0 - x₀) from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr_pos)]
    exact inv_mul_cancel₀ hr_ne
  set a : ℝ := u 0
  set b : ℝ := u 1
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have hsq := euclid2_norm_sq u
    rw [hu_norm, one_pow] at hsq
    exact hsq.symm
  -- Proper 2D rotation sending `u` to `(1, 0)`
  let rotLin : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v => WithLp.toLp 2 ![a * v 0 + b * v 1, -b * v 0 + a * v 1]
      invFun := fun v => WithLp.toLp 2 ![a * v 0 - b * v 1, b * v 0 + a * v 1]
      map_add' := fun v w => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by
        ext i; fin_cases i <;> simp <;> ring
      left_inv := fun v => by
        ext i
        fin_cases i
        · change a * (a * v 0 + b * v 1) - b * (-b * v 0 + a * v 1) = v 0
          calc
            a * (a * v 0 + b * v 1) - b * (-b * v 0 + a * v 1) = (a ^ 2 + b ^ 2) * v 0 := by ring
            _ = v 0 := by rw [hab, one_mul]
        · change b * (a * v 0 + b * v 1) + a * (-b * v 0 + a * v 1) = v 1
          calc
            b * (a * v 0 + b * v 1) + a * (-b * v 0 + a * v 1) = (a ^ 2 + b ^ 2) * v 1 := by ring
            _ = v 1 := by rw [hab, one_mul]
      right_inv := fun v => by
        ext i
        fin_cases i
        · change a * (a * v 0 - b * v 1) + b * (b * v 0 + a * v 1) = v 0
          calc
            a * (a * v 0 - b * v 1) + b * (b * v 0 + a * v 1) = (a ^ 2 + b ^ 2) * v 0 := by ring
            _ = v 0 := by rw [hab, one_mul]
        · change -b * (a * v 0 - b * v 1) + a * (b * v 0 + a * v 1) = v 1
          calc
            -b * (a * v 0 - b * v 1) + a * (b * v 0 + a * v 1) = (a ^ 2 + b ^ 2) * v 1 := by ring
            _ = v 1 := by rw [hab, one_mul] }
  have hrot_inner : ∀ v w, inner ℝ (rotLin v) (rotLin w) = inner ℝ v w := by
    intro v w
    rw [euclid2_inner, euclid2_inner]
    simp only [rotLin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hmul :
        (a * v 0 + b * v 1) * (a * w 0 + b * w 1) +
        (-b * v 0 + a * v 1) * (-b * w 0 + a * w 1) =
        (a ^ 2 + b ^ 2) * (v 0 * w 0 + v 1 * w 1) := by ring
    rw [hmul, hab, one_mul]
  have hrot_norm : ∀ v, ‖rotLin v‖ = ‖v‖ := by
    intro v
    have hsq : ‖rotLin v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [euclid2_norm_sq, euclid2_norm_sq]
      simp only [rotLin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hab]
    nlinarith [norm_nonneg (rotLin v), norm_nonneg v]
  have hrot_cross : ∀ v w, cross (rotLin v) (rotLin w) = cross v w := by
    intro v w
    simp only [cross, rotLin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hmul :
        (a * v 0 + b * v 1) * (-b * w 0 + a * w 1) -
        (-b * v 0 + a * v 1) * (a * w 0 + b * w 1) =
        (a ^ 2 + b ^ 2) * (v 0 * w 1 - v 1 * w 0) := by ring
    rw [hmul, hab, one_mul]
  -- Scaled linear equivalence `L v = r⁻¹ • rotLin v`
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    rotLin.trans (LinearEquiv.smulOfNeZero ℝ _ _ (inv_ne_zero hr_ne))
  let Lc : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    L.toContinuousLinearEquiv
  let T : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (AffineEquiv.vaddConst ℝ (-x₀)).trans L.toAffineEquiv
  have hT_apply : ∀ x, T x = r⁻¹ • rotLin (x - x₀) := by
    intro x
    simp only [T, L, AffineEquiv.trans_apply, AffineEquiv.vaddConst_apply,
      LinearEquiv.coe_toAffineEquiv, LinearEquiv.trans_apply,
      LinearEquiv.smulOfNeZero_apply, vadd_eq_add, sub_eq_add_neg]
  have hT_sub : ∀ x y, T x - T y = r⁻¹ • rotLin (x - y) := by
    intro x y
    rw [hT_apply, hT_apply, ← smul_sub, ← map_sub]
    congr 2
    abel
  have hT_dist : ∀ x y, dist (T x) (T y) = r⁻¹ * dist x y := by
    intro x y
    rw [dist_eq_norm, hT_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
      hrot_norm, dist_eq_norm]
  let Th : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.addRight (-x₀)).trans Lc.toHomeomorph
  have hTh_eq : (Th : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = T := by
    funext x
    change r⁻¹ • rotLin (x + -x₀) = _
    rw [hT_apply, sub_eq_add_neg]
  have hT_x0 : T x₀ = 0 := by rw [hT_apply, sub_self, map_zero, smul_zero]
  have hT_γ0 : T (γ 0) = WithLp.toLp 2 ![1, 0] := by
    rw [hT_apply, ← map_smul]
    change rotLin u = WithLp.toLp 2 ![1, 0]
    ext i
    fin_cases i
    · simp only [rotLin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.ofLp_toLp, a, b]
      have : u 0 * u 0 + u 1 * u 1 = a ^ 2 + b ^ 2 := by dsimp [a, b]; ring
      simpa using (this.trans hab)
    · simp only [rotLin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.ofLp_toLp, a, b]
      change -u 1 * u 0 + u 0 * u 1 = 0
      ring
  have hT_sym : ∀ x, T (2 • x₀ - x) = -T x := by
    intro x
    rw [hT_apply, hT_apply]
    have hsub : (2 • x₀ - x) - x₀ = -(x - x₀) := by
      rw [two_nsmul]; abel
    rw [hsub, map_neg, smul_neg]
  have hT_cont : Continuous T := hTh_eq ▸ Th.continuous
  have hT_int : ∀ S : Set (EuclideanSpace ℝ (Fin 2)), T '' interior S = interior (T '' S) := by
    intro S
    rw [← hTh_eq]
    exact Th.image_interior S
  have hT_fr : ∀ S : Set (EuclideanSpace ℝ (Fin 2)), T '' frontier S = frontier (T '' S) := by
    intro S
    rw [← hTh_eq]
    exact Th.image_frontier S
  have hT_comp : IsCompact (T '' Ω) := hcomp.image hT_cont
  have hT_open : IsOpenMap (T.toAffineMap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
    change IsOpenMap T
    rw [← hTh_eq]
    exact Th.isOpenMap
  have hT_strict : StrictConvex ℝ (T '' Ω) := hstrict.affine_image hT_open
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (T '' Ω) := by
    rw [← hT_int, ← hT_x0]
    exact Set.mem_image_of_mem T hx₀
  have hT_deriv : ∀ t, deriv (T ∘ γ) t = r⁻¹ • rotLin (deriv γ t) := by
    intro t
    have hγd : DifferentiableAt ℝ γ t :=
      (hsmooth.1.differentiable (by simp)).differentiableAt
    have hfun : T ∘ γ = fun s => Lc (γ s - x₀) := by
      funext s; change T (γ s) = r⁻¹ • rotLin (γ s - x₀); exact hT_apply (γ s)
    rw [hfun]
    have hsub_hd : HasDerivAt (fun s => γ s - x₀) (deriv γ t) t :=
      (hγd.hasDerivAt).sub_const x₀
    have hcomp_hd : HasDerivAt (fun s => Lc (γ s - x₀)) (Lc (deriv γ t)) t :=
      Lc.hasFDerivAt.comp_hasDerivAt t hsub_hd
    exact hcomp_hd.deriv
  have hT_smooth : SmoothBoundary (T ∘ γ) (frontier (T '' Ω)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hfun : T ∘ γ = fun s => Lc (γ s - x₀) := by
        funext s; exact hT_apply (γ s)
      rw [hfun]
      exact Lc.contDiff.comp (hsmooth.1.sub contDiff_const)
    · intro t
      change T (γ (t + 1)) = T (γ t)
      rw [hsmooth.2.1 t]
    · intro s hs t ht heq
      exact hsmooth.2.2.1 hs ht (T.injective heq)
    · intro t
      rw [hT_deriv t]
      intro h0
      have h0' : rotLin (deriv γ t) = 0 :=
        (smul_eq_zero.mp h0).resolve_left (inv_ne_zero hr_ne)
      have : deriv γ t = 0 := rotLin.injective (h0'.trans (map_zero rotLin).symm)
      exact hsmooth.2.2.2.1 t this
    · rw [Set.range_comp, hsmooth.2.2.2.2, hT_fr]
  have hT_reflect : ∀ τ v, reflectIn (r⁻¹ • rotLin τ) (r⁻¹ • rotLin v) =
      r⁻¹ • rotLin (reflectIn τ v) := by
    intro τ v
    simp only [reflectIn]
    rw [inner_smul_left, inner_smul_right, hrot_inner, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr_pos), hrot_norm, map_sub, map_smul, smul_sub]
    congr 1
    rw [smul_smul, smul_smul]
    congr 1
    simp only [conj_trivial]
    by_cases hτ : ‖τ‖ = 0
    · simp [hτ]
    · have hτ2 : ‖τ‖ ^ 2 ≠ 0 := pow_ne_zero 2 hτ
      field_simp [hr_ne, hτ2]
  have hT_cross : ∀ p q z, cross (T q - T p) (T z - T p) = r⁻¹ ^ 2 * cross (q - p) (z - p) := by
    intro p q z
    rw [hT_sub, hT_sub]
    have hsmul : ∀ c (v w : EuclideanSpace ℝ (Fin 2)), cross (c • v) (c • w) = c ^ 2 * cross v w := by
      intro c v w
      simp only [cross, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hsmul, hrot_cross]
  have hT_supports : ∀ (D : Set (EuclideanSpace ℝ (Fin 2))) p q,
      Supports (T '' D) (T p) (T q) ↔ Supports D p q := by
    intro D p q
    have hr2_pos : 0 < r⁻¹ ^ 2 := by positivity
    simp only [Supports]
    constructor
    · rintro ⟨hne, ⟨z', ⟨z, hz, rfl⟩, hcz⟩, hside⟩
      refine ⟨fun hpq => hne (congrArg T hpq), ⟨z, hz, ?_⟩, ?_⟩
      · rw [hT_cross] at hcz
        exact (mul_eq_zero.mp hcz).resolve_left (ne_of_gt hr2_pos)
      · rcases hside with hpos | hneg
        · left
          intro w hw
          have h := hpos (T w) (Set.mem_image_of_mem T hw)
          rw [hT_cross] at h
          exact nonneg_of_mul_nonneg_right h hr2_pos
        · right
          intro w hw
          have h := hneg (T w) (Set.mem_image_of_mem T hw)
          rw [hT_cross] at h
          exact nonpos_of_mul_nonpos_right h hr2_pos
    · rintro ⟨hne, ⟨z, hz, hcz⟩, hside⟩
      refine ⟨fun hpq => hne (T.injective hpq), ⟨T z, Set.mem_image_of_mem T hz, ?_⟩, ?_⟩
      · rw [hT_cross, hcz, mul_zero]
      · rcases hside with hpos | hneg
        · left
          rintro _ ⟨w, hw, rfl⟩
          rw [hT_cross]
          exact mul_nonneg (le_of_lt hr2_pos) (hpos w hw)
        · right
          rintro _ ⟨w, hw, rfl⟩
          rw [hT_cross]
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr2_pos) (hneg w hw)
  have hT_step : ∀ p t q', BilliardStep (T ∘ γ) (T p) t (T q') → BilliardStep γ p t q' := by
    rintro p t q' ⟨hp_r, hq'_r, hne1, hne2, c, hc, hdir⟩
    refine ⟨?_, ?_, fun h => hne1 (congrArg T h), fun h => hne2 (congrArg T h), c, hc, ?_⟩
    · rcases hp_r with ⟨s, hs⟩
      exact ⟨s, T.injective hs⟩
    · rcases hq'_r with ⟨s, hs⟩
      exact ⟨s, T.injective hs⟩
    · change T q' - T (γ t) = c • reflectIn (deriv (T ∘ γ) t) (T (γ t) - T p) at hdir
      rw [hT_sub, hT_sub, hT_deriv, hT_reflect, smul_comm c r⁻¹] at hdir
      have h1 : rotLin (q' - γ t) = rotLin (c • reflectIn (deriv γ t) (γ t - p)) := by
        rw [map_smul]
        exact smul_right_injective _ (inv_ne_zero hr_ne) hdir
      exact rotLin.injective h1
  have hT_caustic : ∀ D, IsCaustic Ω γ D → IsCaustic (T '' Ω) (T ∘ γ) (T '' D) := by
    rintro D ⟨hDc, hDconv, hDint, hDsub, hDbill⟩
    refine ⟨hDc.image hT_cont, hDconv.affine_image T.toAffineMap, ?_, ?_, ?_⟩
    · rw [← hT_int]
      exact hDint.image T
    · rw [← hT_int]
      exact Set.image_mono hDsub
    · intro p' t q'' hstep hsupp
      let p := T.symm p'
      let q' := T.symm q''
      have hp' : p' = T p := (T.apply_symm_apply p').symm
      have hq'' : q'' = T q' := (T.apply_symm_apply q'').symm
      rw [hp'] at hstep hsupp
      rw [hq''] at hstep ⊢
      have hstep0 : BilliardStep γ p t q' := hT_step p t q' hstep
      have hsupp0 : Supports D p (γ t) := (hT_supports D p (γ t)).mp hsupp
      exact (hT_supports D (γ t) q').mpr (hDbill p t q' hstep0 hsupp0)
  have hT_infDist : ∀ x (S : Set (EuclideanSpace ℝ (Fin 2))),
      infDist (T x) (T '' S) = r⁻¹ * infDist x S := by
    intro x S
    by_cases hS : S.Nonempty
    · rw [Metric.infDist_eq_iInf, Metric.infDist_eq_iInf]
      let eS : S ≃ ↑(T '' S) :=
        { toFun := fun y => ⟨T y.1, Set.mem_image_of_mem T y.2⟩
          invFun := fun z => ⟨T.symm z.1, by
            rcases z.2 with ⟨y, hy, hyz⟩
            rw [← hyz, T.symm_apply_apply]
            exact hy⟩
          left_inv := fun y => Subtype.ext (T.symm_apply_apply y.1)
          right_inv := fun z => Subtype.ext (T.apply_symm_apply z.1) }
      have hinf1 : (⨅ y : ↑(T '' S), dist (T x) y.1) = ⨅ y : S, r⁻¹ * dist x y.1 :=
        (Equiv.iInf_congr eS (fun y => hT_dist x y.1)).symm
      rw [hinf1]
      exact (Real.mul_iInf_of_nonneg (inv_nonneg.mpr (le_of_lt hr_pos))
        (fun y : S => dist x y.1)).symm
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      simp [hS]
  have hT_collar : ∃ δ > 0, ∀ x ∈ interior (T '' Ω), infDist x (frontier (T '' Ω)) < δ →
      ∃ D, IsCaustic (T '' Ω) (T ∘ γ) D ∧ x ∈ frontier D := by
    rcases hcollar with ⟨δ, hδ, hcol⟩
    refine ⟨r⁻¹ * δ, mul_pos (inv_pos.mpr hr_pos) hδ, ?_⟩
    intro x' hx' hdist'
    let x := T.symm x'
    have hx'_eq : x' = T x := (T.apply_symm_apply x').symm
    rw [hx'_eq] at hx' hdist' ⊢
    have hx : x ∈ interior Ω := by
      rw [← hT_int] at hx'
      rcases hx' with ⟨y, hy, hyx⟩
      exact T.injective hyx ▸ hy
    have hdist : infDist x (frontier Ω) < δ := by
      rw [← hT_fr, hT_infDist] at hdist'
      exact (mul_lt_mul_iff_right₀ (inv_pos.mpr hr_pos)).mp hdist'
    obtain ⟨D, hD, hxD⟩ := hcol x hx hdist
    refine ⟨T '' D, hT_caustic D hD, ?_⟩
    rw [← hT_fr]
    exact Set.mem_image_of_mem T hxD
  exact ⟨T, hT_x0, hT_γ0, hT_sym, hT_comp, hT_strict, h0_int, hT_smooth, hT_collar⟩

private lemma center_mem_interior_of_central_symm
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (c : EuclideanSpace ℝ (Fin 2))
    (hconv : Convex ℝ Ω) (hne : (interior Ω).Nonempty)
    (hsym : ∀ x, x ∈ Ω ↔ 2 • c - x ∈ Ω) :
    c ∈ interior Ω := by
  let R : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.neg _).trans (Homeomorph.addLeft (2 • c))
  have hR_apply : ∀ x, R x = 2 • c - x := fun x => by
    change 2 • c + -x = 2 • c - x; rw [sub_eq_add_neg]
  have hR_img : R '' Ω = Ω := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hR_apply]
      exact (hsym x).mp hx
    · intro hy
      refine ⟨2 • c - y, (hsym y).mp hy, ?_⟩
      rw [hR_apply]
      abel
  obtain ⟨y, hy⟩ := hne
  have hy' : 2 • c - y ∈ interior Ω := by
    have hmem : R y ∈ R '' interior Ω := Set.mem_image_of_mem R hy
    rw [R.image_interior Ω, hR_img] at hmem
    rwa [hR_apply] at hmem
  have hint_conv : Convex ℝ (interior Ω) := hconv.interior
  have hmid := hint_conv hy hy' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hceq : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (2 • c - y) = c := by
    ext i; simp [two_nsmul]; ring
  rwa [hceq] at hmid

/-- Origin-symmetric normalized Birkhoff conjecture: every compact strictly convex
integrable billiard table normalized with `0 ∈ interior Ω`, `γ 0 = (1, 0)`, and central
symmetry about the origin (`∀ x, x ∈ Ω ↔ -x ∈ Ω`) is an ellipse. -/
def H1 : Prop :=
  ∀ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
    IsCompact Ω → StrictConvex ℝ Ω →
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Ω →
    γ 0 = WithLp.toLp 2 ![1, 0] →
    (∀ x, x ∈ Ω ↔ -x ∈ Ω) →
    SmoothBoundary γ (frontier Ω) →
    (∃ δ > 0, ∀ x ∈ interior Ω, infDist x (frontier Ω) < δ →
      ∃ D, IsCaustic Ω γ D ∧ x ∈ frontier D) →
    ∃ A : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      Ω = A '' closedBall 0 1

/-- Central symmetry of normalized integrable billiard tables: every compact strictly convex
integrable billiard table normalized with `0 ∈ interior Ω` and `γ 0 = (1, 0)` is centrally
symmetric about some point `c`. -/
def H2 : Prop :=
  ∀ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
    IsCompact Ω → StrictConvex ℝ Ω →
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Ω →
    γ 0 = WithLp.toLp 2 ![1, 0] →
    SmoothBoundary γ (frontier Ω) →
    (∃ δ > 0, ∀ x ∈ interior Ω, infDist x (frontier Ω) < δ →
      ∃ D, IsCaustic Ω γ D ∧ x ∈ frontier D) →
    ∃ c : EuclideanSpace ℝ (Fin 2), ∀ x, x ∈ Ω ↔ 2 • c - x ∈ Ω

theorem main : H1 → H2 → type_of% @OMA.S_wp_birkhoff.main := by
  intro h1 h2 Ω γ hcomp hstrict hne hsmooth hcollar
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨T₁, _, hT₁γ0, _, hT₁comp, hT₁strict, hT₁0, hT₁smooth, hT₁collar⟩ :=
    similarity_transform Ω γ x₀ hx₀ hcomp hstrict hsmooth hcollar
  obtain ⟨c₁, hc₁⟩ := h2 (T₁ '' Ω) (T₁ ∘ γ) hT₁comp hT₁strict hT₁0 hT₁γ0 hT₁smooth hT₁collar
  -- Pull back the symmetry center `c₁` of `T₁ '' Ω` to a center `c` of `Ω`
  let c : EuclideanSpace ℝ (Fin 2) := T₁.symm c₁
  have hc_sym : ∀ x, x ∈ Ω ↔ 2 • c - x ∈ Ω := by
    intro x
    have hmap : T₁ (2 • c - x) = 2 • c₁ - T₁ x := by
      have hL : 2 • c - x = AffineMap.lineMap x c (2 : ℝ) := by
        rw [AffineMap.lineMap_apply_module]; ext i; simp [two_nsmul]; ring
      have hR : 2 • c₁ - T₁ x = AffineMap.lineMap (T₁ x) c₁ (2 : ℝ) := by
        rw [AffineMap.lineMap_apply_module]; ext i; simp [two_nsmul]; ring
      rw [hL, hR]
      have hc1 : T₁ c = c₁ := T₁.apply_symm_apply c₁
      have hlm := T₁.toAffineMap.apply_lineMap x c (2 : ℝ)
      change T₁ (AffineMap.lineMap x c (2 : ℝ)) = AffineMap.lineMap (T₁ x) (T₁ c) (2 : ℝ) at hlm
      rwa [hc1] at hlm
    constructor
    · intro hx
      have hmem := (hc₁ (T₁ x)).mp (Set.mem_image_of_mem T₁ hx)
      rw [← hmap] at hmem
      rcases hmem with ⟨y, hy, hyx⟩
      exact T₁.injective hyx ▸ hy
    · intro hx
      have hmem : 2 • c₁ - T₁ x ∈ T₁ '' Ω := hmap ▸ Set.mem_image_of_mem T₁ hx
      have hx' := (hc₁ (T₁ x)).mpr hmem
      rcases hx' with ⟨y, hy, hyx⟩
      exact T₁.injective hyx ▸ hy
  have hc_int : c ∈ interior Ω :=
    center_mem_interior_of_central_symm Ω c hstrict.convex ⟨x₀, hx₀⟩ hc_sym
  obtain ⟨T₂, _, hT₂γ0, hT₂sym, hT₂comp, hT₂strict, hT₂0, hT₂smooth, hT₂collar⟩ :=
    similarity_transform Ω γ c hc_int hcomp hstrict hsmooth hcollar
  have hΩ₂_sym : ∀ y, y ∈ T₂ '' Ω ↔ -y ∈ T₂ '' Ω := by
    intro y
    let x := T₂.symm y
    have hy : y = T₂ x := (T₂.apply_symm_apply y).symm
    rw [hy]
    constructor
    · rintro ⟨z, hz, hzx⟩
      have hx : x ∈ Ω := T₂.injective hzx ▸ hz
      have h2cx : 2 • c - x ∈ Ω := (hc_sym x).mp hx
      exact ⟨2 • c - x, h2cx, hT₂sym x⟩
    · rintro ⟨z, hz, hzx⟩
      have hz_eq : z = 2 • c - x := T₂.injective (hzx.trans (hT₂sym x).symm)
      have hx : x ∈ Ω := (hc_sym x).mpr (hz_eq ▸ hz)
      exact Set.mem_image_of_mem T₂ hx
  obtain ⟨A₂, hA₂⟩ :=
    h1 (T₂ '' Ω) (T₂ ∘ γ) hT₂comp hT₂strict hT₂0 hT₂γ0 hΩ₂_sym hT₂smooth hT₂collar
  refine ⟨A₂.trans T₂.symm, ?_⟩
  ext x
  constructor
  · intro hx
    have hmem : T₂ x ∈ A₂ '' closedBall 0 1 := hA₂ ▸ Set.mem_image_of_mem T₂ hx
    rcases hmem with ⟨u, hu, hu_eq⟩
    refine ⟨u, hu, ?_⟩
    change T₂.symm (A₂ u) = x
    rw [hu_eq, T₂.symm_apply_apply]
  · rintro ⟨u, hu, rfl⟩
    change T₂.symm (A₂ u) ∈ Ω
    have hmem : A₂ u ∈ T₂ '' Ω := hA₂.symm ▸ Set.mem_image_of_mem A₂ hu
    rcases hmem with ⟨y, hy, hy_eq⟩
    rw [← hy_eq, T₂.symm_apply_apply]
    exact hy

end OMA.R_wp_birkhoff_R2
