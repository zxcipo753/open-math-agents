import OMAReductions.R_wp_cartan_hadamard_conjecture_R1_H1_R1

/-!
# Constant metrics: reduction to the identity metric

Step `R1.H1.R1.H2` is the sharp isoperimetric inequality for a spatially constant metric
`g.tensor x = G` on `R^n` (2 <= n <= 4), for bounded measurable sets that are not `G`-balls.

This file proves that the matrix `G` can be normalised to the identity. Write
`G = Bᵀ B` with `B = √G` (continuous functional calculus), so `det B = √(det G) > 0`, and let
`T` be the linear isomorphism `u ↦ B u`. Then, for every measurable `A`:

* `metricPair g x u u = |T u|²`, so `T` maps `G`-balls onto Euclidean balls and back;
* `metricVolume g A = √(det G) · vol A = vol (T '' A)` (Haar measure of a linear image);
* `perimeter g A = perimeter 1 (T '' A)`. An admissible field `X` for `g` corresponds to
  the admissible field `Y = T ∘ X ∘ T⁻¹` for the identity metric. Its divergence is the trace
  of `DY (T x) = T ∘ DX x ∘ T⁻¹`, so `div Y (T x) = div X x` (`LinearMap.trace_conj'`). The
  change of variables `∫_{T A} f = |det T| ∫_A f ∘ T` then matches the two divergence integrals
  exactly, with the constant density `√(det G)` of `g`.

The non-ball sets, the boundedness, measurability, volume positivity and finite perimeter
hypotheses all transfer along `T`. What remains is the sharp isoperimetric inequality for the
identity metric (the variational De Giorgi perimeter of Lebesgue-measurable sets), split as:

* `H1`: the planar case `n = 2`;
* `H2`: the cases `n = 3, 4`.
-/

open MeasureTheory OMA.S_wp_cartan_hadamard_conjecture
open scoped BigOperators ContDiff ENNReal

namespace OMA.R_wp_cartan_hadamard_conjecture_R1_H1_R1_H2_R1

/-- Coordinate divergence of a vector field. -/
private noncomputable def dv {n : ℕ} (F : Vector n → Vector n) (x : Vector n) : ℝ :=
  ∑ i, coordinateDerivative i (fun y => F y i) x

private lemma coord_fderiv {n : ℕ} (F : Vector n → Vector n) (x : Vector n)
    (hF : DifferentiableAt ℝ F x) (i : Fin n) (v : Vector n) :
    fderiv ℝ (fun y => F y i) x v = fderiv ℝ F x v i := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := F x)).comp x hF.hasFDerivAt
  rw [show (fun y => F y i) = (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ F from rfl, h.fderiv]
  rfl

private lemma dv_eq_trace {n : ℕ} (F : Vector n → Vector n) (x : Vector n)
    (hF : DifferentiableAt ℝ F x) :
    dv F x = LinearMap.trace ℝ (Vector n) (fderiv ℝ F x : Vector n →ₗ[ℝ] Vector n) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  unfold dv coordinateDerivative Matrix.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coord_fderiv F x hF, Matrix.diag_apply, LinearMap.toMatrix_apply]
  simp

private lemma dv_conj {n : ℕ} (T : Vector n ≃L[ℝ] Vector n) (X : Vector n → Vector n)
    (hX : Differentiable ℝ X) (x : Vector n) :
    dv (fun y => T (X (T.symm y))) (T x) = dv X x := by
  have hd : HasFDerivAt (fun y => T (X (T.symm y)))
      ((T : Vector n →L[ℝ] Vector n).comp
        ((fderiv ℝ X x).comp (T.symm : Vector n →L[ℝ] Vector n))) (T x) := by
    have h1 : HasFDerivAt X (fderiv ℝ X x) (T.symm (T x)) := by
      rw [T.symm_apply_apply]; exact (hX x).hasFDerivAt
    exact (T : Vector n →L[ℝ] Vector n).hasFDerivAt.comp (T x)
      (h1.comp (T x) (T.symm : Vector n →L[ℝ] Vector n).hasFDerivAt)
  rw [dv_eq_trace _ _ hd.differentiableAt, dv_eq_trace _ _ (hX x), hd.fderiv]
  rw [← LinearMap.trace_conj' (fderiv ℝ X x : Vector n →ₗ[ℝ] Vector n) T.toLinearEquiv]
  rfl

private lemma dv_const_mul {n : ℕ} (c : ℝ) (X : Vector n → Vector n)
    (hX : Differentiable ℝ X) (x : Vector n) :
    ∑ i, coordinateDerivative i (fun y => c * X y i) x = c * dv X x := by
  unfold dv coordinateDerivative
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : DifferentiableAt ℝ (fun y => X y i) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt).comp x (hX x)
  rw [fderiv_const_mul hi]
  rfl


private lemma integral_transfer {n : ℕ} (g g' : MetricTensor n) (T : Vector n ≃L[ℝ] Vector n)
    (hvg : ∀ x, volumeDensity g x = |(T : Vector n →L[ℝ] Vector n).det|)
    (hvg' : ∀ y, volumeDensity g' y = 1)
    (A : Set (Vector n)) (hA : MeasurableSet A) (X : Vector n → Vector n)
    (hX : Differentiable ℝ X) :
    (∫ x in A, ∑ i, coordinateDerivative i (fun y => volumeDensity g y * X y i) x) =
      ∫ y in T '' A, ∑ i, coordinateDerivative i
        (fun z => volumeDensity g' z * (fun w => T (X (T.symm w))) z i) y := by
  have hR : ∀ y, (∑ i, coordinateDerivative i
        (fun z => volumeDensity g' z * (fun w => T (X (T.symm w))) z i) y) =
        dv (fun w => T (X (T.symm w))) y := by
    intro y
    unfold dv
    simp only [hvg', one_mul]
  have hL : ∀ x, (∑ i, coordinateDerivative i (fun y => volumeDensity g y * X y i) x) =
      |(T : Vector n →L[ℝ] Vector n).det| * dv X x := by
    intro x
    simp only [hvg]
    exact dv_const_mul _ X hX x
  simp only [hR, hL]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hA (f := ⇑T)
    (f' := fun _ => (T : Vector n →L[ℝ] Vector n))
    (fun x _ => (T : Vector n →L[ℝ] Vector n).hasFDerivAt.hasFDerivWithinAt)
    T.injective.injOn]
  refine setIntegral_congr_fun hA fun x _ => ?_
  simp only [smul_eq_mul]
  rw [dv_conj T X hX x]

private lemma perimeter_transfer {n : ℕ} (g g' : MetricTensor n) (T : Vector n ≃L[ℝ] Vector n)
    (hvg : ∀ x, volumeDensity g x = |(T : Vector n →L[ℝ] Vector n).det|)
    (hvg' : ∀ y, volumeDensity g' y = 1)
    (hpair : ∀ x y u, metricPair g' y (T u) (T u) = metricPair g x u u)
    (A : Set (Vector n)) (hA : MeasurableSet A) :
    perimeter g A = perimeter g' (T '' A) := by
  unfold perimeter
  congr 1
  ext r
  constructor
  · rintro ⟨X, hXs, hXc, hXn, rfl⟩
    refine ⟨fun w => T (X (T.symm w)), ?_, ?_, ?_, ?_⟩
    · exact T.contDiff.comp (hXs.comp T.symm.contDiff)
    · exact (hXc.comp_homeomorph T.symm.toHomeomorph).comp_left (g := T) (map_zero T)
    · intro y
      rw [hpair (T.symm y)]
      exact hXn _
    · rw [integral_transfer g g' T hvg hvg' A hA X (hXs.differentiable (by simp))]
  · rintro ⟨Y, hYs, hYc, hYn, rfl⟩
    refine ⟨fun x => T.symm (Y (T x)), ?_, ?_, ?_, ?_⟩
    · exact T.symm.contDiff.comp (hYs.comp T.contDiff)
    · exact (hYc.comp_homeomorph T.toHomeomorph).comp_left (g := T.symm) (map_zero T.symm)
    · intro x
      rw [← hpair x (T x), T.apply_symm_apply]
      exact hYn _
    · have hXd : Differentiable ℝ (fun x => T.symm (Y (T x))) :=
        (T.symm.contDiff.comp (hYs.comp T.contDiff)).differentiable (by simp)
      rw [integral_transfer g g' T hvg hvg' A hA _ hXd]
      congr 2
      ext w
      simp

private lemma volume_transfer {n : ℕ} (T : Vector n ≃L[ℝ] Vector n) (A : Set (Vector n)) :
    volume (T '' A) = ENNReal.ofReal |(T : Vector n →L[ℝ] Vector n).det| * volume A :=
  Measure.addHaar_image_linearMap volume (T : Vector n →ₗ[ℝ] Vector n) A


open scoped MatrixOrder in
private lemma exists_sqrt_factor {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, G = B.transpose * B ∧ B.det = Real.sqrt G.det := by
  have h0 : 0 ≤ G := Matrix.nonneg_iff_posSemidef.mpr hG.posSemidef
  refine ⟨CFC.sqrt G, ?_, ?_⟩
  · have hs : IsSelfAdjoint (CFC.sqrt G) := (CFC.sqrt_nonneg G).isSelfAdjoint
    have ht : (CFC.sqrt G).transpose = CFC.sqrt G := by
      have := hs.star_eq
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
    rw [ht, CFC.sqrt_mul_sqrt_self G h0]
  · rw [hG.posSemidef.det_sqrt, RCLike.sqrt_real]

private lemma toLin_coord {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (u : Vector n) (k : Fin n) :
    (Matrix.toLin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis B u) k = ∑ j, B k j * u j := by
  simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma pair_factor {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (u : Vector n) :
    (∑ i, ∑ j, u i * (B.transpose * B) i j * u j) =
      ∑ k, (∑ i, B k i * u i) * (∑ j, B k j * u j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma pair_one {n : ℕ} (g : MetricTensor n) (hg : ∀ x, g.tensor x = 1)
    (y v : Vector n) : metricPair g y v v = ∑ k, v k * v k := by
  unfold metricPair
  simp [hg, Matrix.one_apply]


def H1 : Prop :=
  ∀ (n : ℕ) (g : MetricTensor n), n = 2 →
    (∀ x, g.tensor x = 1) →
    ∀ A : Set (Vector n), MeasurableSet A → Bornology.IsBounded A →
      0 < volume A → 0 < metricVolume g A → perimeter g A < ⊤ →
      ¬ (∃ (x₀ : Vector n) (R : ℝ), 0 < R ∧
        (A = {x : Vector n | metricPair g x₀ (x - x₀) (x - x₀) < R ^ 2} ∨
          A = {x : Vector n | metricPair g x₀ (x - x₀) (x - x₀) ≤ R ^ 2})) →
      (n : ℝ≥0∞) ^ n * volume (Metric.ball (0 : Vector n) 1) *
        metricVolume g A ^ (n - 1) ≤ perimeter g A ^ n

def H2 : Prop :=
  ∀ (n : ℕ) (g : MetricTensor n), 3 ≤ n → n ≤ 4 →
    (∀ x, g.tensor x = 1) →
    ∀ A : Set (Vector n), MeasurableSet A → Bornology.IsBounded A →
      0 < volume A → 0 < metricVolume g A → perimeter g A < ⊤ →
      ¬ (∃ (x₀ : Vector n) (R : ℝ), 0 < R ∧
        (A = {x : Vector n | metricPair g x₀ (x - x₀) (x - x₀) < R ^ 2} ∨
          A = {x : Vector n | metricPair g x₀ (x - x₀) (x - x₀) ≤ R ^ 2})) →
      (n : ℝ≥0∞) ^ n * volume (Metric.ball (0 : Vector n) 1) *
        metricVolume g A ^ (n - 1) ≤ perimeter g A ^ n

theorem main : H1 → H2 → OMA.R_wp_cartan_hadamard_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 n g hn2 hn4 hconst A hmeas hbdd hvol hmvol hperim hnotball
  obtain ⟨G, hG⟩ := hconst
  have hGpd : G.PosDef := hG 0 ▸ g.posDef 0
  obtain ⟨B, hBG, hBdet⟩ := exists_sqrt_factor G hGpd
  let T₀ : Vector n →ₗ[ℝ] Vector n :=
    Matrix.toLin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis B
  have hdetT₀ : LinearMap.det T₀ = Real.sqrt G.det := by
    rw [LinearMap.det_toLin]
    exact hBdet
  have hpos : 0 < Real.sqrt G.det := Real.sqrt_pos.mpr hGpd.det_pos
  let T : Vector n ≃L[ℝ] Vector n :=
    (LinearMap.equivOfDetNeZero T₀ (by rw [hdetT₀]; exact hpos.ne')).toContinuousLinearEquiv
  have hTapp : ∀ u, T u = T₀ u := fun _ => rfl
  have hTdet : (T : Vector n →L[ℝ] Vector n).det = Real.sqrt G.det := hdetT₀
  let g' : MetricTensor n := ⟨fun _ => 1, fun _ _ => contDiff_const, fun _ => Matrix.PosDef.one⟩
  have hg' : ∀ x, g'.tensor x = 1 := fun _ => rfl
  have hvg : ∀ x, volumeDensity g x = |(T : Vector n →L[ℝ] Vector n).det| := by
    intro x
    rw [hTdet, abs_of_pos hpos]
    unfold volumeDensity
    rw [hG x]
  have hvg' : ∀ y, volumeDensity g' y = 1 := by
    intro y
    unfold volumeDensity
    simp [hg']
  have hpair : ∀ x y u, metricPair g' y (T u) (T u) = metricPair g x u u := by
    intro x y u
    rw [pair_one g' hg']
    unfold metricPair
    rw [hG x, hBG, pair_factor]
    simp only [hTapp, T₀, toLin_coord]
  have hvolT := volume_transfer T A
  have hmv : metricVolume g' (T '' A) = metricVolume g A := by
    unfold metricVolume
    simp only [hvg', hvg, setLIntegral_const]
    rw [hvolT]
    simp
  have hper : perimeter g A = perimeter g' (T '' A) :=
    perimeter_transfer g g' T hvg hvg' hpair A hmeas
  have hmeas' : MeasurableSet (T '' A) :=
    hmeas.image_of_continuousOn_injOn T.continuous.continuousOn T.injective.injOn
  have hbdd' : Bornology.IsBounded (T '' A) :=
    (T : Vector n →L[ℝ] Vector n).lipschitz.isBounded_image hbdd
  have hvol' : 0 < volume (T '' A) := by
    rw [hvolT]
    refine ENNReal.mul_pos ?_ hvol.ne'
    rw [hTdet, abs_of_pos hpos]
    exact (ENNReal.ofReal_pos.mpr hpos).ne'
  have hmvol' : 0 < metricVolume g' (T '' A) := hmv ▸ hmvol
  have hperim' : perimeter g' (T '' A) < ⊤ := hper ▸ hperim
  have hnotball' : ¬ (∃ (x₀ : Vector n) (R : ℝ), 0 < R ∧
      (T '' A = {x : Vector n | metricPair g' x₀ (x - x₀) (x - x₀) < R ^ 2} ∨
        T '' A = {x : Vector n | metricPair g' x₀ (x - x₀) (x - x₀) ≤ R ^ 2})) := by
    rintro ⟨y₀, R, hR, hcase⟩
    apply hnotball
    refine ⟨T.symm y₀, R, hR, ?_⟩
    have key : ∀ x, metricPair g' y₀ (T x - y₀) (T x - y₀) =
        metricPair g (T.symm y₀) (x - T.symm y₀) (x - T.symm y₀) := by
      intro x
      rw [← hpair (T.symm y₀) y₀ (x - T.symm y₀), map_sub, T.apply_symm_apply]
    have memA : ∀ x, x ∈ A ↔ T x ∈ T '' A := fun x => T.injective.mem_set_image.symm
    rcases hcase with h | h
    · left
      ext x
      rw [memA, h]
      simp only [Set.mem_ofPred_eq]
      rw [key]
    · right
      ext x
      rw [memA, h]
      simp only [Set.mem_ofPred_eq]
      rw [key]
  by_cases hn : n = 2
  · have h := h1 n g' hn hg' (T '' A) hmeas' hbdd' hvol' hmvol' hperim' hnotball'
    rwa [hmv, ← hper] at h
  · have h := h2 n g' (by omega) hn4 hg' (T '' A) hmeas' hbdd' hvol' hmvol' hperim' hnotball'
    rwa [hmv, ← hper] at h

end OMA.R_wp_cartan_hadamard_conjecture_R1_H1_R1_H2_R1
