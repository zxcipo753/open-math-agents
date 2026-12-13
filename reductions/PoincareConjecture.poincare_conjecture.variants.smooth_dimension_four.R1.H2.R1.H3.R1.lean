import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H2_R1

/-!
# Removing a single exceptional point of smoothness

The two inputs concern different spaces. The first asks for a smooth identification
off a point of the given manifold. The second is an extension problem entirely on
the standard sphere. In coordinates on the punctured sphere, it asks whether a
diffeomorphism of ends agrees near infinity with a global diffeomorphism.

A translated pair of charts supplies the desired smooth germ at the exceptional
point. We extend its discrepancy with the punctured identification on the target
side, then prove smoothness in both directions for the corrected map.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H2_R1_H3_R1

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

private theorem matchCharts {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
    [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ N] (p : M) (q : N) :
    ∃ e : OpenPartialHomeomorph M N, p ∈ e.source ∧ e p = q ∧
      (∀ x ∈ e.source, ContMDiffAt (𝓡 4) (𝓡 4) ∞ e x) ∧
      ∀ y ∈ e.target, ContMDiffAt (𝓡 4) (𝓡 4) ∞ e.symm y := by
  let a := chartAt (EuclideanSpace ℝ (Fin 4)) p
  let b := chartAt (EuclideanSpace ℝ (Fin 4)) q
  let v := b q - a p
  let t := (Homeomorph.addRight v).toOpenPartialHomeomorph
  have hp : p ∈ a.source := mem_chart_source _ _
  have hq : q ∈ b.source := mem_chart_source _ _
  have shift : t (a p) = b q := by
    change a p + (b q - a p) = b q
    abel
  refine ⟨a.trans (t.trans b.symm), ?_, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    exact ⟨hp, mem_univ _, show t (a p) ∈ b.target from shift.symm ▸ b.map_source hq⟩
  · rw [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.trans_apply, shift]
    exact b.left_inv hq
  · intro x hx
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source] at hx
    have ha : ContMDiffAt (𝓡 4) (𝓡 4) ∞ a x :=
      contMDiffOn_chart.contMDiffAt (a.open_source.mem_nhds hx.1)
    have ht : ContMDiffAt (𝓡 4) (𝓡 4) ∞ t (a x) := by
      change ContMDiffAt (𝓡 4) (𝓡 4) ∞ (fun w : (EuclideanSpace ℝ (Fin 4)) => w + v) (a x)
      exact contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.add contDiffAt_const)
    have hb : ContMDiffAt (𝓡 4) (𝓡 4) ∞ b.symm (t (a x)) :=
      contMDiffOn_chart_symm.contMDiffAt (b.open_target.mem_nhds hx.2.2)
    exact (hb.comp (a x) ht).comp x ha
  · intro y hy
    rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.trans_target] at hy
    have hb : ContMDiffAt (𝓡 4) (𝓡 4) ∞ b y :=
      contMDiffOn_chart.contMDiffAt (b.open_source.mem_nhds hy.1.1)
    have ht : ContMDiffAt (𝓡 4) (𝓡 4) ∞ t.symm (b y) := by
      change ContMDiffAt (𝓡 4) (𝓡 4) ∞ (fun w : (EuclideanSpace ℝ (Fin 4)) => w + -v) (b y)
      exact contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.add contDiffAt_const)
    have ha : ContMDiffAt (𝓡 4) (𝓡 4) ∞ a.symm (t.symm (b y)) :=
      contMDiffOn_chart_symm.contMDiffAt (a.open_target.mem_nhds hy.2)
    exact (ha.comp (b y) ht).comp y hb

/-- Agreement of a homeomorphism with a local chart near a point also identifies
the inverse germ. This uses only continuity of the local inverse. -/
private theorem inverseGerm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) (e : OpenPartialHomeomorph X Y) {p : X} (hp : p ∈ e.source)
    (h : (f : X → Y) =ᶠ[𝓝 p] e) :
    (f.symm : Y → X) =ᶠ[𝓝 (e p)] e.symm := by
  have ht : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    simpa only [e.left_inv hp] using (e.symm.continuousAt (e.map_source hp)).tendsto
  filter_upwards [ht.eventually h, e.eventually_right_inverse (e.map_source hp)] with y hy hi
  apply f.injective
  rw [f.apply_symm_apply]
  exact (hy.trans hi).symm

/-- Smooth standardness after deleting one point. The homeomorphism records
the matching of the deleted points without imposing any derivative there. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M] [CompactSpace M] [SecondCountableTopology M],
    (M ≃ₜ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) →
    ∃ (p : M) (h : M ≃ₜ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)),
      (∀ x, x ≠ p → ContMDiffAt (𝓡 4) (𝓡 4) ∞ h x) ∧
      ∀ y, y ≠ h p → ContMDiffAt (𝓡 4) (𝓡 4) ∞ h.symm y

/-- Extend a punctured smooth germ fixing the pole to a self-homeomorphism
smooth in both directions away from the pole. Agreement is only local. -/
def H2 : Prop :=
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1
  ∀ (q : S) (u : OpenPartialHomeomorph S S), q ∈ u.source → u q = q →
    (∀ y ∈ u.source, y ≠ q → ContMDiffAt (𝓡 4) (𝓡 4) ∞ u y) →
    (∀ z ∈ u.target, z ≠ q → ContMDiffAt (𝓡 4) (𝓡 4) ∞ u.symm z) →
    ∃ d : S ≃ₜ S, (d : S → S) =ᶠ[𝓝 q] u ∧
      (∀ y, y ≠ q → ContMDiffAt (𝓡 4) (𝓡 4) ∞ d y) ∧
      ∀ z, z ≠ q → ContMDiffAt (𝓡 4) (𝓡 4) ∞ d.symm z

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H2_R1.H3 := by
  intro punctured extend M _ _ _ _ _ _ hM
  obtain ⟨p, h, hh, hk⟩ := punctured M hM
  obtain ⟨e, hp, he, hs, ht⟩ := matchCharts p (h p)
  let u := h.symm.toOpenPartialHomeomorph.trans e
  have hu : h p ∈ u.source := by
    change h p ∈ Set.univ ∧ h.symm (h p) ∈ e.source
    exact ⟨mem_univ _, by simpa only [h.symm_apply_apply] using hp⟩
  have fixu : u (h p) = h p := by
    change e (h.symm (h p)) = h p
    rw [h.symm_apply_apply, he]
  have su : ∀ y ∈ u.source, y ≠ h p → ContMDiffAt (𝓡 4) (𝓡 4) ∞ u y := by
    intro y hy hne
    have hy' : h.symm y ∈ e.source := by
      unfold u at hy
      rw [OpenPartialHomeomorph.trans_source] at hy
      exact hy.2
    exact (hs _ hy').comp y (hk _ hne)
  have tu : ∀ z ∈ u.target, z ≠ h p → ContMDiffAt (𝓡 4) (𝓡 4) ∞ u.symm z := by
    intro z hz hne
    have hz' : z ∈ e.target := by
      unfold u at hz
      rw [OpenPartialHomeomorph.trans_target] at hz
      exact hz.1
    have hn : e.symm z ≠ p := by
      intro hf
      exact hne ((e.right_inv hz').symm.trans ((congrArg e hf).trans he))
    exact (hh _ hn).comp z (ht _ hz')
  obtain ⟨d, hd, sd, td⟩ := extend (h p) u hu fixu su tu
  have fixd : d (h p) = h p := hd.eq_of_nhds.trans fixu
  let f := h.trans d
  have germ : (f : M → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) =ᶠ[𝓝 p] e := by
    filter_upwards [h.continuous.continuousAt.tendsto.eventually hd] with x hx
    change d (h x) = e x
    exact hx.trans (congrArg e (h.symm_apply_apply x))
  have sf : ContMDiff (𝓡 4) (𝓡 4) ∞ f := by
    intro x
    by_cases hx : x = p
    · subst x
      exact (hs _ hp).congr_of_eventuallyEq germ
    exact (sd _ (h.injective.ne hx)).comp x (hh _ hx)
  have tf : ContMDiff (𝓡 4) (𝓡 4) ∞ f.symm := by
    intro y
    by_cases hy : y = h p
    · rw [hy, ← he]
      exact (ht _ (e.map_source hp)).congr_of_eventuallyEq (inverseGerm f e hp germ)
    have hn : d.symm y ≠ h p := by
      intro hf
      exact hy ((d.apply_symm_apply y).symm.trans ((congrArg d hf).trans fixd))
    exact (hk _ hn).comp y (td _ hy)
  let F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := ⟨f.toEquiv, sf, tf⟩
  exact ⟨F, F.contMDiff_toFun, fun x =>
    (F.mfderivToContinuousLinearEquiv (by simp) x).injective⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H2_R1_H3_R1
