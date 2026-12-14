import OMAStatements.S_arxiv_2001_09137

namespace OMA.R_arxiv_2001_09137_R1

open OMA.S_arxiv_2001_09137 Filter MeasureTheory
open scoped Topology ENNReal

universe u

/-- Pathwise control of the oscillation across all small radii.
No candidate for the limiting content is specified. -/
def H1 : Prop :=
  ∀ d : ℕ, (d = 2 ∨ d = 3) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (L : Ω → Space d → ℝ),
    (∀ᵐ ω ∂P, Integrable (L ω) ∧ ∀ᵐ x ∂volume, 0 ≤ L ω x) →
    (∀ f : Space d → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      Measurable (fun ω => Real.exp (-(∫ x, f x * L ω x))) ∧
      ∃ v : Space d → ℝ, ContDiff ℝ 2 v ∧ (∀ x, 0 ≤ v x) ∧
        Tendsto v (Bornology.cobounded (Space d)) (𝓝 0) ∧
        (∀ x, laplace v x = (v x)^2 - 2 * f x) ∧
        (∫ ω, Real.exp (-(∫ x, f x * L ω x)) ∂P) = Real.exp (-v 0)) →
    ∀ᵐ ω ∂P,
      let V := fun s : ℝ => ENNReal.ofReal (Real.rpow s (boundaryExponent d - 2)) *
        boundaryNeighborhoodVolume (L ω) s
      (∀ᶠ s in atTop, V s ≠ ⊤) ∧ Cauchy (map (fun s => (V s).toReal) atTop)

/-- Calibration at integer scales in probability, using only the occupation
density. The constant is uniform over realizations of the law. -/
def H2 : Prop :=
  ∀ d : ℕ, (d = 2 ∨ d = 3) → ∃ c : ℝ, 0 < c ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (L : Ω → Space d → ℝ),
    (∀ᵐ ω ∂P, Integrable (L ω) ∧ ∀ᵐ x ∂volume, 0 ≤ L ω x) →
    (∀ f : Space d → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      Measurable (fun ω => Real.exp (-(∫ x, f x * L ω x))) ∧
      ∃ v : Space d → ℝ, ContDiff ℝ 2 v ∧ (∀ x, 0 ≤ v x) ∧
        Tendsto v (Bornology.cobounded (Space d)) (𝓝 0) ∧
        (∀ x, laplace v x = (v x)^2 - 2 * f x) ∧
        (∫ ω, Real.exp (-(∫ x, f x * L ω x)) ∂P) = Real.exp (-v 0)) →
    TendstoInMeasure P (fun (n : ℕ) ω =>
      (ENNReal.ofReal (Real.rpow (n : ℝ) (boundaryExponent d - 2)) *
        boundaryNeighborhoodVolume (L ω) n).toReal - c * boundaryMassApprox (L ω) n)
      atTop (fun _ => (0 : ℝ))

/-- Use two extractions so the calibration error and the approximating
mass converge on the same sample paths and the same sequence of scales. -/
lemma identify {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (V : ℝ → Ω → ℝ≥0∞) (A : ℝ → Ω → ℝ) (B : Ω → ℝ) (c : ℝ)
    (hv : ∀ᵐ ω ∂P, (∀ᶠ s in atTop, V s ω ≠ ⊤) ∧
      Cauchy (map (fun s => (V s ω).toReal) atTop))
    (he : TendstoInMeasure P (fun (n : ℕ) ω => (V n ω).toReal - c * A n ω)
      atTop (fun _ => (0 : ℝ)))
    (ha : TendstoInMeasure P A atTop B) :
    ∀ᵐ ω ∂P, Tendsto (fun s => V s ω) atTop (𝓝 (ENNReal.ofReal (c * B ω))) := by
  obtain ⟨u, hu, eu⟩ := he.exists_seq_tendsto_ae
  have hs : Tendsto (fun n => (u n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop
  obtain ⟨v, hvs, av⟩ := (ha.comp hs).exists_seq_tendsto_ae
  filter_upwards [hv, eu, av] with ω hω h₁ h₂
  obtain ⟨b, hb⟩ := CompleteSpace.complete hω.2
  have lim : Tendsto (fun s => (V s ω).toReal) atTop (𝓝 b) := hb
  have err := h₁.comp hvs.tendsto_atTop
  have cal : Tendsto (fun j => (V (u (v j)) ω).toReal) atTop (𝓝 (c * B ω)) := by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      err.add (h₂.const_mul c)
  have eq := tendsto_nhds_unique (lim.comp (hs.comp hvs.tendsto_atTop)) cal
  rw [← eq]
  apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp lim).congr'
  filter_upwards [hω.1] with s hs'
  exact ENNReal.ofReal_toReal hs'

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2001_09137.main := by
  intro osc calib d hd
  obtain ⟨c, hc, hc'⟩ := calib d hd
  refine ⟨c, hc, ?_⟩
  intro Ω _ P _ L B law _ hB
  classical
  -- Tag a measurable exceptional set before passing to the profile law.
  -- This keeps the null set visible even for a non-complete probability space.
  obtain ⟨N, hN, mN, pN⟩ := exists_measurable_superset_of_null (ae_iff.mp law.2.1)
  let q := fun ω => (L ω, decide (ω ∈ N))
  let X := Set.range q
  let g : Ω → X := fun ω => ⟨q ω, ω, rfl⟩
  let : MeasurableSpace X := MeasurableSpace.map g ‹MeasurableSpace Ω›
  have mg : Measurable g := measurable_iff_le_map.mpr le_rfl
  let Q := P.map g
  let : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map mg.aemeasurable
  let F : X → Space d → ℝ := fun z => z.val.1
  have good : ∀ᵐ z ∂Q, Integrable (F z) ∧ ∀ᵐ x ∂volume, 0 ≤ F z x := by
    let Z := {z : X | z.val.2 = true}
    have pre : g ⁻¹' Z = N := by ext ω; simp [Z, g, q]
    have mz : MeasurableSet Z := show MeasurableSet (g ⁻¹' Z) from pre.symm ▸ mN
    have pz : Q Z = 0 := (Measure.map_apply mg mz).trans (by rw [pre, pN])
    refine ae_iff.mpr (measure_mono_null ?_ pz)
    rintro ⟨_, ω, rfl⟩ hw
    exact show g ω ∈ Z from show ω ∈ g ⁻¹' Z from pre.symm ▸ hN hw
  have tests : ∀ f : Space d → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      Measurable (fun ω => Real.exp (-(∫ x, f x * F ω x))) ∧
      ∃ v : Space d → ℝ, ContDiff ℝ 2 v ∧ (∀ x, 0 ≤ v x) ∧
        Tendsto v (Bornology.cobounded (Space d)) (𝓝 0) ∧
        (∀ x, laplace v x = (v x)^2 - 2 * f x) ∧
        (∫ ω, Real.exp (-(∫ x, f x * F ω x)) ∂Q) = Real.exp (-v 0) := by
    intro f hf hfc hfn
    have m : Measurable (fun z => Real.exp (-(∫ x, f x * F z x))) := by
      have hm : Measurable (fun ω => Real.exp (-(∫ x, f x * L ω x))) :=
        ((hf.continuous.measurable.comp measurable_snd).mul law.1).stronglyMeasurable.integral_prod_right'.measurable.neg.exp
      exact fun _ hs => hm hs
    refine ⟨m, ?_⟩
    unfold Q
    rw [integral_map mg.aemeasurable m.aestronglyMeasurable]
    exact law.2.2 f hf hfc hfn
  apply identify (P := P) (fun s ω => ENNReal.ofReal (Real.rpow s (boundaryExponent d - 2)) *
    boundaryNeighborhoodVolume (L ω) s) (fun s ω => boundaryMassApprox (L ω) s)
    B c (ae_of_ae_map mg.aemeasurable (osc d hd X Q F good tests))
  · rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have h := tendstoInMeasure_iff_dist.mp (hc' X Q F good tests) ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) (fun n => Measure.le_map_apply mg.aemeasurable _)
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hB (ε / 2) (half_pos hε)) (fun _ => bot_le) ?_
  intro s
  apply measure_mono
  intro ω hw
  exact lt_of_lt_of_le (half_lt_self hε) (by simpa only [Set.mem_ofPred_eq, Real.dist_eq] using hw)

end OMA.R_arxiv_2001_09137_R1
