import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H1.R1.H1.R1.H2.R1` of the one-sided small linear
Strichartz scattering step `NLSCritical.NLS_apriori.R1.H2.R1.H1.R1.H1.R1.H2` for the 3D
energy-critical defocusing NLS.

- `H1` (Energy conservation, two-time form): the energy of a `LocalSchwartzSolution` takes the
  same value at any two times of `[-l, l]`.
- `H2` (Forward Strichartz bootstrap estimate): for every energy level `E > 0` there are
  `δ₀ > 0` and `C₀ > 0` such that, on any forward window `[t₀, T]` on which the energy stays
  `≤ E + 1`, if the forward free evolution of `s.u t₀` has `L^10` spacetime integral `≤ δ₀`, then
  the bootstrap hypothesis `∫_{t₀}^{T} ∫ |u|^10 ≤ 2 C₀` improves to `∫_{t₀}^{T} ∫ |u|^10 ≤ C₀`.
- `main`: proved here, by
  * a continuity argument: `T ↦ ∫_{t₀}^{T} ∫ |u|^10` is continuous on `[t₀, l]` (from the local
    `L^10` integrability of the solution) and vanishes at `T = t₀`, so the bootstrap estimate of
    `H2` (with the energy bound propagated by `H1`) closes on the whole of `[t₀, l]`;
  * the time-reversal symmetry `u ↦ v`, `v t x = conj (u (-t) x)`, which maps local Schwartz
    solutions on `[-l, l]` to local Schwartz solutions on `[-l, l]`, preserves the energy, and
    intertwines the free evolution as `U τ (conj g) = conj (U (-τ) g)`; this turns the backward
    statement on `[-l, t₀]` into the forward statement on `[-t₀, l]`.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H2_R1

open MeasureTheory ComplexConjugate

/-- The free Schrödinger evolution, as in the statement of the target. -/
private noncomputable def Uf (t : ℝ) (g : EuclideanSpace ℝ (Fin 3) → ℂ) :
    EuclideanSpace ℝ (Fin 3) → ℂ :=
  FourierTransform.fourierInv (fun ξ =>
    Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
      FourierTransform.fourier g ξ)

-- ### Time reversal

private noncomputable def conjSchwartz (f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ where
  toFun := ⇑Complex.conjLIE ∘ ⇑f
  smooth' := Complex.conjLIE.contDiff.comp (f.smooth ⊤)
  decay' := fun k n => by
    obtain ⟨C, hC⟩ := f.decay' k n
    exact ⟨C, fun x => by
      rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left]
      exact hC x⟩

private lemma conjSchwartz_apply (f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) : conjSchwartz f x = conj (f x) := rfl

private lemma fderiv_conj (f : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y => conj (f y)) x =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f x) := by
  have h := Complex.conjCLE.comp_fderiv (f := f) (x := x)
  exact h

private lemma energy_conj (f : EuclideanSpace ℝ (Fin 3) → ℂ) :
    NLSCritical.energy (fun y => conj (f y)) = NLSCritical.energy f := by
  unfold NLSCritical.energy
  congr 1
  funext x
  simp only [fderiv_conj, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, Complex.norm_conj]

private noncomputable def rev {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l) :
    NLSCritical.LocalSchwartzSolution l where
  u := fun t x => conj (s.u (-t) x)
  smooth := by
    have hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (-p.1, p.2)) :=
      (contDiff_fst.neg).prodMk contDiff_snd
    have hmaps : Set.MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (-p.1, p.2))
        (Set.Icc (-l) l ×ˢ Set.univ) (Set.Icc (-l) l ×ˢ Set.univ) := fun p hp =>
      ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, trivial⟩
    have h := s.smooth.comp hm.contDiffOn hmaps
    refine (Complex.conjCLE.contDiff.comp_contDiffOn h).congr fun p _ => ?_
    simp [Function.uncurry]
  schwartz := fun t ht => by
    obtain ⟨f, hf⟩ := s.schwartz (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨conjSchwartz f, ?_⟩
    funext x
    rw [conjSchwartz_apply, ← hf]
  L10_loc := by
    have h := s.L10_loc.comp_neg
    rw [Set.neg_Icc, neg_neg] at h
    simpa only [Complex.norm_conj] using h
  C0H1 := by
    obtain ⟨v, hv⟩ := s.C0H1
    let L : (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) →L[ℝ] (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) :=
      ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3)) ℂ ℂ (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    refine ⟨⟨fun t => L.compLpL 2 volume (v (-t)),
      (L.compLpL 2 volume).continuous.comp (v.continuous.comp continuous_neg)⟩, fun t ht => ?_⟩
    have h1 := hv (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h2 := L.coeFn_compLpL (p := 2) (μ := volume) (v (-t))
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [ContinuousMap.coe_mk]
    rw [hx2, fderiv_conj, ← hx1]
    rfl
  solution := fun t ht x => by
    have hsol := s.solution (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x
    have hd : deriv (fun τ => conj (s.u (-τ) x)) t = conj (-deriv (fun τ => s.u τ x) (-t)) := by
      have e1 : deriv (fun τ => conj (s.u (-τ) x)) t =
          Complex.conjCLE (deriv (fun τ => s.u (-τ) x) t) := by
        have h := Complex.conjCLE.comp_fderiv (f := fun τ => s.u (-τ) x) (x := t)
        simp only [deriv]
        rw [show (fun τ => conj (s.u (-τ) x)) = ⇑Complex.conjCLE ∘ (fun τ => s.u (-τ) x) from
          funext fun τ => by simp, h]
        rfl
      rw [e1, Complex.conjCLE_apply, deriv_comp_neg (fun τ => s.u τ x) t]
    have hL : Laplacian.laplacian (fun y => conj (s.u (-t) y)) x =
        conj (Laplacian.laplacian (s.u (-t)) x) := by
      have h := InnerProductSpace.laplacian_CLE_comp_left (f := s.u (-t))
        (l := Complex.conjCLE)
      have e : (fun y => conj (s.u (-t) y)) = ⇑Complex.conjCLE ∘ s.u (-t) :=
        funext fun y => by simp
      rw [e, h]
      simp
    rw [hd, hL]
    have hc := congrArg conj hsol
    simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, map_neg,
      Complex.norm_conj] at hc ⊢
    linear_combination hc

private lemma rev_u {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : (rev s).u t x = conj (s.u (-t) x) := rfl

-- ### The free evolution under conjugation

private lemma fourierChar_conj (a : ℝ) :
    conj ((Real.fourierChar a : Circle) : ℂ) = ((Real.fourierChar (-a) : Circle) : ℂ) := by
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

private lemma fourier_conj (g : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    FourierTransform.fourier (fun x => conj (g x)) ξ = conj (FourierTransform.fourier g (-ξ)) := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
  congr 1
  funext v
  rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, map_mul, fourierChar_conj,
    inner_neg_right, neg_neg]

private lemma exp_conj_aux (r : ℝ) :
    conj (Complex.exp ((r : ℂ) * Complex.I)) = Complex.exp (((-r : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private lemma Uf_conj (τ : ℝ) (g : EuclideanSpace ℝ (Fin 3) → ℂ) (y : EuclideanSpace ℝ (Fin 3)) :
    Uf τ (fun x => conj (g x)) y = conj (Uf (-τ) g y) := by
  unfold Uf
  rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_conj,
    ← integral_neg_eq_self _ volume]
  congr 1
  funext ξ
  rw [fourier_conj, neg_neg, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
    map_mul, map_mul, fourierChar_conj, exp_conj_aux, inner_neg_left, norm_neg,
    show (- -(4 * Real.pi ^ 2 * -τ * ‖ξ‖ ^ 2)) = -(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) by ring]

/-- Energy conservation for local Schwartz solutions, in two-time form. -/
def H1 : Prop :=
  ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
    ∀ t ∈ Set.Icc (-l) l, ∀ t' ∈ Set.Icc (-l) l,
      NLSCritical.energy (s.u t) = NLSCritical.energy (s.u t')

/-- Forward Strichartz bootstrap estimate: under small forward free `L^10` evolution and an energy
bound on the window, the bootstrap hypothesis `∫ ∫ |u|^10 ≤ 2 C₀` on `[t₀, T]` improves to
`∫ ∫ |u|^10 ≤ C₀`. -/
def H2 : Prop :=
  let U : ℝ → (EuclideanSpace ℝ (Fin 3) → ℂ) → EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun t g => FourierTransform.fourierInv (fun ξ =>
      Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier g ξ)
  ∀ E : ℝ, 0 < E → ∃ δ₀ > 0, ∃ C₀ > 0,
    ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
      ∀ t₀ ∈ Set.Icc (-l) l, ∀ T ∈ Set.Icc t₀ l,
        (∀ t ∈ Set.Icc t₀ T, NLSCritical.energy (s.u t) ≤ E + 1) →
        ∫ τ in Set.Ici (0 : ℝ), ∫ y, ‖U τ (s.u t₀) y‖ ^ 10 ≤ δ₀ →
        ∫ τ in Set.Icc t₀ T, ∫ y, ‖s.u τ y‖ ^ 10 ≤ 2 * C₀ →
        ∫ τ in Set.Icc t₀ T, ∫ y, ‖s.u τ y‖ ^ 10 ≤ C₀

-- ### The forward continuity argument

theorem forward_of (h1 : H1) (h2 : H2) (E : ℝ) (hE : 0 < E) :
    ∃ δ₀ > 0, ∃ C₀ : ℝ, ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
      ∀ t₀ ∈ Set.Icc (-l) l, NLSCritical.energy (s.u t₀) ≤ E + 1 →
      ∫ τ in Set.Ici (0 : ℝ), ∫ y, ‖Uf τ (s.u t₀) y‖ ^ 10 ≤ δ₀ →
      ∫ τ in Set.Icc t₀ l, ∫ y, ‖s.u τ y‖ ^ 10 ≤ C₀ := by
  obtain ⟨δ₀, hδ₀, C₀, hC₀, hb⟩ := h2 E hE
  refine ⟨δ₀, hδ₀, C₀, fun l hl s t₀ ht₀ hen hA => ?_⟩
  have hen' : ∀ t ∈ Set.Icc t₀ l, NLSCritical.energy (s.u t) ≤ E + 1 := fun t ht => by
    rw [h1 l hl s t ⟨le_trans ht₀.1 ht.1, ht.2⟩ t₀ ht₀]
    exact hen
  set g : ℝ → ℝ := fun τ => ∫ y, ‖s.u τ y‖ ^ 10 with hg
  have hint : IntegrableOn g (Set.Icc t₀ l) :=
    s.L10_loc.mono_set (Set.Icc_subset_Icc_left ht₀.1)
  set X : ℝ → ℝ := fun T => ∫ τ in Set.Icc t₀ T, g τ with hXdef
  have hX : ∀ T, t₀ ≤ T → X T = ∫ τ in t₀..T, g τ := fun T hT => by
    simp only [hXdef]
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hT]
  have hcont : ContinuousOn X (Set.Icc t₀ l) := by
    have h := intervalIntegral.continuousOn_primitive_interval (a := t₀) (b := l)
      (μ := volume) (f := g) (by rwa [Set.uIcc_of_le ht₀.2])
    rw [Set.uIcc_of_le ht₀.2] at h
    exact h.congr fun T hT => hX T hT.1
  have hX0 : X t₀ = 0 := by
    rw [hX t₀ le_rfl, intervalIntegral.integral_same]
  have bs : ∀ T ∈ Set.Icc t₀ l, X T ≤ 2 * C₀ → X T ≤ C₀ := fun T hT h =>
    hb l hl s t₀ ht₀ T hT (fun t ht => hen' t ⟨ht.1, ht.2.trans hT.2⟩) hA h
  by_contra hcon'
  have hcon : C₀ < X l := not_le.mp hcon'
  have hl2 : 2 * C₀ < X l := by
    by_contra h
    exact absurd (bs l ⟨ht₀.2, le_rfl⟩ (not_lt.mp h)) (not_le.mpr hcon)
  obtain ⟨T, hT, hTv⟩ := intermediate_value_Icc ht₀.2 hcont
    (show 3 / 2 * C₀ ∈ Set.Icc (X t₀) (X l) from ⟨by rw [hX0]; linarith, by linarith⟩)
  have h' := bs T hT (by rw [hTv]; linarith)
  rw [hTv] at h'
  linarith

-- ### Main

theorem main : H1 → H2 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 E hE
  obtain ⟨δ₀, hδ₀, C₀, hfw⟩ := forward_of h1 h2 E hE
  refine ⟨δ₀, hδ₀, C₀, fun l hl s t₀ ht₀ hen => ⟨hfw l hl s t₀ ht₀ hen, fun hA => ?_⟩⟩
  have ht₀' : -t₀ ∈ Set.Icc (-l) l := ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩
  have hrev0 : (rev s).u (-t₀) = fun x => conj (s.u t₀ x) := by
    funext x
    rw [rev_u, neg_neg]
  have hen' : NLSCritical.energy ((rev s).u (-t₀)) ≤ E + 1 := by
    rw [hrev0, energy_conj]
    exact hen
  have hA' : ∫ τ in Set.Ici (0 : ℝ), ∫ y, ‖Uf τ ((rev s).u (-t₀)) y‖ ^ 10 ≤ δ₀ := by
    have e : ∀ τ, (∫ y, ‖Uf τ ((rev s).u (-t₀)) y‖ ^ 10) =
        (fun σ => ∫ y, ‖Uf σ (s.u t₀) y‖ ^ 10) (-τ) := fun τ => by
      simp only [hrev0, Uf_conj, Complex.norm_conj]
    have hneg := integral_comp_neg_Ioi 0 (fun σ => ∫ y, ‖Uf σ (s.u t₀) y‖ ^ 10)
    simp only [neg_zero] at hneg
    simp only [e]
    rw [integral_Ici_eq_integral_Ioi, hneg]
    exact hA
  have key := hfw l hl (rev s) (-t₀) ht₀' hen' hA'
  have e2 : (∫ τ in Set.Icc (-t₀) l, ∫ y, ‖(rev s).u τ y‖ ^ 10) =
      ∫ τ in Set.Icc (-l) t₀, ∫ y, ‖s.u τ y‖ ^ 10 := by
    simp only [rev_u, Complex.norm_conj]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht₀'.2,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (ht₀.1),
      intervalIntegral.integral_comp_neg (fun τ => ∫ y, ‖s.u τ y‖ ^ 10), neg_neg]
  rw [e2] at key
  exact key

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H2_R1
