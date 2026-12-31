import OMAStatements.S_wp_yau_s_conjecture_on_the_first_eigenvalue
import Mathlib

/-
Takahashi membership, universe-lowering to embedded submanifolds, non-constancy,
sup-normalization, and dimension split for Yau's conjecture on the first eigenvalue.

Proves directly in Lean 4:
1. Exact membership `(n : ℝ) ∈ positiveEigenvalues embedding`: since `M` is connected (hence
   nonempty) and `‖embedding p₀‖ = 1`, some ambient coordinate function `q ↦ embedding q k`
   is smooth, nonzero, and satisfies Takahashi's eigenfunction equation with eigenvalue `n > 0`.
2. Vanishing of `laplaceBeltrami` on constant functions and linearity under scalar
   multiplication, hence every positive eigenfunction is strictly non-constant and can be
   rescaled (via compactness of `M`) to a unit-sup eigenfunction (`∀ p, |v p| ≤ 1`,
   `∃ p₀, v p₀ = 1`).
3. Embedded submanifold transport (`M : Type u` to `Set.range embedding : Type 0`): pulls the
   smooth manifold structure along `Topology.IsEmbedding.toHomeomorph`, preserving smoothness,
   immersion, minimality, and `laplaceBeltrami` verbatim while placing the manifold in `Type`.

This discharges the upper-bound half of `IsLeast`, normalizes any counterexample eigenfunction
to non-constant unit-sup form, and lowers the ambient manifold universe to `Type`, reducing
Yau's conjecture to:
- `H1`: low-dimensional minimal hypersurfaces (`n = 1` in `S²` and `n = 2` in `S³`).
- `H2`: higher-dimensional minimal hypersurfaces (`3 ≤ n` in `S^{n+1}`).
-/

namespace OMA.R_wp_yau_s_conjecture_on_the_first_eigenvalue_R2

open OMA.S_wp_yau_s_conjecture_on_the_first_eigenvalue
open scoped BigOperators ContDiff Manifold

private lemma dim_mem_positiveEigenvalues {n : ℕ} (hn : 0 < n)
    {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (Coordinates n) M]
    (embedding : M → Coordinates (n + 2))
    (hsmooth : ContMDiff 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates (n + 2)) ∞ embedding)
    (hmin : IsMinimalInUnitSphere (n := n) embedding) :
    (n : ℝ) ∈ positiveEigenvalues (n := n) embedding := by
  refine ⟨Nat.cast_pos.mpr hn, ?_⟩
  let p₀ : M := Classical.arbitrary M
  have hnorm : ‖embedding p₀‖ = 1 := hmin.1 p₀
  have hne0 : embedding p₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hexk : ∃ k : Fin (n + 2), embedding p₀ k ≠ 0 := by
    by_contra h
    push Not at h
    exact hne0 (PiLp.ext h)
  rcases hexk with ⟨k, hk⟩
  refine ⟨fun q => embedding q k, ?_, ?_, hmin.2 k⟩
  · let L : Coordinates (n + 2) →L[ℝ] ℝ := EuclideanSpace.proj k
    have hproj : ContMDiff 𝓘(ℝ, Coordinates (n + 2)) 𝓘(ℝ, ℝ) ∞ L :=
      (L.contDiff (n := ∞)).contMDiff
    exact hproj.comp hsmooth
  · intro hzero
    exact hk (congrFun hzero p₀)

private lemma laplaceInCoordinates_const {n : ℕ}
    (param : Coordinates n → Coordinates (n + 2)) (c : ℝ) (z : Coordinates n) :
    laplaceInCoordinates param (fun _ => c) z = 0 := by
  unfold laplaceInCoordinates
  have hterm : ∀ i : Fin n,
      fderiv ℝ (fun y => volumeDensity param y *
        ∑ j : Fin n, ((inducedMetric param y)⁻¹) i j *
          fderiv ℝ (fun _ : Coordinates n => c) y (EuclideanSpace.single j 1))
        z (EuclideanSpace.single i 1) = 0 := by
    intro i
    have hfun : (fun y => volumeDensity param y *
        ∑ j : Fin n, ((inducedMetric param y)⁻¹) i j *
          fderiv ℝ (fun _ : Coordinates n => c) y (EuclideanSpace.single j 1)) =
        fun _ => (0 : ℝ) := by
      funext y
      simp
    rw [hfun]
    simp
  simp

private lemma laplaceInCoordinates_smul {n : ℕ}
    (param : Coordinates n → Coordinates (n + 2)) (a : ℝ) (u : Coordinates n → ℝ)
    (z : Coordinates n) :
    laplaceInCoordinates param (fun y => a * u y) z = a * laplaceInCoordinates param u z := by
  unfold laplaceInCoordinates
  have hderiv : ∀ y : Coordinates n,
      fderiv ℝ (fun x => a * u x) y = a • fderiv ℝ u y := by
    intro y
    by_cases hd : DifferentiableAt ℝ u y
    · exact fderiv_const_mul hd a
    · by_cases ha : a = 0
      · subst ha; simp
      · have hnd : ¬ DifferentiableAt ℝ (fun x => a * u x) y := by
          intro hda
          have h1 := hda.const_mul a⁻¹
          have hfun : (fun x => a⁻¹ * (a * u x)) = u := by
            funext x; field_simp [ha]
          rw [hfun] at h1
          exact hd h1
        rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd,
          smul_zero]
  have hsum_term : ∀ i : Fin n,
      (fun y => volumeDensity param y *
        ∑ j : Fin n, ((inducedMetric param y)⁻¹) i j *
          fderiv ℝ (fun x => a * u x) y (EuclideanSpace.single j 1)) =
      fun y => a * (volumeDensity param y *
        ∑ j : Fin n, ((inducedMetric param y)⁻¹) i j *
          fderiv ℝ u y (EuclideanSpace.single j 1)) := by
    intro i
    funext y
    simp only [hderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hterm : ∀ i : Fin n,
      fderiv ℝ (fun y => volumeDensity param y *
        ∑ j : Fin n, ((inducedMetric param y)⁻¹) i j *
          fderiv ℝ (fun x => a * u x) y (EuclideanSpace.single j 1))
        z (EuclideanSpace.single i 1) =
      a * fderiv ℝ (fun y => volumeDensity param y *
        ∑ j : Fin n, ((inducedMetric param y)⁻¹) i j *
          fderiv ℝ u y (EuclideanSpace.single j 1))
        z (EuclideanSpace.single i 1) := by
    intro i
    rw [hsum_term i]
    set g : Coordinates n → ℝ := fun y => volumeDensity param y *
        ∑ j : Fin n, ((inducedMetric param y)⁻¹) i j *
          fderiv ℝ u y (EuclideanSpace.single j 1)
    by_cases hd : DifferentiableAt ℝ g z
    · rw [fderiv_const_mul hd a]
      simp
    · by_cases ha : a = 0
      · subst ha; simp
      · have hnd : ¬ DifferentiableAt ℝ (fun y => a * g y) z := by
          intro hda
          have h1 := hda.const_mul a⁻¹
          have hfun : (fun x => a⁻¹ * (a * g x)) = g := by
            funext x; field_simp [ha]
          rw [hfun] at h1
          exact hd h1
        rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]
        simp
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  ring

private lemma normalize_eigenfunction {n : ℕ}
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (Coordinates n) M]
    (embedding : M → Coordinates (n + 2))
    (lam : ℝ) (hlam : 0 < lam) (u : M → ℝ)
    (hu_smooth : ContMDiff 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℝ) ∞ u)
    (hu_ne : u ≠ 0)
    (hu_eig : ∀ p : M, laplaceBeltrami (n := n) embedding u p = lam * u p) :
    ∃ v : M → ℝ,
      ContMDiff 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℝ) ∞ v ∧
      (∀ p : M, |v p| ≤ 1) ∧
      (∃ p₀ : M, v p₀ = 1) ∧
      (∃ p q : M, v p ≠ v q) ∧
      (∀ p : M, laplaceBeltrami (n := n) embedding v p = lam * v p) := by
  have hcont : Continuous u := hu_smooth.continuous
  have hneM : (Set.univ : Set M).Nonempty := ⟨Classical.arbitrary M, Set.mem_univ _⟩
  obtain ⟨p₀, _, hp₀_max⟩ := isCompact_univ.exists_isMaxOn hneM hcont.abs.continuousOn
  have hmax_pos : 0 < |u p₀| := by
    by_contra hle
    push Not at hle
    have hzero : u = 0 := by
      funext q
      have hq : |u q| ≤ |u p₀| := hp₀_max (Set.mem_univ q)
      exact abs_nonpos_iff.mp (le_trans hq hle)
    exact hu_ne hzero
  let a : ℝ := if 0 ≤ u p₀ then (|u p₀|)⁻¹ else -(|u p₀|)⁻¹
  have ha_abs : |a| = (|u p₀|)⁻¹ := by
    by_cases hsign : 0 ≤ u p₀
    · simp [a, hsign, abs_of_pos (inv_pos.mpr hmax_pos)]
    · simp [a, hsign, abs_of_pos (inv_pos.mpr hmax_pos)]
  let v : M → ℝ := fun q => a * u q
  have hv_smooth : ContMDiff 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℝ) ∞ v :=
    contMDiff_const.mul hu_smooth
  have hv_bound : ∀ p : M, |v p| ≤ 1 := by
    intro p
    have hle : |u p| ≤ |u p₀| := hp₀_max (Set.mem_univ p)
    calc
      |v p| = |a| * |u p| := abs_mul a (u p)
      _ = (|u p₀|)⁻¹ * |u p| := by rw [ha_abs]
      _ ≤ (|u p₀|)⁻¹ * |u p₀| :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hmax_pos))
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hmax_pos)
  have hv_p0 : v p₀ = 1 := by
    by_cases hsign : 0 ≤ u p₀
    · simp only [v, a, hsign, ↓reduceIte, abs_of_nonneg hsign]
      exact inv_mul_cancel₀ (ne_of_gt (by rwa [abs_of_nonneg hsign] at hmax_pos))
    · push Not at hsign
      simp only [v, a, not_le.mpr hsign, ↓reduceIte, abs_of_neg hsign]
      have hne : u p₀ ≠ 0 := ne_of_lt hsign
      field_simp [hne]
  have hv_eig : ∀ p : M, laplaceBeltrami (n := n) embedding v p = lam * v p := by
    intro p
    unfold laplaceBeltrami
    dsimp only
    have hcomp : (v ∘ (chartAt (Coordinates n) p).symm) =
        fun y => a * (u ∘ (chartAt (Coordinates n) p).symm) y := rfl
    rw [hcomp, laplaceInCoordinates_smul]
    have h0 := hu_eig p
    unfold laplaceBeltrami at h0
    dsimp only at h0
    rw [h0]
    dsimp [v]
    ring
  have hv_nonconst : ∃ p q : M, v p ≠ v q := by
    by_contra hconst
    push Not at hconst
    have hfun : v = fun _ => (1 : ℝ) := by
      funext q
      rw [hconst q p₀, hv_p0]
    have hlap0 : laplaceBeltrami (n := n) embedding v p₀ = 0 := by
      unfold laplaceBeltrami
      dsimp only
      have hc : (v ∘ (chartAt (Coordinates n) p₀).symm) = fun _ => (1 : ℝ) := by
        funext y; simp [hfun]
      rw [hc]
      exact laplaceInCoordinates_const _ 1 _
    have heig0 := hv_eig p₀
    rw [hlap0, hv_p0, mul_one] at heig0
    linarith
  exact ⟨v, hv_smooth, hv_bound, ⟨p₀, hv_p0⟩, hv_nonconst, hv_eig⟩

private lemma lower_to_embedded_image {n : ℕ}
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
    (embedding : M → Coordinates (n + 2))
    (hsmooth : ContMDiff 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates (n + 2)) ∞ embedding)
    (hemb : Topology.IsEmbedding embedding)
    (himm : ∀ p : M,
      let c := chartAt (Coordinates n) p
      Function.Injective (fderiv ℝ (embedding ∘ c.symm) (c p)))
    (hmin : IsMinimalInUnitSphere (n := n) embedding)
    (lam : ℝ) (v : M → ℝ)
    (hv_smooth : ContMDiff 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℝ) ∞ v)
    (hv_bound : ∀ p : M, |v p| ≤ 1)
    (hv_one : ∃ p₀ : M, v p₀ = 1)
    (hv_nonconst : ∃ p q : M, v p ≠ v q)
    (hv_eig : ∀ p : M, laplaceBeltrami (n := n) embedding v p = lam * v p) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : SecondCountableTopology S)
      (_ : CompactSpace S) (_ : ConnectedSpace S)
      (_ : ChartedSpace (Coordinates n) S) (_ : IsManifold 𝓘(ℝ, Coordinates n) ∞ S)
      (embS : S → Coordinates (n + 2)),
      ContMDiff 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates (n + 2)) ∞ embS ∧
      Topology.IsEmbedding embS ∧
      (∀ p : S,
        let c := chartAt (Coordinates n) p
        Function.Injective (fderiv ℝ (embS ∘ c.symm) (c p))) ∧
      IsMinimalInUnitSphere (n := n) embS ∧
      ∃ vS : S → ℝ,
        ContMDiff 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℝ) ∞ vS ∧
        (∀ p : S, |vS p| ≤ 1) ∧
        (∃ p₀ : S, vS p₀ = 1) ∧
        (∃ p q : S, vS p ≠ vS q) ∧
        (∀ p : S, laplaceBeltrami (n := n) embS vS p = lam * vS p) := by
  let S : Type := Set.range embedding
  let φ : M ≃ₜ S := hemb.toHomeomorph
  have hS_comp : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_range hemb.continuous)
  have hS_conn : ConnectedSpace S := φ.surjective.connectedSpace φ.continuous
  let csS : ChartedSpace (Coordinates n) S :=
    { atlas := (fun e : OpenPartialHomeomorph M (Coordinates n) =>
        φ.symm.toOpenPartialHomeomorph.trans e) '' atlas (Coordinates n) M
      chartAt := fun y => φ.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (φ.symm y))
      mem_chart_source := fun y => by
        simp [mem_chart_source]
      chart_mem_atlas := fun y => Set.mem_image_of_mem _ (chart_mem_atlas (Coordinates n) (φ.symm y)) }
  let _ := csS
  have hS_man : IsManifold 𝓘(ℝ, Coordinates n) ∞ S :=
    { compatible := by
        rintro _ _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩
        have hcomp :
            (φ.symm.toOpenPartialHomeomorph.trans e₁).symm.trans
              (φ.symm.toOpenPartialHomeomorph.trans e₂) = e₁.symm.trans e₂ := by
          ext x
          · simp
          · simp
          · simp
        rw [hcomp]
        exact HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℝ, Coordinates n)) he₁ he₂ }
  let embS : S → Coordinates (n + 2) := Subtype.val
  have hembS_symm : ∀ y : S, embS y = embedding (φ.symm y) := fun y => by
    change embS y = (embS ∘ φ) (φ.symm y)
    simp
  have hchart_at : ∀ y : S,
      chartAt (Coordinates n) y y = chartAt (Coordinates n) (φ.symm y) (φ.symm y) := fun _ => rfl
  have hembS_chart : ∀ y : S,
      embS ∘ (chartAt (Coordinates n) y).symm =
        embedding ∘ (chartAt (Coordinates n) (φ.symm y)).symm := fun _ => rfl
  have hcontMDiff_comp : ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
      (f : M → E'),
      ContMDiff 𝓘(ℝ, Coordinates n) 𝓘(ℝ, E') ∞ f →
      ContMDiff 𝓘(ℝ, Coordinates n) 𝓘(ℝ, E') ∞ (f ∘ φ.symm) := by
    intro E' _ _ f hf y
    have hfy := hf (φ.symm y)
    rw [contMDiffAt_iff] at hfy ⊢
    refine ⟨hfy.1.comp φ.symm.continuous.continuousAt, ?_⟩
    have hcomp_eq :
        (extChartAt 𝓘(ℝ, E') ((f ∘ φ.symm) y)) ∘ (f ∘ φ.symm) ∘
          (extChartAt 𝓘(ℝ, Coordinates n) y).symm =
        (extChartAt 𝓘(ℝ, E') (f (φ.symm y))) ∘ f ∘
          (extChartAt 𝓘(ℝ, Coordinates n) (φ.symm y)).symm := by
      funext z
      change extChartAt 𝓘(ℝ, E') (f (φ.symm y))
        (f (φ.symm (φ ((chartAt (Coordinates n) (φ.symm y)).symm z)))) = _
      rw [φ.symm_apply_apply]
      rfl
    have hext_at :
        extChartAt 𝓘(ℝ, Coordinates n) y y =
          extChartAt 𝓘(ℝ, Coordinates n) (φ.symm y) (φ.symm y) := rfl
    rw [hcomp_eq, hext_at]
    exact hfy.2
  have hembS_smooth : ContMDiff 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates (n + 2)) ∞ embS := by
    have heq : embS = embedding ∘ φ.symm := funext hembS_symm
    rw [heq]
    exact hcontMDiff_comp embedding hsmooth
  have hembS_emb : Topology.IsEmbedding embS := Topology.IsEmbedding.subtypeVal
  have hembS_imm : ∀ y : S,
      let c := chartAt (Coordinates n) y
      Function.Injective (fderiv ℝ (embS ∘ c.symm) (c y)) := by
    intro y
    change Function.Injective (fderiv ℝ (embedding ∘ (chartAt (Coordinates n) (φ.symm y)).symm)
      (chartAt (Coordinates n) (φ.symm y) (φ.symm y)))
    exact himm (φ.symm y)
  have hembS_min : IsMinimalInUnitSphere (n := n) embS := by
    refine ⟨fun y => by rw [hembS_symm]; exact hmin.1 (φ.symm y), fun k y => ?_⟩
    have h1 := hmin.2 k (φ.symm y)
    unfold laplaceBeltrami at h1 ⊢
    dsimp only at h1 ⊢
    have hcoord : (fun q => embS q k) ∘ (chartAt (Coordinates n) y).symm =
        (fun q => embedding q k) ∘ (chartAt (Coordinates n) (φ.symm y)).symm := rfl
    rw [hembS_chart y, hcoord, hchart_at y, hembS_symm y]
    exact h1
  let vS : S → ℝ := v ∘ φ.symm
  refine ⟨S, inferInstance, inferInstance, inferInstance, hS_comp, hS_conn, csS, hS_man, embS,
    hembS_smooth, hembS_emb, hembS_imm, hembS_min, vS,
    hcontMDiff_comp v hv_smooth, fun y => hv_bound (φ.symm y), ?_, ?_, ?_⟩
  · rcases hv_one with ⟨p₀, hp₀⟩
    exact ⟨φ p₀, by simp [vS, hp₀]⟩
  · rcases hv_nonconst with ⟨p, q, hpq⟩
    exact ⟨φ p, φ q, by simp [vS, hpq]⟩
  · intro y
    have h1 := hv_eig (φ.symm y)
    unfold laplaceBeltrami at h1 ⊢
    dsimp only at h1 ⊢
    have hvcoord : vS ∘ (chartAt (Coordinates n) y).symm =
        v ∘ (chartAt (Coordinates n) (φ.symm y)).symm := by
      funext z
      change v (φ.symm (φ ((chartAt (Coordinates n) (φ.symm y)).symm z))) = _
      rw [φ.symm_apply_apply]
      rfl
    rw [hembS_chart y, hvcoord, hchart_at y]
    exact h1

/-- Low-dimensional Yau spectral gap (`n = 1` in `S²` and `n = 2` in `S³`): no closed
connected embedded minimal hypersurface of dimension `1` or `2` (in `Type`) admits a
smooth non-constant unit-sup eigenfunction with eigenvalue `0 < λ < n`. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → n ≤ 2 →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (Coordinates n) M] [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
      (embedding : M → Coordinates (n + 2)),
      ContMDiff 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates (n + 2)) ∞ embedding →
      Topology.IsEmbedding embedding →
      (∀ p : M,
        let c := chartAt (Coordinates n) p
        Function.Injective (fderiv ℝ (embedding ∘ c.symm) (c p))) →
      IsMinimalInUnitSphere (n := n) embedding →
      ∀ (lam : ℝ), 0 < lam → lam < (n : ℝ) →
        ¬ ∃ v : M → ℝ,
          ContMDiff 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℝ) ∞ v ∧
          (∀ p : M, |v p| ≤ 1) ∧
          (∃ p₀ : M, v p₀ = 1) ∧
          (∃ p q : M, v p ≠ v q) ∧
          (∀ p : M, laplaceBeltrami (n := n) embedding v p = lam * v p)

/-- Higher-dimensional Yau spectral gap (`n ≥ 3` in `S^{n+1}`): no closed connected
embedded minimal hypersurface of dimension `n ≥ 3` (in `Type`) admits a smooth
non-constant unit-sup eigenfunction with eigenvalue `0 < λ < n`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (Coordinates n) M] [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
      (embedding : M → Coordinates (n + 2)),
      ContMDiff 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates (n + 2)) ∞ embedding →
      Topology.IsEmbedding embedding →
      (∀ p : M,
        let c := chartAt (Coordinates n) p
        Function.Injective (fderiv ℝ (embedding ∘ c.symm) (c p))) →
      IsMinimalInUnitSphere (n := n) embedding →
      ∀ (lam : ℝ), 0 < lam → lam < (n : ℝ) →
        ¬ ∃ v : M → ℝ,
          ContMDiff 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℝ) ∞ v ∧
          (∀ p : M, |v p| ≤ 1) ∧
          (∃ p₀ : M, v p₀ = 1) ∧
          (∃ p q : M, v p ≠ v q) ∧
          (∀ p : M, laplaceBeltrami (n := n) embedding v p = lam * v p)

theorem main : H1 → H2 → type_of% @OMA.S_wp_yau_s_conjecture_on_the_first_eigenvalue.main := by
  intro h1 h2 n hn M _ _ _ _ _ _ _ embedding hsmooth hemb himm hmin
  refine ⟨dim_mem_positiveEigenvalues hn embedding hsmooth hmin, ?_⟩
  intro lam hlam
  rcases hlam with ⟨hlam_pos, u, hu_smooth, hu_ne, hu_eig⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨v, hv_smooth, hv_bound, hv_one, hv_nonconst, hv_eig⟩ :=
    normalize_eigenfunction embedding lam hlam_pos u hu_smooth hu_ne hu_eig
  obtain ⟨S, _, _, _, _, _, _, _, embS, hSsmooth, hSemb, hSimm, hSmin, hvS⟩ :=
    lower_to_embedded_image embedding hsmooth hemb himm hmin lam v
      hv_smooth hv_bound hv_one hv_nonconst hv_eig
  by_cases hn2 : n ≤ 2
  · exact h1 n hn hn2 S embS hSsmooth hSemb hSimm hSmin lam hlam_pos hlt hvS
  · exact h2 n (by omega) S embS hSsmooth hSemb hSimm hSmin lam hlam_pos hlt hvS

end OMA.R_wp_yau_s_conjecture_on_the_first_eigenvalue_R2
