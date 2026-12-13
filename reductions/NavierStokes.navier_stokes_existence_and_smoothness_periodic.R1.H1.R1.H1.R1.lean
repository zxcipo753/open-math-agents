import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H1_R1
import Mathlib.Tactic

/-!
# Dimensional reduction of the `z`-invariant periodic Navier–Stokes problem

Step `NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H1.R1.H1` asks for a global
smooth `1`-periodic solution at viscosity `1` for every smooth divergence-free `1`-periodic initial
velocity `u₀ : ℝ³ → ℝ³` that is invariant under translations in the third coordinate.

This file proves that this case follows from two classical two-dimensional statements:

* `H1`: global smooth existence for the unforced two-dimensional periodic Navier–Stokes equations
  at viscosity `1` (Leray, Ladyzhenskaya), stated with the same solution notion
  `NavierStokesExistenceAndSmoothnessPeriodic` in dimension `2`;
* `H2`: global smooth `1`-periodic solvability of the linear advection–diffusion equation
  `∂ₜθ + (w · ∇)θ = Δθ` driven by a smooth `1`-periodic divergence-free planar velocity `w`.

Writing `x' = (x₁, x₂)`, the horizontal part `P u₀ (x')` is a two-dimensional periodic initial
velocity; its divergence vanishes because `∂₃ u₀ = 0`. With `(w, q)` given by `H1` and the third
component `θ` transported by `w` (given by `H2`), the fields
`v (x, t) = (w (x', t), θ (x', t))` and `p (x, t) = q (x', t)` solve the three-dimensional
equations: the convective term, the Laplacian, the pressure gradient and the divergence of an
`x₃`-independent field are computed through the projection `P : ℝ³ → ℝ²` and the embedding
`J : ℝ² → ℝ³` (`P ∘ J = id`, `⟪J a, x⟫ = ⟪a, P x⟫`), so the horizontal components reduce to the
planar Navier–Stokes system and the vertical component to the passive-scalar equation.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H1_R1_H1_R1

open NavierStokes Set InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian


private noncomputable def Pl : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[x 0, x 1]
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' c a := by ext i; fin_cases i <;> simp

private noncomputable def Jl : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun y := !₂[y 0, y 1, 0]
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' c a := by ext i; fin_cases i <;> simp

private noncomputable def P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.toContinuousLinearMap Pl
private noncomputable def J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) := LinearMap.toContinuousLinearMap Jl

private noncomputable def e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

private theorem P_apply (x : EuclideanSpace ℝ (Fin 3)) : P x = !₂[x 0, x 1] := rfl
private theorem J_apply (y : EuclideanSpace ℝ (Fin 2)) : J y = !₂[y 0, y 1, 0] := rfl

private theorem PJ (y : EuclideanSpace ℝ (Fin 2)) : P (J y) = y := by
  ext i; fin_cases i <;> simp [P_apply, J_apply]

private theorem P_e2 : P e2 = 0 := by
  ext i; fin_cases i <;> simp [P_apply, e2]

private theorem decomp (x : EuclideanSpace ℝ (Fin 3)) : J (P x) + x 2 • e2 = x := by
  ext i; fin_cases i <;> simp [P_apply, J_apply, e2]

private theorem inner_J (a : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 3)) : ⟪J a, x⟫_ℝ = ⟪a, P x⟫_ℝ := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two, P_apply, J_apply]

private theorem J_single (i : Fin 2) :
    J (EuclideanSpace.single i 1) = EuclideanSpace.single (Fin.castSucc i) 1 := by
  ext j; fin_cases i <;> fin_cases j <;> simp [J_apply]

private theorem P_single (i : Fin 2) :
    P (EuclideanSpace.single (Fin.castSucc i) 1) = EuclideanSpace.single i 1 := by
  ext j; fin_cases i <;> fin_cases j <;> simp [P_apply]

private theorem P_add_single (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 2) :
    P (y + EuclideanSpace.single (Fin.castSucc i) 1) = P y + EuclideanSpace.single i 1 := by
  rw [map_add, P_single]

private theorem P_add_e2 (y : EuclideanSpace ℝ (Fin 3)) : P (y + e2) = P y := by
  rw [map_add, P_e2, add_zero]


private theorem lap_comp_P {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : EuclideanSpace ℝ (Fin 2) → F) (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (fun z => g (P z)) x = Δ g (P x) := by
  have h3 := congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (fun z => g (P z))
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x
  have h2 := congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis g
    (EuclideanSpace.basisFun (Fin 2) ℝ)) (P x)
  rw [h3, h2]
  have hc : ∀ v : EuclideanSpace ℝ (Fin 3), iteratedFDeriv ℝ 2 (fun z => g (P z)) x ![v, v] =
      iteratedFDeriv ℝ 2 g (P x) ![P v, P v] := by
    intro v
    have := P.iteratedFDeriv_comp_right hg x (i := 2) le_rfl
    simp only [Function.comp_def] at this
    rw [this, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    ext j : 1
    fin_cases j <;> rfl
  simp only [hc, Fin.sum_univ_three, Fin.sum_univ_two, EuclideanSpace.basisFun_apply]
  have h0 : iteratedFDeriv ℝ 2 g (P x) ![P (EuclideanSpace.single 2 1),
      P (EuclideanSpace.single 2 1)] = 0 := by
    apply ContinuousMultilinearMap.map_coord_zero _ 0
    simpa [e2] using P_e2
  rw [h0, add_zero]
  rw [show (1 : Fin 3) = Fin.castSucc 1 from rfl, show (0 : Fin 3) = Fin.castSucc 0 from rfl,
    P_single, P_single]

private theorem grad_inner {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} : ⟪d, gradient f x⟫_ℝ = fderiv ℝ f x d := by
  rw [real_inner_comm]
  exact toDual_symm_apply

private theorem grad_comp_P (q : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (hq : DifferentiableAt ℝ q (P x)) :
    gradient (fun z => q (P z)) x = J (gradient q (P x)) := by
  apply ext_inner_left ℝ
  intro d
  rw [grad_inner, real_inner_comm, inner_J, real_inner_comm, grad_inner]
  have : (fun z => q (P z)) = q ∘ P := rfl
  rw [this, fderiv_comp x hq P.differentiableAt, P.fderiv]
  rfl

private theorem hasFDeriv_V (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (hW : DifferentiableAt ℝ W (P x)) (hφ : DifferentiableAt ℝ φ (P x)) :
    HasFDerivAt (fun z => J (W (P z)) + φ (P z) • e2)
      (J.comp ((fderiv ℝ W (P x)).comp P) + ((fderiv ℝ φ (P x)).comp P).smulRight e2) x := by
  have h1 : HasFDerivAt (fun z => J (W (P z))) (J.comp ((fderiv ℝ W (P x)).comp P)) x :=
    J.hasFDerivAt.comp x (hW.hasFDerivAt.comp x P.hasFDerivAt)
  have h2 : HasFDerivAt (fun z => φ (P z)) ((fderiv ℝ φ (P x)).comp P) x :=
    hφ.hasFDerivAt.comp x P.hasFDerivAt
  exact h1.add (h2.smul_const e2)

private theorem fderiv_V_apply (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x d : EuclideanSpace ℝ (Fin 3))
    (hW : DifferentiableAt ℝ W (P x)) (hφ : DifferentiableAt ℝ φ (P x)) :
    fderiv ℝ (fun z => J (W (P z)) + φ (P z) • e2) x d =
      J (fderiv ℝ W (P x) (P d)) + fderiv ℝ φ (P x) (P d) • e2 := by
  rw [(hasFDeriv_V W φ x hW hφ).fderiv]
  rfl

private theorem lap_V (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (hW : ContDiff ℝ 2 W) (hφ : ContDiff ℝ 2 φ) :
    Δ (fun z => J (W (P z)) + φ (P z) • e2) x = J (Δ W (P x)) + Δ φ (P x) • e2 := by
  have hWP : ContDiff ℝ 2 (fun z => W (P z)) := hW.comp P.contDiff
  have hφP : ContDiff ℝ 2 (fun z => φ (P z)) := hφ.comp P.contDiff
  have hA : ContDiffAt ℝ 2 (fun z => J (W (P z))) x := (J.contDiff.comp hWP).contDiffAt
  have hB : ContDiffAt ℝ 2 (fun z => φ (P z) • e2) x := (hφP.smul contDiff_const).contDiffAt
  have hsum := hA.laplacian_add hB
  have hfun : (fun z => J (W (P z)) + φ (P z) • e2) =
      (fun z => J (W (P z))) + (fun z => φ (P z) • e2) := rfl
  rw [hfun, hsum]
  have hJ := (hWP.contDiffAt (x := x)).laplacian_CLM_comp_left (l := J)
  have hS := (hφP.contDiffAt (x := x)).laplacian_CLM_comp_left
    (l := (ContinuousLinearMap.id ℝ ℝ).smulRight e2)
  simp only [Function.comp_def, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply] at hJ hS
  rw [hJ, hS, lap_comp_P W hW, lap_comp_P φ hφ]


private theorem div_eq_sum {n : ℕ} (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇⬝ v x = ∑ i, ⟪EuclideanSpace.single i (1 : ℝ), fderiv ℝ v x (EuclideanSpace.single i 1)⟫_ℝ := by
  unfold divergence
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp [EuclideanSpace.basisFun_apply]

private theorem div_V (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (hW : DifferentiableAt ℝ W (P x)) (hφ : DifferentiableAt ℝ φ (P x)) :
    ∇⬝ (fun z => J (W (P z)) + φ (P z) • e2) x = ∇⬝ W (P x) := by
  rw [div_eq_sum, div_eq_sum]
  simp only [fderiv_V_apply W φ x _ hW hφ, Fin.sum_univ_three, Fin.sum_univ_two]
  rw [show (1 : Fin 3) = Fin.castSucc 1 from rfl, show (0 : Fin 3) = Fin.castSucc 0 from rfl,
    P_single, P_single, show (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = e2 from rfl, P_e2]
  simp only [map_zero, zero_smul, add_zero, inner_add_right, inner_smul_right]
  simp [EuclideanSpace.inner_single_left, J_apply, e2]

private theorem fderiv_e2_zero (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hu : Differentiable ℝ u)
    (hinv : ∀ x : EuclideanSpace ℝ (Fin 3), ∀ s : ℝ, u (x + s • e2) = u x) (z : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ u z e2 = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => u (z + s • e2)) (fderiv ℝ u z e2) 0 := by
    have hl : HasDerivAt (fun s : ℝ => z + s • e2) e2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e2).const_add z
    have hu' : HasFDerivAt u (fderiv ℝ u z) (z + (0 : ℝ) • e2) := by
      simpa using (hu z).hasFDerivAt
    exact hu'.comp_hasDerivAt (0 : ℝ) hl
  have h2 : HasDerivAt (fun s : ℝ => u (z + s • e2)) 0 0 := by
    simp only [hinv]
    exact hasDerivAt_const _ _
  exact h1.unique h2

private theorem div_init (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hu : Differentiable ℝ u)
    (hinv : ∀ x : EuclideanSpace ℝ (Fin 3), ∀ s : ℝ, u (x + s • e2) = u x) (hdiv : ∀ x, ∇⬝ u x = 0) (y : EuclideanSpace ℝ (Fin 2)) :
    ∇⬝ (fun y => P (u (J y))) y = 0 := by
  have hfd : ∀ d : EuclideanSpace ℝ (Fin 2), fderiv ℝ (fun y => P (u (J y))) y d = P (fderiv ℝ u (J y) (J d)) := by
    intro d
    have hh : HasFDerivAt (fun y => P (u (J y))) (P.comp ((fderiv ℝ u (J y)).comp J)) y :=
      P.hasFDerivAt.comp y ((hu (J y)).hasFDerivAt.comp y J.hasFDerivAt)
    rw [hh.fderiv]
    rfl
  have h3 := hdiv (J y)
  rw [div_eq_sum] at h3 ⊢
  simp only [Fin.sum_univ_three] at h3
  rw [show (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = e2 from rfl,
    fderiv_e2_zero u hu hinv, inner_zero_right, add_zero] at h3
  simp only [hfd, Fin.sum_univ_two, J_single]
  simp only [EuclideanSpace.inner_single_left, P_apply] at h3 ⊢
  simpa using h3

private theorem dt_V (W : ℝ → EuclideanSpace ℝ (Fin 2)) (φ : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ici (0 : ℝ))
    (hW : DifferentiableWithinAt ℝ W (Ici 0) t) (hφ : DifferentiableWithinAt ℝ φ (Ici 0) t) :
    derivWithin (fun s => J (W s) + φ s • e2) (Ici 0) t =
      J (derivWithin W (Ici 0) t) + derivWithin φ (Ici 0) t • e2 := by
  have h := (J.hasFDerivAt.comp_hasDerivWithinAt t hW.hasDerivWithinAt).add
    (hφ.hasDerivWithinAt.smul_const e2)
  exact h.derivWithin ((uniqueDiffOn_Ici 0) t ht)

private theorem slice_x {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : EuclideanSpace ℝ (Fin 2) → ℝ → F}
    (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ici 0)) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    ContDiff ℝ ∞ (w · t) := by
  have : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => (↿w) (x, t)) univ :=
    hw.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ => ⟨mem_univ _, ht⟩)
  exact contDiffOn_univ.mp this

private theorem slice_t {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : EuclideanSpace ℝ (Fin 2) → ℝ → F}
    (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ici 0)) (x : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    DifferentiableWithinAt ℝ (w x ·) (Ici 0) t := by
  have h1 : ContDiffOn ℝ ∞ (fun τ : ℝ => (↿w) (x, τ)) (Ici 0) :=
    hw.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hτ => ⟨mem_univ _, hτ⟩)
  exact (h1.differentiableOn (by simp)) t ht

private theorem per_comp {α : Type*} (g : EuclideanSpace ℝ (Fin 2) → α) (hg : IsOnePeriodic g) :
    IsOnePeriodic (fun z : EuclideanSpace ℝ (Fin 3) => g (P z)) := by
  intro x i
  fin_cases i
  · show g (P (x + EuclideanSpace.single (Fin.castSucc 0) 1)) = g (P x)
    rw [P_add_single, hg]
  · show g (P (x + EuclideanSpace.single (Fin.castSucc 1) 1)) = g (P x)
    rw [P_add_single, hg]
  · show g (P (x + e2)) = g (P x)
    rw [P_add_e2]

private theorem smooth_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : EuclideanSpace ℝ (Fin 2) → ℝ → F} (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ici 0)) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (↿w) (P p.1, p.2)) (univ ×ˢ Ici 0) := by
  have hΦ : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (P p.1, p.2)) :=
    (P.contDiff.comp contDiff_fst).prodMk contDiff_snd
  exact hw.comp hΦ.contDiffOn (fun p hp => ⟨mem_univ _, hp.2⟩)


def H1 : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
    InitialVelocityConditionPeriodic u₀ →
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 1 u₀ 0 v p

def H2 : Prop :=
  ∀ (w : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (θ₀ : EuclideanSpace ℝ (Fin 2) → ℝ),
    ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ici 0) → (∀ t ≥ 0, IsOnePeriodic (w · t)) →
    (∀ x, ∀ t ≥ 0, ∇⬝ (w · t) x = 0) →
    ContDiff ℝ ∞ θ₀ → IsOnePeriodic θ₀ →
    ∃ θ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ,
      ContDiffOn ℝ ∞ (↿θ) (univ ×ˢ Ici 0) ∧ (∀ t ≥ 0, IsOnePeriodic (θ · t)) ∧
      (∀ x, θ x 0 = θ₀ x) ∧
      ∀ x, ∀ t ≥ 0, derivWithin (θ x ·) (Ici 0) t + fderiv ℝ (θ · t) x (w x t) = Δ (θ · t) x

theorem main : H1 → H2 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H1_R1.H1 := by
  intro h1 h2 u₀ hu₀ hinv'
  have hinv : ∀ x : EuclideanSpace ℝ (Fin 3), ∀ s : ℝ, u₀ (x + s • e2) = u₀ x := hinv'
  have hu₀d : Differentiable ℝ u₀ := hu₀.smooth.differentiable (by simp)
  -- horizontal initial velocity and vertical initial component
  have hu₀h : InitialVelocityConditionPeriodic (fun y : EuclideanSpace ℝ (Fin 2) => P (u₀ (J y))) :=
    { div_free := div_init u₀ hu₀d hinv hu₀.div_free
      smooth := P.contDiff.comp (hu₀.smooth.comp J.contDiff)
      isOnePeriodic := by
        intro y i
        show P (u₀ (J (y + EuclideanSpace.single i 1))) = P (u₀ (J y))
        rw [map_add, J_single]
        exact congrArg P (hu₀.isOnePeriodic (J y) _) }
  obtain ⟨w, q, hw⟩ := h1 _ hu₀h
  have hθ₀s : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) => EuclideanSpace.proj (2 : Fin 3) (u₀ (J y))) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (hu₀.smooth.comp J.contDiff)
  have hθ₀p : IsOnePeriodic (fun y : EuclideanSpace ℝ (Fin 2) => EuclideanSpace.proj (2 : Fin 3) (u₀ (J y))) := by
    intro y i
    show EuclideanSpace.proj (2 : Fin 3) (u₀ (J (y + EuclideanSpace.single i 1))) =
      EuclideanSpace.proj (2 : Fin 3) (u₀ (J y))
    rw [map_add, J_single]
    exact congrArg _ (hu₀.isOnePeriodic (J y) _)
  obtain ⟨θ, hθs, hθp, hθ0, hθeq⟩ := h2 w _ hw.velocity_smooth hw.isOnePeriodic_velocity
    hw.div_free hθ₀s hθ₀p
  have hWs : ∀ t ∈ Ici (0 : ℝ), ContDiff ℝ ∞ (w · t) := fun t ht => slice_x hw.velocity_smooth ht
  have hφs : ∀ t ∈ Ici (0 : ℝ), ContDiff ℝ ∞ (θ · t) := fun t ht => slice_x hθs ht
  have hWd : ∀ t ∈ Ici (0 : ℝ), Differentiable ℝ (w · t) :=
    fun t ht => (hWs t ht).differentiable (by simp)
  have hφd : ∀ t ∈ Ici (0 : ℝ), Differentiable ℝ (θ · t) :=
    fun t ht => (hφs t ht).differentiable (by simp)
  have hW2 : ∀ t ∈ Ici (0 : ℝ), ContDiff ℝ 2 (w · t) := fun t ht => (hWs t ht).of_le (WithTop.coe_le_coe.mpr le_top)
  have hφ2 : ∀ t ∈ Ici (0 : ℝ), ContDiff ℝ 2 (θ · t) := fun t ht => (hφs t ht).of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨fun x t => J (w (P x) t) + θ (P x) t • e2, fun x t => q (P x) t, ?_⟩
  refine
    { navier_stokes := ?_
      div_free := ?_
      initial_condition := ?_
      velocity_smooth := ?_
      pressure_smooth := ?_
      isOnePeriodic_velocity := ?_
      isOnePeriodic_pressure := ?_ }
  · intro x t ht
    have ht' : t ∈ Ici (0 : ℝ) := ht
    have hPv : P (J (w (P x) t) + θ (P x) t • e2) = w (P x) t := by
      rw [map_add, PJ, map_smul, P_e2, smul_zero, add_zero]
    have hdt := dt_V (w (P x) ·) (θ (P x) ·) ht' (slice_t hw.velocity_smooth (P x) ht')
      (slice_t hθs (P x) ht')
    have hfd := fderiv_V_apply (w · t) (θ · t) x (J (w (P x) t) + θ (P x) t • e2)
      ((hWd t ht') (P x)) ((hφd t ht') (P x))
    have hlap := lap_V (w · t) (θ · t) x (hW2 t ht') (hφ2 t ht')
    have hq : DifferentiableAt ℝ (q · t) (P x) :=
      ((slice_x hw.pressure_smooth ht').differentiable (by simp)) (P x)
    have hgrad := grad_comp_P (q · t) x hq
    have hA := hw.navier_stokes (P x) t ht
    have hB := hθeq (P x) t ht
    rw [hPv] at hfd
    simp only [one_smul, Pi.zero_apply, add_zero] at hA ⊢
    rw [hdt, hfd, hlap, hgrad]
    have hA' : derivWithin (w (P x) ·) (Ici 0) t + fderiv ℝ (w · t) (P x) (w (P x) t) =
        Δ (w · t) (P x) - gradient (q · t) (P x) := hA
    calc J (derivWithin (w (P x) ·) (Ici 0) t) + derivWithin (θ (P x) ·) (Ici 0) t • e2 +
          (J (fderiv ℝ (w · t) (P x) (w (P x) t)) + fderiv ℝ (θ · t) (P x) (w (P x) t) • e2)
        = J (derivWithin (w (P x) ·) (Ici 0) t + fderiv ℝ (w · t) (P x) (w (P x) t)) +
          (derivWithin (θ (P x) ·) (Ici 0) t + fderiv ℝ (θ · t) (P x) (w (P x) t)) • e2 := by
          rw [map_add, add_smul]; abel
      _ = J (Δ (w · t) (P x)) + Δ (θ · t) (P x) • e2 - J (gradient (q · t) (P x)) := by
          rw [hA', hB, map_sub]; abel
  · intro x t ht
    exact (div_V (w · t) (θ · t) x ((hWd t ht) (P x)) ((hφd t ht) (P x))).trans
      (hw.div_free (P x) t ht)
  · intro x
    rw [hw.initial_condition, hθ0]
    have h := decomp (u₀ (J (P x)))
    change J (P (u₀ (J (P x)))) + (u₀ (J (P x))) 2 • e2 = u₀ x
    rw [h]
    have hx := hinv (J (P x)) (x 2)
    rw [decomp] at hx
    exact hx.symm
  · have h1s := smooth_comp hw.velocity_smooth
    have h2s := smooth_comp hθs
    have : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => J ((↿w) (P p.1, p.2)) + (↿θ) (P p.1, p.2) • e2)
        (univ ×ˢ Ici 0) :=
      (J.contDiff.comp_contDiffOn h1s).add (h2s.smul contDiffOn_const)
    exact this
  · exact smooth_comp hw.pressure_smooth
  · intro t ht x i
    have hw' : w (P (x + EuclideanSpace.single i 1)) t = w (P x) t :=
      per_comp (w · t) (hw.isOnePeriodic_velocity t ht) x i
    have hθ' : θ (P (x + EuclideanSpace.single i 1)) t = θ (P x) t :=
      per_comp (θ · t) (hθp t ht) x i
    show J (w (P (x + EuclideanSpace.single i 1)) t) + θ (P (x + EuclideanSpace.single i 1)) t • e2 =
      J (w (P x) t) + θ (P x) t • e2
    rw [hw', hθ']
  · intro t ht x i
    exact per_comp (q · t) (hw.isOnePeriodic_pressure t ht) x i

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H1_R1_H1_R1
