import OMAReductions.R_wp_in_parallelohedron_R1_H2_R1
import Mathlib

/-!
Affine Cartesian products of two lower-dimensional Dirichlet-Voronoi cells are affine images of
the Dirichlet-Voronoi cell of the orthogonal direct-sum lattice basis.
-/

open scoped BigOperators

namespace OMA.P_wp_in_parallelohedron_R1_H2_R1_H1

open OMA.S_wp_in_parallelohedron

private def splitIndexEquiv (d k : ℕ) (hk : k < d) : Fin k ⊕ Fin (d - k) ≃ Fin d where
  toFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr j => ⟨k + j.1, by omega⟩
  invFun m :=
    if h : m.1 < k then Sum.inl ⟨m.1, h⟩
    else Sum.inr ⟨m.1 - k, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.2]
    | inr j =>
      have h : ¬ (k + j.1 < k) := by omega
      simp [h]
  right_inv m := by
    by_cases h : m.1 < k
    · simp [h]
    · simp only [h, ↓reduceDIte]
      ext
      dsimp
      omega

private noncomputable def proj₁ {d k : ℕ} (hk : k < d)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i : Fin k => x ⟨i.1, by omega⟩)

private noncomputable def proj₂ {d k : ℕ} (hk : k < d)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d - k)) :=
  WithLp.toLp 2 (fun j : Fin (d - k) => x ⟨k + j.1, by omega⟩)

private noncomputable def splitEquiv {d k : ℕ} (hk : k < d) :
    (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (d - k))) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin d) where
  toFun p := WithLp.toLp 2 (fun m : Fin d =>
    if h : m.1 < k then p.1 ⟨m.1, h⟩ else p.2 ⟨m.1 - k, by omega⟩)
  invFun x := (proj₁ hk x, proj₂ hk x)
  map_add' p q := by
    ext m
    by_cases h : m.1 < k <;> simp [h]
  map_smul' r p := by
    ext m
    by_cases h : m.1 < k <;> simp [h]
  left_inv p := by
    ext i
    · simp [proj₁]
    · simp [proj₂]
  right_inv x := by
    ext m
    by_cases h : m.1 < k
    · simp [proj₁, h]
    · simp only [proj₂, h, ↓reduceDIte]
      exact congrArg (fun j : Fin d => x j) (Fin.ext (by dsimp; omega))

private lemma norm_sq_split {d k : ℕ} (hk : k < d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ‖proj₁ hk x‖ ^ 2 + ‖proj₂ hk x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hsum :
      (∑ m : Fin d, ‖x m‖ ^ 2) =
        ∑ y : Fin k ⊕ Fin (d - k), ‖x (splitIndexEquiv d k hk y)‖ ^ 2 :=
    (Fintype.sum_equiv (splitIndexEquiv d k hk) _ _ fun _ => rfl).symm
  rw [hsum, Fintype.sum_sum_type]
  rfl

private lemma proj₁_sub {d k : ℕ} (hk : k < d) (x v : EuclideanSpace ℝ (Fin d)) :
    proj₁ hk (x - v) = proj₁ hk x - proj₁ hk v := by
  ext i
  simp [proj₁]

private lemma proj₂_sub {d k : ℕ} (hk : k < d) (x v : EuclideanSpace ℝ (Fin d)) :
    proj₂ hk (x - v) = proj₂ hk x - proj₂ hk v := by
  ext j
  simp [proj₂]

private lemma proj₁_splitEquiv {d k : ℕ} (hk : k < d)
    (u : EuclideanSpace ℝ (Fin k)) (w : EuclideanSpace ℝ (Fin (d - k))) :
    proj₁ hk (splitEquiv hk (u, w)) = u := by
  have := (splitEquiv hk).left_inv (u, w)
  exact congrArg Prod.fst this

private lemma proj₂_splitEquiv {d k : ℕ} (hk : k < d)
    (u : EuclideanSpace ℝ (Fin k)) (w : EuclideanSpace ℝ (Fin (d - k))) :
    proj₂ hk (splitEquiv hk (u, w)) = w := by
  have := (splitEquiv hk).left_inv (u, w)
  exact congrArg Prod.snd this

theorem proof : OMA.R_wp_in_parallelohedron_R1_H2_R1.H1 := by
  intro d _hd P ⟨k, ⟨_hk1, hkd⟩, T, b₁, b₂, hP⟩
  let eIdx := splitIndexEquiv d k hkd
  let E := splitEquiv hkd
  let b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    ((b₁.prod b₂).map E).reindex eIdx
  have hb_inl : ∀ i : Fin k, b (eIdx (Sum.inl i)) = E (b₁ i, 0) := by
    intro i
    simp [b]
  have hb_inr : ∀ j : Fin (d - k), b (eIdx (Sum.inr j)) = E (0, b₂ j) := by
    intro j
    simp [b]
  have hmem_lat_iff : ∀ v : EuclideanSpace ℝ (Fin d),
      v ∈ lattice b ↔ proj₁ hkd v ∈ lattice b₁ ∧ proj₂ hkd v ∈ lattice b₂ := by
    intro v
    constructor
    · intro hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨m, rfl⟩
        rcases eIdx.surjective m with ⟨x, rfl⟩
        cases x with
        | inl i =>
          rw [hb_inl i, proj₁_splitEquiv, proj₂_splitEquiv]
          exact ⟨Submodule.subset_span ⟨i, rfl⟩, Submodule.zero_mem _⟩
        | inr j =>
          rw [hb_inr j, proj₁_splitEquiv, proj₂_splitEquiv]
          exact ⟨Submodule.zero_mem _, Submodule.subset_span ⟨j, rfl⟩⟩
      · have h01 : proj₁ hkd 0 = 0 := by ext i; rfl
        have h02 : proj₂ hkd 0 = 0 := by ext j; rfl
        rw [h01, h02]
        exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
      · intro x y _ _ hx hy
        refine ⟨?_, ?_⟩
        · have h1 : proj₁ hkd (x + y) = proj₁ hkd x + proj₁ hkd y := by ext i; simp [proj₁]
          rw [h1]
          exact Submodule.add_mem _ hx.1 hy.1
        · have h2 : proj₂ hkd (x + y) = proj₂ hkd x + proj₂ hkd y := by ext j; simp [proj₂]
          rw [h2]
          exact Submodule.add_mem _ hx.2 hy.2
      · intro a x _ hx
        refine ⟨?_, ?_⟩
        · have h1 : proj₁ hkd (a • x) = a • proj₁ hkd x := by ext i; simp [proj₁]
          rw [h1]
          exact Submodule.smul_mem _ a hx.1
        · have h2 : proj₂ hkd (a • x) = a • proj₂ hkd x := by ext j; simp [proj₂]
          rw [h2]
          exact Submodule.smul_mem _ a hx.2
    · rintro ⟨h1, h2⟩
      have hleft : E (proj₁ hkd v, 0) ∈ lattice b := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ h1
        · rintro _ ⟨i, rfl⟩
          rw [← hb_inl i]
          exact Submodule.subset_span ⟨eIdx (Sum.inl i), rfl⟩
        · show E (0, 0) ∈ lattice b
          rw [show ((0 : EuclideanSpace ℝ (Fin k)), (0 : EuclideanSpace ℝ (Fin (d - k)))) = 0 from rfl,
            map_zero]
          exact Submodule.zero_mem _
        · intro x y _ _ hx hy
          have hadd : E (x + y, 0) = E (x, 0) + E (y, 0) := by
            rw [← map_add]
            simp
          rw [hadd]
          exact Submodule.add_mem _ hx hy
        · intro a x _ hx
          have hsmul : E (a • x, 0) = a • E (x, 0) := by
            simpa using map_zsmul E a (x, (0 : EuclideanSpace ℝ (Fin (d - k))))
          rw [hsmul]
          exact Submodule.smul_mem _ a hx
      have hright : E (0, proj₂ hkd v) ∈ lattice b := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ h2
        · rintro _ ⟨j, rfl⟩
          rw [← hb_inr j]
          exact Submodule.subset_span ⟨eIdx (Sum.inr j), rfl⟩
        · show E (0, 0) ∈ lattice b
          rw [show ((0 : EuclideanSpace ℝ (Fin k)), (0 : EuclideanSpace ℝ (Fin (d - k)))) = 0 from rfl,
            map_zero]
          exact Submodule.zero_mem _
        · intro x y _ _ hx hy
          have hadd : E (0, x + y) = E (0, x) + E (0, y) := by
            rw [← map_add]
            simp
          rw [hadd]
          exact Submodule.add_mem _ hx hy
        · intro a x _ hx
          have hsmul : E (0, a • x) = a • E (0, x) := by
            simpa using map_zsmul E a ((0 : EuclideanSpace ℝ (Fin k)), x)
          rw [hsmul]
          exact Submodule.smul_mem _ a hx
      have hv_eq : v = E (proj₁ hkd v, 0) + E (0, proj₂ hkd v) := by
        rw [← map_add]
        have hpair : (proj₁ hkd v, (0 : EuclideanSpace ℝ (Fin (d - k)))) +
            ((0 : EuclideanSpace ℝ (Fin k)), proj₂ hkd v) = (proj₁ hkd v, proj₂ hkd v) := by
          ext <;> simp
        rw [hpair]
        exact (E.right_inv v).symm
      rw [hv_eq]
      exact Submodule.add_mem _ hleft hright
  refine ⟨T.symm, b, ?_⟩
  rw [hP, Set.image_image]
  have hcancel : (fun x => T.symm (T x)) ''
      {x : EuclideanSpace ℝ (Fin d) | proj₁ hkd x ∈ voronoiCell b₁ ∧ proj₂ hkd x ∈ voronoiCell b₂} =
      {x : EuclideanSpace ℝ (Fin d) | proj₁ hkd x ∈ voronoiCell b₁ ∧ proj₂ hkd x ∈ voronoiCell b₂} := by
    simp [Set.image_id']
  change (fun x => T.symm (T x)) ''
      {x : EuclideanSpace ℝ (Fin d) | proj₁ hkd x ∈ voronoiCell b₁ ∧ proj₂ hkd x ∈ voronoiCell b₂} =
      voronoiCell b
  rw [hcancel]
  ext x
  simp only [Set.mem_ofPred_eq, voronoiCell]
  constructor
  · rintro ⟨hx1, hx2⟩ v hv
    obtain ⟨hv1, hv2⟩ := (hmem_lat_iff v).mp hv
    have hle1 : ‖proj₁ hkd x‖ ≤ ‖proj₁ hkd x - proj₁ hkd v‖ := hx1 _ hv1
    have hle2 : ‖proj₂ hkd x‖ ≤ ‖proj₂ hkd x - proj₂ hkd v‖ := hx2 _ hv2
    have hsq : ‖x‖ ^ 2 ≤ ‖x - v‖ ^ 2 := by
      rw [norm_sq_split hkd x, norm_sq_split hkd (x - v), proj₁_sub, proj₂_sub]
      nlinarith [norm_nonneg (proj₁ hkd x), norm_nonneg (proj₂ hkd x),
        norm_nonneg (proj₁ hkd x - proj₁ hkd v), norm_nonneg (proj₂ hkd x - proj₂ hkd v)]
    nlinarith [norm_nonneg x, norm_nonneg (x - v)]
  · intro hx
    constructor
    · intro v₁ hv₁
      have hv : E (v₁, 0) ∈ lattice b :=
        (hmem_lat_iff _).mpr ⟨by rwa [proj₁_splitEquiv], by rw [proj₂_splitEquiv]; exact Submodule.zero_mem _⟩
      have hle : ‖x‖ ≤ ‖x - E (v₁, 0)‖ := hx _ hv
      have hsq : ‖x‖ ^ 2 ≤ ‖x - E (v₁, 0)‖ ^ 2 := by
        nlinarith [norm_nonneg x, norm_nonneg (x - E (v₁, 0))]
      rw [norm_sq_split hkd x, norm_sq_split hkd (x - E (v₁, 0)), proj₁_sub, proj₂_sub,
        proj₁_splitEquiv, proj₂_splitEquiv, sub_zero] at hsq
      nlinarith [norm_nonneg (proj₁ hkd x), norm_nonneg (proj₁ hkd x - v₁)]
    · intro v₂ hv₂
      have hv : E (0, v₂) ∈ lattice b :=
        (hmem_lat_iff _).mpr ⟨by rw [proj₁_splitEquiv]; exact Submodule.zero_mem _, by rwa [proj₂_splitEquiv]⟩
      have hle : ‖x‖ ≤ ‖x - E (0, v₂)‖ := hx _ hv
      have hsq : ‖x‖ ^ 2 ≤ ‖x - E (0, v₂)‖ ^ 2 := by
        nlinarith [norm_nonneg x, norm_nonneg (x - E (0, v₂))]
      rw [norm_sq_split hkd x, norm_sq_split hkd (x - E (0, v₂)), proj₁_sub, proj₂_sub,
        proj₁_splitEquiv, proj₂_splitEquiv, sub_zero] at hsq
      nlinarith [norm_nonneg (proj₂ hkd x), norm_nonneg (proj₂ hkd x - v₂)]

end OMA.P_wp_in_parallelohedron_R1_H2_R1_H1

theorem OMA.solution : OMA.R_wp_in_parallelohedron_R1_H2_R1.H1 :=
  OMA.P_wp_in_parallelohedron_R1_H2_R1_H1.proof
