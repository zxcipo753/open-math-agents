import OMAStatements.S_wp_in_parallelohedron

/-!
# Dimension-0 Discharge, Standard Integer-Lattice Normalization (`ℤᵈ`), and `1 ≤ d ≤ 5` vs. `d ≥ 6` Frontier Split for Voronoi's Parallelohedron Conjecture

Unconditionally proves:
1. Dimension `d = 0`: every nonempty subset of `ℝ⁰` equals `Set.univ`, which is already the
   Voronoi cell of the empty basis via the identity affine map.
2. Standard integer-lattice normalization (`ℤᵈ`): for every parallelohedron `P ⊂ ℝᵈ` tiling by
   translates of a lattice `lattice b`, applying the linear isomorphism `L = b.equiv e (Equiv.refl)`
   to the standard orthonormal basis `e = (EuclideanSpace.basisFun (Fin d) ℝ).toBasis` produces a
   polytope `P' = L '' P` tiling `ℝᵈ` by translates of the standard integer lattice `lattice e`,
   and any affine equivalence `A'` taking `P'` to a Voronoi cell composes with `L` to give
   `(L.toAffineEquiv.trans A') '' P = voronoiCell b'`.

Splits Voronoi's conjecture cleanly along the classical dimension boundary into:
- `H1`: known low dimensions `1 ≤ d ≤ 5` (Voronoi, Delone, Štogrin, Engel) for standard
  `ℤᵈ`-tiling parallelohedra;
- `H2`: the open frontier `6 ≤ d` for standard `ℤᵈ`-tiling parallelohedra.
-/

namespace OMA.R_wp_in_parallelohedron_R3

open OMA.S_wp_in_parallelohedron

private lemma map_lattice_equiv {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    let L := b.equiv e (Equiv.refl (Fin d))
    (L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) '' lattice b = lattice e := by
  intro e L
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change L x ∈ Submodule.span ℤ (Set.range e)
    have hmem : (L.toLinearMap.restrictScalars ℤ) x ∈
        Submodule.map (L.toLinearMap.restrictScalars ℤ) (Submodule.span ℤ (Set.range b)) :=
      Submodule.mem_map_of_mem hx
    rw [Submodule.map_span] at hmem
    have hrange : (L.toLinearMap.restrictScalars ℤ) '' Set.range b = Set.range e := by
      ext z
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, by simp [L]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨b i, ⟨i, rfl⟩, by simp [L]⟩
    rwa [hrange] at hmem
  · intro hy
    refine ⟨L.symm y, ?_, L.apply_symm_apply y⟩
    change L.symm y ∈ Submodule.span ℤ (Set.range b)
    have hmem : (L.symm.toLinearMap.restrictScalars ℤ) y ∈
        Submodule.map (L.symm.toLinearMap.restrictScalars ℤ) (Submodule.span ℤ (Set.range e)) :=
      Submodule.mem_map_of_mem hy
    rw [Submodule.map_span] at hmem
    have hrange : (L.symm.toLinearMap.restrictScalars ℤ) '' Set.range e = Set.range b := by
      ext z
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, by simp [L]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨e i, ⟨i, rfl⟩, by simp [L]⟩
    rwa [hrange] at hmem

private lemma dim_zero_discharge (P : Set (EuclideanSpace ℝ (Fin 0)))
    (hP : IsParallelohedron P) :
    ∃ (A : EuclideanSpace ℝ (Fin 0) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 0))
      (b : Module.Basis (Fin 0) ℝ (EuclideanSpace ℝ (Fin 0))),
      A '' P = voronoiCell b := by
  obtain ⟨_, ⟨x₀, hx₀⟩, _⟩ := hP
  have hx₀P : x₀ ∈ P := interior_subset hx₀
  refine ⟨AffineEquiv.refl ℝ _, (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis, ?_⟩
  ext x
  simp only [AffineEquiv.coe_refl, Set.image_id, voronoiCell, Set.mem_ofPred_eq]
  constructor
  · intro _ v _
    have hx : x = 0 := Subsingleton.elim x 0
    have hv : v = 0 := Subsingleton.elim v 0
    simp [hx, hv]
  · intro _
    have : x = x₀ := Subsingleton.elim x x₀
    rwa [this]

/-- Known low dimensions `1 ≤ d ≤ 5` normalized to standard integer-lattice `ℤᵈ` tilings. -/
def H1 : Prop :=
  ∀ (d : ℕ), 1 ≤ d → d ≤ 5 →
    ∀ (P : Set (EuclideanSpace ℝ (Fin d))),
      (∃ S : Finset (EuclideanSpace ℝ (Fin d)), P = convexHull ℝ (S : Set _)) →
      (interior P).Nonempty →
      let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (∀ x, ∃ v ∈ lattice e, x - v ∈ P) →
      (∀ v ∈ lattice e, ∀ w ∈ lattice e, v ≠ w →
        Disjoint ((fun x => v + x) '' interior P) ((fun x => w + x) '' interior P)) →
      ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
        (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
        A '' P = voronoiCell b

/-- Open frontier `6 ≤ d` normalized to standard integer-lattice `ℤᵈ` tilings. -/
def H2 : Prop :=
  ∀ (d : ℕ), 6 ≤ d →
    ∀ (P : Set (EuclideanSpace ℝ (Fin d))),
      (∃ S : Finset (EuclideanSpace ℝ (Fin d)), P = convexHull ℝ (S : Set _)) →
      (interior P).Nonempty →
      let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (∀ x, ∃ v ∈ lattice e, x - v ∈ P) →
      (∀ v ∈ lattice e, ∀ w ∈ lattice e, v ≠ w →
        Disjoint ((fun x => v + x) '' interior P) ((fun x => w + x) '' interior P)) →
      ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
        (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
        A '' P = voronoiCell b

theorem main : H1 → H2 → type_of% @OMA.S_wp_in_parallelohedron.main := by
  classical
  intro h1 h2 d P hP
  by_cases hd0 : d = 0
  · subst hd0
    exact dim_zero_discharge P hP
  · obtain ⟨⟨S, hS⟩, hint, b, hcov, hdisj⟩ := hP
    let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    let L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      b.equiv e (Equiv.refl (Fin d))
    let hL_homeo : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
      L.toContinuousLinearEquiv.toHomeomorph
    let P' : Set (EuclideanSpace ℝ (Fin d)) := (L : EuclideanSpace ℝ (Fin d) → _) '' P
    have hlat : (L : EuclideanSpace ℝ (Fin d) → _) '' lattice b = lattice e :=
      map_lattice_equiv b
    have hP'_poly : ∃ S' : Finset (EuclideanSpace ℝ (Fin d)), P' = convexHull ℝ (S' : Set _) := by
      refine ⟨S.image L, ?_⟩
      dsimp only [P']
      rw [hS, Finset.coe_image]
      exact L.toLinearMap.image_convexHull (S : Set _)
    have hP'_int_eq : interior P' = (L : EuclideanSpace ℝ (Fin d) → _) '' interior P := by
      change interior (hL_homeo '' P) = hL_homeo '' interior P
      exact (hL_homeo.image_interior P).symm
    have hP'_int : (interior P').Nonempty := by
      rw [hP'_int_eq]
      exact hint.image _
    have hP'_cov : ∀ x, ∃ v ∈ lattice e, x - v ∈ P' := by
      intro x
      obtain ⟨v, hv, hxv⟩ := hcov (L.symm x)
      refine ⟨L v, ?_, ?_⟩
      · rw [← hlat]
        exact ⟨v, hv, rfl⟩
      · refine ⟨L.symm x - v, hxv, ?_⟩
        rw [map_sub, L.apply_symm_apply]
    have hP'_disj : ∀ v ∈ lattice e, ∀ w ∈ lattice e, v ≠ w →
        Disjoint ((fun x => v + x) '' interior P') ((fun x => w + x) '' interior P') := by
      intro v' hv' w' hw' hne
      rw [← hlat] at hv' hw'
      obtain ⟨v, hv, rfl⟩ := hv'
      obtain ⟨w, hw, rfl⟩ := hw'
      have hvw : v ≠ w := fun h => hne (congrArg L h)
      rw [Set.disjoint_left]
      rintro z ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, heq⟩
      rw [hP'_int_eq] at hp₁ hp₂
      obtain ⟨q₁, hq₁, rfl⟩ := hp₁
      obtain ⟨q₂, hq₂, rfl⟩ := hp₂
      have hqeq : v + q₁ = w + q₂ := by
        apply L.injective
        rw [map_add, map_add]
        exact heq.symm
      exact Set.disjoint_left.mp (hdisj v hv w hw hvw)
        ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, hqeq.symm⟩
    have hres : ∃ (A' : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
        (b' : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
        A' '' P' = voronoiCell b' := by
      by_cases hd5 : d ≤ 5
      · exact h1 d (by omega) hd5 P' hP'_poly hP'_int hP'_cov hP'_disj
      · exact h2 d (by omega) P' hP'_poly hP'_int hP'_cov hP'_disj
    obtain ⟨A', b', hA'⟩ := hres
    refine ⟨L.toAffineEquiv.trans A', b', ?_⟩
    rw [← hA']
    ext z
    simp [P']

end OMA.R_wp_in_parallelohedron_R3
