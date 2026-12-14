import OMAStatements.S_wp_borromean_rings

/-!
# `SE(3)` Group-Action Symmetry Reduction (`f 0 = id`) for Borromean Rings (`R1`)

Unconditionally proves that orientation-preserving rigid motions (`IsRigidMotion`) form a group
under composition and explicit inversion `x ↦ Aᵀ x - Aᵀ b`.

Using this `SE(3)` group structure, reduces `OMA.S_wp_borromean_rings.main` to:
- `H1`: Every rigid motion preserves ambient isotopy to `borromeanLink` (path-connectedness of `SE(3)`).
- `H2`: Existence of a triple of unknots (at least one noncircular) with no pairwise-disjoint rigid
  Borromean placement normalized by fixing `f 0 = id`.
-/

namespace OMA.R_wp_borromean_rings_R1

open OMA.S_wp_borromean_rings

private lemma isRigidMotion_comp {f g : Space → Space}
    (hf : IsRigidMotion f) (hg : IsRigidMotion g) : IsRigidMotion (f ∘ g) := by
  rcases hf with ⟨A, b, hA, hdetA, hfEq⟩
  rcases hg with ⟨B, c, hB, hdetB, hgEq⟩
  refine ⟨A * B, A.mulVec c + b, ?_, ?_, ?_⟩
  · calc
      (A * B).transpose * (A * B) = B.transpose * (A.transpose * A * B) := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.transpose A B]
      _ = B.transpose * (1 * B) := by rw [hA]
      _ = B.transpose * B := by rw [Matrix.one_mul]
      _ = 1 := hB
  · rw [Matrix.det_mul, hdetA, hdetB, one_mul]
  · intro x
    simp only [Function.comp_apply, hfEq, hgEq, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    abel

private lemma isRigidMotion_inv {f : Space → Space} (hf : IsRigidMotion f) :
    ∃ g : Space → Space, IsRigidMotion g ∧ (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) := by
  rcases hf with ⟨A, b, hA, hdetA, hfEq⟩
  have hunit : IsUnit A.det := by rw [hdetA]; exact isUnit_one
  have hAAt : A * A.transpose = 1 := by
    rw [(Matrix.inv_eq_left_inv hA).symm]
    exact Matrix.mul_nonsing_inv A hunit
  refine ⟨fun y => A.transpose.mulVec y + (- A.transpose.mulVec b), ?_, ?_, ?_⟩
  · refine ⟨A.transpose, - A.transpose.mulVec b, ?_, ?_, fun _ => rfl⟩
    · simpa [Matrix.transpose_transpose] using hAAt
    · rw [Matrix.det_transpose, hdetA]
  · intro x
    dsimp only
    rw [hfEq, Matrix.mulVec_add, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
    abel
  · intro y
    dsimp only
    rw [hfEq, Matrix.mulVec_add, Matrix.mulVec_mulVec, hAAt, Matrix.one_mulVec,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec, hAAt, Matrix.one_mulVec]
    abel

/-- Every orientation-preserving rigid motion preserves ambient isotopy to `borromeanLink`. -/
def H1 : Prop :=
  ∀ g : Space → Space, IsRigidMotion g → ∀ L : Set Space,
    AmbientIsotopic L borromeanLink → AmbientIsotopic (g '' L) borromeanLink

/-- Normalized obstruction: some triple of unknots (at least one noncircular) resists every rigid
Borromean placement with `f 0 = id`. -/
def H2 : Prop :=
  ∃ K : Fin 3 → Set Space,
    (∀ i, IsUnknot (K i)) ∧ (∃ i, ¬ IsRoundCircle (K i)) ∧
    ¬ ∃ f : Fin 3 → Space → Space,
      f 0 = id ∧
      (∀ i, IsRigidMotion (f i)) ∧
      (Pairwise fun i j => Disjoint ((f i) '' (K i)) ((f j) '' (K j))) ∧
      AmbientIsotopic (⋃ i, (f i) '' (K i)) borromeanLink

theorem main : H1 → H2 → type_of% @OMA.S_wp_borromean_rings.main := by
  intro h1 h2
  rcases h2 with ⟨K, hUnk, hNonCirc, hNoNorm⟩
  refine ⟨K, hUnk, hNonCirc, ?_⟩
  rintro ⟨f, hRigid, hDisj, hIso⟩
  rcases isRigidMotion_inv (hRigid 0) with ⟨g, hgRigid, hgf, hfg⟩
  have hgInj : Function.Injective g := fun x y hxy => by
    have := congrArg (f 0) hxy
    rwa [hfg, hfg] at this
  apply hNoNorm
  refine ⟨fun i => g ∘ f i, ?_, ?_, ?_, ?_⟩
  · funext x
    exact hgf x
  · intro i
    exact isRigidMotion_comp hgRigid (hRigid i)
  · intro i j hij
    rw [Set.image_comp, Set.image_comp]
    exact Set.disjoint_image_of_injective hgInj (hDisj hij)
  · have hUnion : (⋃ i, (g ∘ f i) '' (K i)) = g '' (⋃ i, (f i) '' (K i)) := by
      rw [Set.image_iUnion]
      refine Set.iUnion_congr (fun i => ?_)
      rw [Set.image_comp]
    rw [hUnion]
    exact h1 g hgRigid (⋃ i, (f i) '' (K i)) hIso

end OMA.R_wp_borromean_rings_R1
