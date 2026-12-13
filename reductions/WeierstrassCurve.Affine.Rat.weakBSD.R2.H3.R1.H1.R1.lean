import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H3_R1
import Mathlib

/-!
# An odd-prime descent test after quadratic base change

Pair the rational curve with a complementary twist. The product has a simple
zero, so only one finite quotient of the group over the quadratic field needs
to be controlled. The transfer to the two rational groups need only reach
doubles. At an odd prime this suffices to recover every free coordinate of
both groups, even when their torsion has order divisible by that prime.

The auxiliary curve and field are existential. The two properties used of
the twist construction are the product identity and the image of transfer.
The simple-zero point input is used only on the auxiliary curve.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H3_R1_H1_R1

open Submodule

/-- Finite generation over the ground field. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point

/-- Complementary nonvanishing with product continuation and paired transfer. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L → ∀ j : ℕ, j ≤ 1 →
    analyticOrderAt L 1 = j →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : DecidableEq K),
      Module.finrank ℚ K = 2 ∧ IsEmpty (K →+* ℝ) ∧
      ∃ (W : WeierstrassCurve.Affine ℚ) (_ : W.IsElliptic) (U : ℂ → ℂ),
        HasseWeil.HasAnalyticContinuation W U ∧ analyticOrderAt U 1 = ↑(1 - j) ∧
        HasseWeil.HasAnalyticContinuation (E.baseChange K) (L * U) ∧
        ∃ tr : (E.baseChange K).toAffine.Point →+ E.Point × W.Point,
          ∀ z, ∃ y, tr y = (2 : ℕ) • z

/-- A rational point of infinite order at a simple central zero. -/
def H3 : Prop :=
  ∀ (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic] (U : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation W U → analyticOrderAt U 1 = 1 →
    ∃ P : W.Point, Function.Injective (zmultiplesHom W.Point P)

/-- At a simple zero over the quadratic field, one odd prime suffices.
Positivity rules out infinite quotients under the cardinality convention. -/
def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] [DecidableEq K],
    Module.finrank ℚ K = 2 → IsEmpty (K →+* ℝ) → ∀ F : ℂ → ℂ,
    HasseWeil.HasAnalyticContinuation (E.baseChange K) F → analyticOrderAt F 1 = 1 →
    ∃ p : ℕ, p.Prime ∧ Odd p ∧
      let D := Nat.card ((E.baseChange K).toAffine.Point ⧸
        (nsmulAddMonoidHom (α := (E.baseChange K).toAffine.Point) p).range)
      0 < D ∧ D < p ^ 2

section Descent

variable (A B : Type) [AddCommGroup A] [AddCommGroup B]
  [Module.Finite ℤ A] [Module.Finite ℤ B]

/-- Reduction of the free coordinates is onto for every modulus. -/
theorem residue_coordinates (p : ℕ) :
    ∃ f : A →+ (Fin (Module.finrank ℤ A) → ZMod p), Function.Surjective f := by
  let T := torsion ℤ A
  have hr : Module.finrank ℤ (A ⧸ T) = Module.finrank ℤ A :=
    finrank_quotient_eq_of_le_torsion (le_refl T)
  let e := (Module.finBasisOfFinrankEq ℤ (A ⧸ T) hr).equivFun
  let f : A →+ (Fin (Module.finrank ℤ A) → ZMod p) :=
    { toFun := fun a i => (e (T.mkQ a) i : ZMod p)
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  refine ⟨f, fun v => ?_⟩
  choose z hz using fun i => ZMod.intCast_surjective (v i)
  obtain ⟨a, ha⟩ := T.mkQ_surjective (e.symm z)
  refine ⟨a, funext fun i => ?_⟩
  change (e (T.mkQ a) i : ZMod p) = v i
  rw [ha, e.apply_symm_apply]
  exact hz i

/-- In an abelian group killed by an odd modulus, doubling is onto. -/
theorem half_residue {V : Type} [AddCommGroup V] {p : ℕ} (hp : Odd p)
    (kill : ∀ v : V, p • v = 0) (v : V) : ∃ w : V, (2 : ℕ) • w = v := by
  obtain ⟨k, rfl⟩ := hp
  have h := kill v
  rw [add_smul, one_smul, mul_smul] at h
  exact ⟨-(k • v), by rw [smul_neg]; exact neg_eq_of_add_eq_zero_right h⟩

/-- The paired trace forces a lower bound on the upstairs index. -/
theorem joint_index {G : Type} [AddCommGroup G] (tr : G →+ A × B)
    (ht : ∀ z, ∃ y, tr y = (2 : ℕ) • z) (p : ℕ) (hp : Odd p)
    (hpos : 0 < Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) p).range)) :
    p ^ (Module.finrank ℤ A + Module.finrank ℤ B) ≤
      Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) p).range) := by
  let V := (Fin (Module.finrank ℤ A) → ZMod p) × (Fin (Module.finrank ℤ B) → ZMod p)
  have kill (v : V) : p • v = 0 := by
    ext i
    · change p • (v.1 i) = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    · change p • (v.2 i) = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨f, hf⟩ := residue_coordinates A p
  obtain ⟨g, hg⟩ := residue_coordinates B p
  let φ : G →+ V := (f.prodMap g).comp tr
  have hs : Function.Surjective φ := by
    intro v
    obtain ⟨⟨u, w⟩, he⟩ := half_residue hp kill v
    obtain ⟨a, ha⟩ := hf u
    obtain ⟨b, hb⟩ := hg w
    obtain ⟨y, hy⟩ := ht (a, b)
    refine ⟨y, ?_⟩
    change (f.prodMap g) (tr y) = v
    rw [hy, map_nsmul]
    change (2 : ℕ) • (f a, g b) = v
    rwa [ha, hb]
  let N := (nsmulAddMonoidHom (α := G) p).range
  have hN : N ≤ φ.ker := by
    rintro _ ⟨y, rfl⟩
    change φ (p • y) = 0
    rw [map_nsmul, kill]
  let ψ := QuotientAddGroup.lift N φ hN
  have hψ : Function.Surjective ψ := by
    intro v
    obtain ⟨y, rfl⟩ := hs v
    exact ⟨QuotientAddGroup.mk' N y, QuotientAddGroup.lift_mk N hN y⟩
  let : Finite (G ⧸ N) := Nat.finite_of_card_ne_zero hpos.ne'
  have h := Nat.card_le_card_of_surjective ψ hψ
  simpa only [V, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_add] using h

theorem positive_rank (P : A) (hP : Function.Injective (zmultiplesHom A P)) :
    0 < Module.finrank ℤ A := by
  by_contra! hz
  obtain ⟨n, hn, he⟩ := Module.finrank_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hz) P
  exact hn (hP (by simpa only [zmultiplesHom_apply, zero_zsmul] using he))

end Descent

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H3_R1.H1 := by
  intro hfg haux hpoint hdesc E hE L hL j hj hord
  obtain ⟨K, iK, iN, iD, hdeg, him, W, hW, U, hU, hu, hprod, tr, ht⟩ :=
    haux E L hL j hj hord
  have := hfg E
  have := hfg W
  have hs : analyticOrderAt (L * U) 1 = 1 := by
    rw [analyticOrderAt_mul (hL.1 1) (hU.1 1), hord, hu, ← Nat.cast_add,
      Nat.add_sub_of_le hj, Nat.cast_one]
  obtain ⟨p, hprime, hp, hpos, hlt⟩ := hdesc E K hdeg him (L * U) hprod hs
  have hlt' := lt_of_le_of_lt (joint_index E.Point W.Point tr ht p hp hpos) hlt
  have hsum : Module.finrank ℤ E.Point + Module.finrank ℤ W.Point < 2 := by
    by_contra! h
    exact hlt'.not_ge (Nat.pow_le_pow_right hprime.pos h)
  by_cases hj0 : j = 0
  · subst j
    obtain ⟨P, hP⟩ := hpoint W U hU (by simpa using hu)
    have := positive_rank W.Point P hP
    omega
  · omega

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H3_R1_H1_R1
