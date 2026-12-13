import OMAReductions.R_Green29_green_29_R1
import Mathlib

/-!
# Finite abelian models for the eighth-power inclusion

A finite model must preserve enough products to lift a witness which may lie
entirely outside the image of the original group. Fix a point t of the witness
and lift its translate by t^7 into A^4. The product of eight such lifts lies
in A^32. Its image agrees with that of an element of A^4 times the seventh
power of a lift of t^8. Injectivity on A^32 makes this an equality upstairs.
Reflecting eighth powers lets us undo the translation without any cardinality loss.
-/

open scoped Pointwise
open OMA.R_Green29_green_29_R1

namespace OMA.R_Green29_green_29_R1_H1_R1

set_option maxRecDepth 4000 in
private theorem lift_witness {G Q : Type} [CommGroup G] [CommGroup Q]
    [DecidableEq G] [DecidableEq Q] (A : Finset G) (φ : G →* Q)
    (hinj : Set.InjOn φ (↑(A ^ 32) : Set G))
    (hroot : ∀ x ∈ A ^ 4, (∃ t : Q, t ^ 8 = φ x) → ∃ b : G, b ^ 8 = x)
    (S : Finset Q) (hS : S ^ 8 ⊆ (A.image φ) ^ 4) :
    ∃ U : Finset G, S.card ≤ U.card ∧ U ^ 8 ⊆ A ^ 4 := by
  rw [← finset_pow_image_hom] at hS
  by_cases hs : S.Nonempty
  · obtain ⟨t, ht⟩ := hs
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp (hS (Finset.pow_mem_pow ht))
    obtain ⟨b, hb⟩ := hroot a ha ⟨t, he.symm⟩
    let T := (A ^ 4).filter fun x => φ x ∈ S * {t ^ 7}
    have him : T.image φ = S * {t ^ 7} := by
      ext y
      constructor
      · rintro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hx).2
      · intro hy
        have h8 : y ∈ S ^ 8 := by
          rw [show 8 = 1 + 7 by decide, pow_add, pow_one]
          exact Finset.mul_subset_mul (Finset.Subset.refl S)
            (Finset.singleton_subset_iff.mpr (Finset.pow_mem_pow ht)) hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hS h8)
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hy⟩, rfl⟩
    have h32 : T ^ 8 ⊆ A ^ 32 := by
      have hT : T ⊆ A ^ 4 := Finset.filter_subset _ _
      calc
        T ^ 8 ⊆ (A ^ 4) ^ 8 := by gcongr
        _ = A ^ 32 := (pow_mul A 4 8).symm
    have hprod : T ^ 8 ⊆ A ^ 4 * {a ^ 7} := by
      have hi : (T ^ 8).image φ ⊆ (A ^ 4 * {a ^ 7}).image φ := by
        rw [finset_pow_image_hom, him, mul_pow, Finset.singleton_pow, Finset.image_mul,
          Finset.image_singleton, map_pow, he, ← pow_mul, ← pow_mul, Nat.mul_comm 7 8]
        exact Finset.mul_subset_mul hS (Finset.Subset.refl _)
      intro x hx
      obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp (hi (Finset.mem_image_of_mem φ hx))
      have hy32 : y ∈ A ^ 32 := by
        have hsub : A ^ 4 * {a ^ 7} ⊆ A ^ 4 * (A ^ 4) ^ 7 :=
          Finset.mul_subset_mul (Finset.Subset.refl _)
            (Finset.singleton_subset_iff.mpr (Finset.pow_mem_pow ha))
        rw [← pow_mul A 4 7, ← pow_add A 4 (4 * 7), show 4 + 4 * 7 = 32 by decide] at hsub
        exact hsub hy
      have hyx : y = x := hinj (show y ∈ (↑(A ^ 32) : Set G) from hy32)
        (show x ∈ (↑(A ^ 32) : Set G) from h32 hx) heq
      rwa [← hyx]
    refine ⟨T * {(b ^ 7)⁻¹}, ?_, ?_⟩
    · rw [Finset.card_mul_singleton, ← Finset.card_mul_singleton S (t ^ 7), ← him]
      exact Finset.card_image_le
    · have hb8 : ((b ^ 7)⁻¹) ^ 8 = (a ^ 7)⁻¹ := by
        rw [inv_pow, ← pow_mul, Nat.mul_comm 7 8, pow_mul, hb]
      rw [mul_pow, Finset.singleton_pow, hb8]
      have hsub : T ^ 8 * {(a ^ 7)⁻¹} ⊆ A ^ 4 * {a ^ 7} * {(a ^ 7)⁻¹} :=
        Finset.mul_subset_mul hprod (Finset.Subset.refl _)
      rw [mul_assoc, Finset.singleton_mul_singleton, mul_inv_cancel,
        show ({1} : Finset G) = 1 from rfl, mul_one] at hsub
      exact hsub
  · exact ⟨∅, by simp [Finset.not_nonempty_iff_eq_empty.mp hs], by simp⟩

/-- The combinatorial estimate restricted to finite abelian groups. -/
def H1 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (Q : Type) [CommGroup Q] [Finite Q] [DecidableEq Q],
      ∀ m : ℕ, 1 ≤ m → ∀ A : Finset Q,
        IsApproximateSubgroup ((2 : ℝ) ^ m) (A : Set Q) →
        ∃ S : Finset Q, C * ((2 : ℝ) ^ m) ^ (-c) * (A.card : ℝ) ≤ (S.card : ℝ) ∧
          S ^ 8 ⊆ A ^ 4

/-- Finite separation in a finitely generated abelian group, with detection
of eighth powers. One can seek a quotient by sufficiently divisible powers
using the decomposition into a free part and a finite torsion part. -/
def H2 : Prop :=
  ∀ (G : Type) [CommGroup G] (B : Finset G),
    let L := Subgroup.closure (B : Set G)
    ∀ D : Finset L, ∃ (Q : Type) (_ : CommGroup Q) (_ : Finite Q) (φ : L →* Q),
      Set.InjOn φ (D : Set L) ∧
      ∀ x ∈ D, (∃ t : Q, t ^ 8 = φ x) → ∃ b : L, b ^ 8 = x

theorem main : H1 → H2 → OMA.R_Green29_green_29_R1.H1 := by
  classical
  rintro ⟨C, c, hC, hc, hfin⟩ hsep
  refine ⟨C, c, hC, hc, ?_⟩
  intro G g _ hcomm m hm A hA
  let : CommGroup G := { g with mul_comm := hcomm }
  obtain ⟨B, X, hcard, hmem, hX⟩ := pullback_approx_subgroup_to_closure A hA
  let L := Subgroup.closure (B : Set G)
  obtain ⟨Q, gQ, fQ, φ, hinj, hroot⟩ := hsep G B (X ^ 32)
  have hone : (1 : L) ∈ X := hX.one_mem
  have hsub : X ⊆ X ^ 32 := by
    simpa only [pow_one] using
      (Finset.pow_subset_pow (Finset.Subset.refl X) hone (by decide : 1 ≤ 32))
  have himcard : (X.image φ).card = X.card :=
    Finset.card_image_iff.mpr (hinj.mono (Finset.coe_subset.mpr hsub))
  have him : IsApproximateSubgroup ((2 : ℝ) ^ m) (↑(X.image φ) : Set Q) := by
    rw [Finset.coe_image]
    exact hX.image φ
  obtain ⟨S, hsize, hpow⟩ := hfin Q m hm _ him
  have h4 : X ^ 4 ⊆ X ^ 32 :=
    Finset.pow_subset_pow (Finset.Subset.refl X) hone (by decide)
  have hreflect : ∀ x ∈ X ^ 4, (∃ t : Q, t ^ 8 = φ x) → ∃ b : L, b ^ 8 = x := by
    set_option maxRecDepth 4000 in
      exact fun x hx => hroot x (h4 hx)
  obtain ⟨U, hU, hU8⟩ := lift_witness X φ hinj hreflect S hpow
  refine ⟨U.image L.subtype, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ L.subtype_injective]
    rw [himcard, hcard] at hsize
    exact hsize.trans (Nat.cast_le.mpr hU)
  · have hXA : X.image L.subtype ⊆ A := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      exact (hmem x).mp hx
    rw [← finset_pow_image_hom]
    calc
      (U ^ 8).image L.subtype ⊆ (X ^ 4).image L.subtype := Finset.image_subset_image hU8
      _ = (X.image L.subtype) ^ 4 := finset_pow_image_hom _ _ _
      _ ⊆ A ^ 4 := by gcongr

end OMA.R_Green29_green_29_R1_H1_R1
