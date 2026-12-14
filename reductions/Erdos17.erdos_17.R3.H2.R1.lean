import OMAReductions.R_Erdos17_erdos_17_R3
import Mathlib

/-!
# Removing higher powers from simultaneous translates

Count translations into prime powers, allowing any positive exponent at
each label. Even exponents are covered by one square table. Odd exponents
at least three have a separate sparse exceptional set independent of the
labels. Translating both tables back costs at most one copy per label.
-/

namespace OMA.R_Erdos17_erdos_17_R3_H2_R1

open Finset
open scoped Classical

private lemma shiftCover (X a p q k : ℕ) (hp : p ≤ X) (hq : q.Prime)
    (he : p - a = q^(k+1)) (hc : ¬ (p-a).Prime) :
    p ∈ (((Icc 1 X.sqrt).image fun b => b*b) ∪
      ((Icc 1 X).filter fun t => ∃ b j : ℕ, t = b^(2*j+3))).image (fun t => t+a) := by
  have hpos : 0 < p-a := he.symm ▸ pow_pos hq.pos _
  have hle : p-a ≤ X := (Nat.sub_le _ _).trans hp
  refine mem_image.mpr ⟨p-a, mem_union.mpr ?_, Nat.sub_add_cancel (by omega)⟩
  have hne : k ≠ 0 := by
    rintro rfl
    simp only [zero_add, pow_one] at he
    exact hc (he.symm ▸ hq)
  rcases Nat.even_or_odd (k+1) with ⟨j, hj⟩ | ⟨j, hj⟩
  · left
    rw [hj, pow_add] at he
    refine mem_image.mpr ⟨q^j, mem_Icc.mpr ⟨pow_pos hq.pos _, Nat.le_sqrt.mpr ?_⟩, he.symm⟩
    exact he.symm.le.trans hle
  · right
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, hle⟩, q, j-1, ?_⟩
    rw [← show k+1 = 2*(j-1)+3 by omega]
    exact he

/-- Quantitative correlation bound for the indicator of prime powers. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ m ≥ M, ∀ A : Fin (m+1) → ℕ,
    (∀ j, A j ≤ m*(m+1)) →
    (∀ q : ℕ, q.Prime → ∃ c : ZMod q, ∀ j, (A j : ZMod q) ≠ c) →
    let X := 2^(m^2)
    (m+1) * (X.sqrt + X.sqrt) <
      ((Ioc (m^6) X).filter fun p =>
        ∀ j, ∃ q k : ℕ, q.Prime ∧ p - A j = q^(k+1)).card

/-- A uniform bound for the distinct values of odd powers of degree at least three. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ X ≥ N,
    ((Icc 1 X).filter fun t => ∃ b j : ℕ, t = b^(2*j+3)).card ≤ X.sqrt

theorem main : H1 → H2 → OMA.R_Erdos17_erdos_17_R3.H2 := by
  rintro ⟨M, many⟩ ⟨N, sparse⟩
  refine ⟨max M N, fun m hm A hA hadm => ?_⟩
  let X : ℕ := 2^(m^2)
  have hX : N ≤ X := by
    have h := Nat.lt_two_pow_self (n := m^2)
    have hm' : N ≤ m := (le_max_right M N).trans hm
    dsimp [X]
    nlinarith
  let B := (Icc 1 X).filter fun t => ∃ b j : ℕ, t = b^(2*j+3)
  let T := ((Icc 1 X.sqrt).image fun b => b*b) ∪ B
  have ht : T.card ≤ X.sqrt + X.sqrt := by
    apply (card_union_le _ _).trans
    exact Nat.add_le_add (card_image_le.trans (by simp)) (sparse X hX)
  let U := univ.biUnion fun j : Fin (m+1) => T.image (fun t => t + A j)
  have hu : U.card ≤ (m+1) * (X.sqrt + X.sqrt) := by
    refine card_biUnion_le.trans ?_
    exact (sum_le_sum (fun j _ => card_image_le.trans ht)).trans (by simp)
  by_contra h
  apply (not_le.mpr (many m ((le_max_left M N).trans hm) A hA hadm))
  refine le_trans (card_le_card ?_) hu
  intro p hp
  obtain ⟨hi, power⟩ := mem_filter.mp hp
  obtain ⟨lo, up⟩ := mem_Ioc.mp hi
  have bad : ¬ ∀ j, (p - A j).Prime := fun all => h ⟨p, lo, up, all⟩
  obtain ⟨j, hj⟩ := not_forall.mp bad
  obtain ⟨q, k, hq, he⟩ := power j
  exact mem_biUnion.mpr ⟨j, mem_univ _, shiftCover X (A j) p q k up hq he hj⟩

end OMA.R_Erdos17_erdos_17_R3_H2_R1
