import OMAReductions.R_Emirp_infinitude_question_R1_H1_R1
import Mathlib

/-! A fourth-root sieve followed by subtraction of the first prime divisor
in the interval up to the cube root. -/

namespace OMA.R_Emirp_infinitude_question_R1_H1_R1_H1_R1

open Finset

private def block (k : ℕ) : Finset ℕ :=
  (Ico (10 ^ k) (10 ^ (k + 1))).filter fun p =>
    p.Prime ∧ (p / 10 ^ k = 1 ∨ p / 10 ^ k = 3 ∨ p / 10 ^ k = 7 ∨ p / 10 ^ k = 9) ∧
      p / 10 ^ k < p % 10

private def band (X : ℕ) : Finset ℕ :=
  (Icc 2 X).filter fun q => q.Prime ∧ X < q ^ 4 ∧ q ^ 3 ≤ X

private def fibre (k q : ℕ) : Finset ℕ :=
  (block k).filter fun p => q ∣ Emirp.reverse10 p ∧
    ((Ico 2 q).filter fun r => r ∣ Emirp.reverse10 p) = ∅

/-- The initial sieve leaves a reserve for the next range of divisors. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, let X := 10 ^ (k + 1)
    X / (6 * (k + 1) ^ 2) + X / (21 * (k + 1) ^ 2) ≤
      ((block k).filter fun p => X < (Emirp.reverse10 p).minFac ^ 4).card

/-- An averaged upper bound for divisibility by q after removal of all
smaller factors. Each summand uses only congruence conditions on reversals. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, let X := 10 ^ (k + 1)
    (∑ q ∈ band X, (fibre k q).card) ≤ X / (21 * (k + 1) ^ 2)

theorem main : H1 → H2 → OMA.R_Emirp_infinitude_question_R1_H1_R1.H1 := by
  rintro ⟨A, initial⟩ ⟨B, loss⟩
  refine ⟨max A B, ?_⟩
  intro k hk
  let X : ℕ := 10 ^ (k + 1)
  let S := (block k).filter fun p => X < (Emirp.reverse10 p).minFac ^ 4
  let T := (block k).filter fun p => X < (Emirp.reverse10 p).minFac ^ 3
  have cover : S ⊆ T ∪ (band X).biUnion (fibre k) := by
    intro p hp
    obtain ⟨hb, h4⟩ := mem_filter.mp hp
    let q := (Emirp.reverse10 p).minFac
    change X < q ^ 4 at h4
    apply mem_union.mpr
    by_cases h3 : X < q ^ 3
    · exact Or.inl (mem_filter.mpr ⟨hb, h3⟩)
    have hX : 1 ≤ X := Nat.one_le_pow _ _ (by decide)
    have ne : Emirp.reverse10 p ≠ 1 := by
      intro he
      have hq : q = 1 := by simp [q, he]
      rw [hq, one_pow] at h4
      exact h4.not_ge hX
    have prime : q.Prime := Nat.minFac_prime ne
    have upper : q ≤ X := (Nat.le_self_pow (by decide : 3 ≠ 0) q).trans (le_of_not_gt h3)
    have hq : q ∈ band X :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨prime.two_le, upper⟩, prime, h4, le_of_not_gt h3⟩
    refine Or.inr (mem_biUnion.mpr ⟨q, hq, ?_⟩)
    unfold fibre
    refine mem_filter.mpr ⟨hb, Nat.minFac_dvd _, ?_⟩
    apply Finset.filter_eq_empty_iff.mpr
    intro r hr hd
    obtain ⟨low, high⟩ := mem_Ico.mp hr
    exact high.not_ge (Nat.minFac_le_of_dvd low hd)
  have h₁ : X / (6 * (k + 1) ^ 2) + X / (21 * (k + 1) ^ 2) ≤ S.card :=
    initial k (by omega)
  have h₂ : ((band X).biUnion (fibre k)).card ≤ X / (21 * (k + 1) ^ 2) :=
    card_biUnion_le.trans (loss k (by omega))
  have h₃ := (card_le_card cover).trans (card_union_le _ _)
  have count : X / (6 * (k + 1) ^ 2) ≤ T.card := by omega
  simpa only [T, block, filter_filter, and_assoc, X] using count

end OMA.R_Emirp_infinitude_question_R1_H1_R1_H1_R1
