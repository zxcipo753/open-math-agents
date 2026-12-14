import OMAReductions.R_Arxiv_1207_5099_conjecture_R1_H2_R1

/-!
At time 100 t² the exceptional prime sums at most t occupy distinct
points of a t by t box. All larger primes survive sieving by factors
up to t. This leaves separate estimates for parity and sieve survivors.
-/

namespace OMA.R_Arxiv_1207_5099_conjecture_R1_H2_R1_H2_R1

open Arxiv.«1207.5099» Finset

/-- An eventual lower bound for the number of changes of parity. -/
def H1 : Prop :=
  ∀ a p : ℕ, 0 < a → a < p → p.Prime → a % 2 = 1 → 3 ≤ p → p % 4 = 3 →
    let s := fun i : ℕ => (step^[i]) (a,p)
    Function.Injective s → ∃ L : ℕ, ∀ t ≥ L,
      25 * t^2 ≤ ((range (100 * t^2)).filter fun i =>
        ((s i).1 + (s i).2) % 2 = 1).card

/-- A bound on the sifted set along a cofinal sequence of scales. -/
def H2 : Prop :=
  ∀ a p : ℕ, 0 < a → a < p → p.Prime → a % 2 = 1 → 3 ≤ p → p % 4 = 3 →
    let s := fun i : ℕ => (step^[i]) (a,p)
    Function.Injective s → ∀ L : ℕ, ∃ t ≥ L,
      ((range (100 * t^2)).filter fun i =>
        t < ((s i).1 + (s i).2).minFac).card ≤ 4 * t^2

theorem main : H1 → H2 → OMA.R_Arxiv_1207_5099_conjecture_R1_H2_R1.H2 := by
  intro parity sieve a p ha hap hp ho h3 h4 s inj N
  obtain ⟨L, lower⟩ := parity a p ha hap hp ho h3 h4 inj
  obtain ⟨t, ht, upper⟩ := sieve a p ha hap hp ho h3 h4 inj (max N L)
  have low := lower t (by omega)
  refine ⟨100 * t^2, by nlinarith [show N ≤ t by omega], ?_⟩
  let u := fun i => (s i).1 + (s i).2
  let I := range (100 * t^2)
  let P := I.filter fun i => (u i).Prime
  let O := I.filter fun i => u i % 2 = 1
  let E := P.filter fun i => u i ≤ t
  have small : E.card ≤ t^2 := by
    have sub : E.image s ⊆ range t ×ˢ range t := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨hi, le⟩ := mem_filter.mp hi
      have pos : ∀ j, 0 < (s j).1 ∧ 0 < (s j).2 := by
        intro j
        induction j with
        | zero => exact ⟨ha, hp.pos⟩
        | succ j ih =>
          have eq : s (j+1) = step (s j) := Function.iterate_succ_apply' _ _ _
          rw [eq]
          refine ⟨ih.2, ?_⟩
          change 0 < subprimePart ((s j).1 + (s j).2)
          unfold subprimePart
          split_ifs <;> first | omega | exact Nat.div_pos (Nat.minFac_le (by omega)) (Nat.minFac_pos _)
      have := pos i
      unfold u at le
      exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
    simpa only [card_image_of_injective _ inj, card_product, card_range, sq] using card_le_card sub
  have large : (P.filter fun i => ¬ u i ≤ t).card ≤ 4 * t^2 := by
    refine le_trans (card_le_card ?_) upper
    intro i hi
    obtain ⟨hi, gt⟩ := mem_filter.mp hi
    obtain ⟨hi, pr⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, (show t < (u i).minFac by rw [Nat.Prime.minFac_eq pr]; omega)⟩
  have splitP := card_filter_add_card_filter_not (s := P) (fun i => u i ≤ t)
  have splitO := card_filter_add_card_filter_not (s := O) (fun i => (u i).Prime)
  have common : (O.filter fun i => (u i).Prime).card ≤ P.card :=
    card_le_card fun i hi => by
      obtain ⟨hi, pr⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, pr⟩
  have rest : (O.filter fun i => ¬ (u i).Prime) =
      I.filter fun i => ¬ (u i).Prime ∧ u i % 2 = 1 := by
    ext i
    simp [O, and_assoc, and_comm]
  rw [rest] at splitO
  change 25 * t^2 ≤ O.card at low
  change 4 * P.card ≤ (I.filter fun i => ¬ (u i).Prime ∧ u i % 2 = 1).card
  unfold E at small
  omega

end OMA.R_Arxiv_1207_5099_conjecture_R1_H2_R1_H2_R1
