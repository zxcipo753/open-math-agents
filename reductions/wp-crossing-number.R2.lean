import OMAStatements.S_wp_crossing_number

/-!
# Small-Cardinality Discharge (`|A| ≤ 3`) and Parity Split (`4 ≤ |A|`) for the Crossing Number / Halving-Line Conjecture (`R2`)

Unconditionally proves `halvingLines A = A.card.choose 2` whenever `A.card ≤ 3` (discharging the
conjecture for `|A| ≤ 3`), and splits `4 ≤ |A|` into even cardinalities (`H1`) and odd
cardinalities (`5 ≤ |A|`, `H2`).
-/

open OMA.S_wp_crossing_number

namespace OMA.R_wp_crossing_number_R2

private lemma halvingLines_eq_choose_of_card_le_three (A : Finset P) (hA : A.card ≤ 3) :
    halvingLines A = A.card.choose 2 := by
  classical
  unfold halvingLines
  have hfilt : (A.powersetCard 2).filter (fun T : Finset P => ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧
      (((A.filter (fun r => 0 < side p q r)).card : ℤ) -
        (A.filter (fun r => side p q r < 0)).card).natAbs ≤ 1) = A.powersetCard 2 := by
    rw [Finset.filter_eq_self]
    intro T hT
    rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hTcard
    refine ⟨p, by simp, q, by simp, hpq, ?_⟩
    have hside_p : side p q p = 0 := by unfold side; ring
    have hside_q : side p q q = 0 := by unfold side; ring
    have hdisj : Disjoint (A.filter fun r => 0 < side p q r) (A.filter fun r => side p q r < 0) := by
      rw [Finset.disjoint_filter]
      intro r _ h1 h2
      linarith
    have hsub : (A.filter fun r => 0 < side p q r) ∪ (A.filter fun r => side p q r < 0) ⊆
        A \ {p, q} := by
      intro r hr
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton] at hr ⊢
      rcases hr with ⟨hrA, hpos⟩ | ⟨hrA, hneg⟩
      · refine ⟨hrA, ?_⟩
        rintro (rfl | rfl) <;> linarith
      · refine ⟨hrA, ?_⟩
        rintro (rfl | rfl) <;> linarith
    have hcard_union : (A.filter fun r => 0 < side p q r).card +
        (A.filter fun r => side p q r < 0).card ≤ (A \ {p, q}).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub
    have hcard_sdiff : (A \ {p, q}).card = A.card - 2 := by
      rw [Finset.card_sdiff_of_subset hTsub, Finset.card_pair hpq]
    omega
  rw [hfilt, Finset.card_powersetCard]

/-- Even-cardinality case (`4 ≤ A.card`, `Even A.card`). -/
def H1 : Prop :=
  ∀ A : Finset P, GeneralPosition A → 4 ≤ A.card → Even A.card →
    (∀ B : Finset P, GeneralPosition B → B.card = A.card → rectCross A ≤ rectCross B) →
    ∀ B : Finset P, GeneralPosition B → B.card = A.card → halvingLines B ≤ halvingLines A

/-- Odd-cardinality case (`5 ≤ A.card`, `Odd A.card`). -/
def H2 : Prop :=
  ∀ A : Finset P, GeneralPosition A → 5 ≤ A.card → Odd A.card →
    (∀ B : Finset P, GeneralPosition B → B.card = A.card → rectCross A ≤ rectCross B) →
    ∀ B : Finset P, GeneralPosition B → B.card = A.card → halvingLines B ≤ halvingLines A

theorem main : H1 → H2 → type_of% @OMA.S_wp_crossing_number.main := by
  intro h1 h2 A hgp hmin B hgpB hcard
  by_cases hle3 : A.card ≤ 3
  · rw [halvingLines_eq_choose_of_card_le_three A hle3,
      halvingLines_eq_choose_of_card_le_three B (hcard.trans_le hle3), hcard]
  · rcases Nat.even_or_odd A.card with hev | hodd
    · exact h1 A hgp (by omega) hev hmin B hgpB hcard
    · obtain ⟨k, hk⟩ := hodd
      exact h2 A hgp (by omega) ⟨k, hk⟩ hmin B hgpB hcard

end OMA.R_wp_crossing_number_R2
