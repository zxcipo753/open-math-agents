import OMAStatements.S_arxiv_1802_04227
import Mathlib

namespace OMA.R_arxiv_1802_04227_R1

open Finset OMA.S_arxiv_1802_04227

/-- One admissible seed size suffices. State the seed on any copy of its point set.
    A single block attains equality in the expansion bound. -/
def H1 : Prop :=
  ∀ q r : ℕ, 2 ≤ r → r < q → ∀ k : ℕ,
    ∃ m : ℕ, q < m ∧ Admissible m q r ∧
      ∀ (n : ℕ) (U : Finset (Fin n)), U.card = m →
      ∃ I : Finset (Finset (Fin n)),
        (∀ B ∈ I, B.card = q ∧ B ⊆ U) ∧
        (∀ T : Finset (Fin n), T.card = r → T ⊆ U → ∃! B, B ∈ I ∧ T ⊆ B) ∧
        ∀ A ⊆ I, 0 < A.card → A.card ≤ k →
          (q - r) * A.card + r ≤ (A.sup id).card ∧
          (2 ≤ A.card → (q - r) * A.card + r < (A.sup id).card)

/-- Cover all r-sets outside a fixed hole. Small groups of exterior blocks
    expand both in total and when only vertices outside the hole are counted. -/
def H2 : Prop :=
  ∀ q r : ℕ, 2 ≤ r → r < q → ∀ k m : ℕ, q < m → Admissible m q r →
    ∃ D : ℕ, ∀ n > D, Admissible n q r →
      ∃ (U : Finset (Fin n)) (E : Finset (Finset (Fin n))), U.card = m ∧
        (∀ B ∈ E, B.card = q ∧ (B ∩ U).card < r) ∧
        (∀ T : Finset (Fin n), T.card = r → ¬ T ⊆ U → ∃! B, B ∈ E ∧ T ⊆ B) ∧
        ∀ A ⊆ E, 0 < A.card → A.card ≤ k →
          (q - r) * A.card < (A.sup id \ U).card ∧
          (2 ≤ A.card → (q - r) * A.card + r < (A.sup id).card)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1802_04227.main := by
  intro seed ext q r hr hq k
  obtain ⟨m, hm, ha, hi⟩ := seed q r hr hq k
  obtain ⟨D, hD⟩ := ext q r hr hq k m hm ha
  refine ⟨D, ?_⟩
  intro n hn had
  obtain ⟨U, E, hU, hE, covE, growE⟩ := hD n hn had
  obtain ⟨I, hI, covI, growI⟩ := hi n U hU
  refine ⟨I ∪ E, ⟨?_, ?_⟩, ?_⟩
  · intro B hB
    exact (mem_union.mp hB).elim (fun b => (hI B b).1) (fun b => (hE B b).1)
  · intro T hT
    by_cases ht : T ⊆ U
    · obtain ⟨B, ⟨b, t⟩, uniq⟩ := covI T hT ht
      refine ⟨B, ⟨mem_union_left _ b, t⟩, ?_⟩
      rintro C ⟨c, u⟩
      rcases mem_union.mp c with ci | ce
      · exact uniq C ⟨ci, u⟩
      · have hle := card_le_card (subset_inter u ht)
        exact ((hE C ce).2.not_ge (hT ▸ hle)).elim
    · obtain ⟨B, ⟨b, t⟩, uniq⟩ := covE T hT ht
      refine ⟨B, ⟨mem_union_right _ b, t⟩, ?_⟩
      rintro C ⟨c, u⟩
      rcases mem_union.mp c with ci | ce
      · exact (ht (u.trans (hI C ci).2)).elim
      · exact uniq C ⟨ce, u⟩
  · intro j L htwo hk hsub hconf
    obtain ⟨_, hsize, hj, _⟩ := hconf
    change (L.sup id).card = j at hj
    have hmax : (L.sup id).card ≤ (q - r) * L.card + r := by
      rw [hj, hsize, kappa]
      have := Nat.lt_mul_div_succ (j - r - 1) (show 0 < q - r by omega)
      omega
    let A := L ∩ I
    let B := L \ I
    have hab : B.card + A.card = L.card := card_sdiff_add_card_inter L I
    have ai : A ⊆ I := inter_subset_right
    have al : A ⊆ L := inter_subset_left
    have bl : B ⊆ L := sdiff_subset
    have be : B ⊆ E := by
      intro C hc
      exact (mem_union.mp (hsub (bl hc))).resolve_left (mem_sdiff.mp hc).2
    have va : A.sup id ⊆ L.sup id := sup_mono al
    have vb : B.sup id ⊆ L.sup id := sup_mono bl
    by_cases az : A.card = 0
    · have heq : B.card = L.card := by omega
      have hb := (growE B be (by omega) (by omega)).2 (by omega)
      rw [heq] at hb
      exact hb.not_ge ((card_le_card vb).trans hmax)
    by_cases bz : B.card = 0
    · have heq : A.card = L.card := by omega
      have ha' := (growI A ai (by omega) (by omega)).2 (by omega)
      rw [heq] at ha'
      exact ha'.not_ge ((card_le_card va).trans hmax)
    have au : A.sup id ⊆ U := Finset.sup_le fun C hc => (hI C (ai hc)).2
    have inside := (growI A ai (by omega) (by omega)).1.trans
      (card_le_card (subset_inter va au))
    have outside := (growE B be (by omega) (by omega)).1.trans_le
      (card_le_card (show B.sup id \ U ⊆ L.sup id \ U from
        fun _ hx => mem_sdiff.mpr ⟨vb (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩))
    have htotal := card_sdiff_add_card_inter (L.sup id) U
    rw [← hab, Nat.mul_add] at hmax
    omega

end OMA.R_arxiv_1802_04227_R1
