import OMAReductions.R_Green36_green_36_R2
import Mathlib

/-!
# A finite total-size criterion for the double product problem

Write M for the group order and S for the sum of the diagonal product sizes.
It suffices to find a single system with S^(2d) ≥ M^(3d-1) for each d ≥ 3.
Neither the number of pairs nor the smallest diagonal size is prescribed.

Cartesian products multiply S as well as M. After amplification, write the
order as q^(2d). The pairs of size below q^(2d-4) contribute at most
2 q^(3d-2), by disjointness of the two families separately. Each remaining
pair contributes at most the group order, so we can retain q^(d-2) pairs.
-/

namespace OMA.R_Green36_green_36_R2_H2_R1

open Green36 Filter
open scoped Pointwise Classical

/-- Amplification preserves the two exact counts and the disjointness condition. -/
def H1 : Prop :=
  ∀ (I H : Type) [Fintype I] [AddCommGroup H] [Finite H] (A B : I → Finset H),
    Green36Property A B → (∀ i, (A i).Nonempty ∧ (B i).Nonempty) →
    ∀ k : ℕ, 0 < k →
      ∃ (J K : Type) (_ : Fintype J) (_ : AddCommGroup K) (_ : Finite K)
        (C D : J → Finset K), Green36Property C D ∧
        (∀ j, (C j).Nonempty ∧ (D j).Nonempty) ∧
        Nat.card K = Nat.card H ^ k ∧
        (∑ j, (C j).card * (D j).card) = (∑ i, (A i).card * (B i).card) ^ k

/-- The remaining finite extremal problem, with only a total-size constraint. -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    ∃ (I H : Type) (_ : Fintype I) (_ : AddCommGroup H) (_ : Finite H)
      (A B : I → Finset H), Green36Property A B ∧
      (∀ i, (A i).Nonempty ∧ (B i).Nonempty) ∧ 2 ≤ Nat.card H ∧
      Nat.card H ^ (3*d-1) ≤ (∑ i, (A i).card * (B i).card) ^ (2*d)

private lemma rectangles {H K : Type} [AddCommGroup H] [AddCommGroup K]
    (A B : Finset H) (C D : Finset K) :
    letI : DecidableEq (H × K) := Classical.decEq _
    (A ×ˢ C) + (B ×ˢ D) = (A + B) ×ˢ (C + D) := by
  let _ : DecidableEq (H × K) := Classical.decEq _
  ext ⟨x, y⟩
  simp only [Finset.mem_add, Finset.mem_product]
  constructor
  · rintro ⟨⟨a, c⟩, ⟨ha, hc⟩, ⟨b, d⟩, ⟨hb, hd⟩, he⟩
    exact ⟨⟨a, ha, b, hb, congrArg Prod.fst he⟩, ⟨c, hc, d, hd, congrArg Prod.snd he⟩⟩
  · rintro ⟨⟨a, ha, b, hb, hx⟩, ⟨c, hc, d, hd, hy⟩⟩
    exact ⟨(a, c), ⟨ha, hc⟩, (b, d), ⟨hb, hd⟩, Prod.ext hx hy⟩

theorem amplify : H1 := by
  intro I H _ _ _ A B h hab k hk
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨I, H, inferInstance, inferInstance, inferInstance, A, B, h, hab,
      (pow_one _).symm, (pow_one _).symm⟩
  | succ k _ ih =>
    obtain ⟨J, K, _, _, _, C, D, h', hcd, hK, hS⟩ := ih
    let U (p : J × I) := C p.1 ×ˢ A p.2
    let V (p : J × I) := D p.1 ×ˢ B p.2
    refine ⟨J × I, K × H, inferInstance, inferInstance, inferInstance, U, V, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro p
      simp only [U, V, rectangles, Finset.card_product, h'.1, h.1]
      ring
    · intro p q r hqr
      simp only [U, V, rectangles, Finset.disjoint_left, Finset.mem_product]
      intro z hz hz'
      apply hqr
      exact Prod.ext
        (Classical.byContradiction fun he => Finset.disjoint_left.mp (h'.2 p.1 q.1 r.1 he) hz.1 hz'.1)
        (Classical.byContradiction fun he => Finset.disjoint_left.mp (h.2 p.2 q.2 r.2 he) hz.2 hz'.2)
    · intro p
      exact ⟨(hcd p.1).1.product (hab p.2).1, (hcd p.1).2.product (hab p.2).2⟩
    · rw [Nat.card_prod, hK, pow_succ]
    · rw [pow_succ, ← hS, Finset.sum_mul_sum, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      simp only [U, V, Finset.card_product]
      ring

private lemma packing {I H : Type} [Fintype I] [AddCommGroup H] [Finite H]
    {A B : I → Finset H} (h : Green36Property A B)
    (hne : ∀ i, (A i).Nonempty ∧ (B i).Nonempty) :
    (∑ i, (A i).card) ≤ Nat.card H ∧ (∑ i, (B i).card) ≤ Nat.card H := by
  let _ := Fintype.ofFinite H
  have bound (U : I → Finset H) (hu : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint U) :
      (∑ i, (U i).card) ≤ Nat.card H := by
    rw [← Finset.card_biUnion hu, Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  constructor
  · apply bound
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hi hj
    obtain ⟨y, hy⟩ := (hne i).2
    exact Finset.disjoint_left.mp (h.2 i j i hij.symm)
      (Finset.mem_add.mpr ⟨x, hi, y, hy, rfl⟩) (Finset.mem_add.mpr ⟨x, hj, y, hy, rfl⟩)
  · apply bound
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro y hi hj
    obtain ⟨x, hx⟩ := (hne i).1
    exact Finset.disjoint_left.mp (h.2 i i j hij)
      (Finset.mem_add.mpr ⟨x, hx, y, hi, rfl⟩) (Finset.mem_add.mpr ⟨x, hx, y, hj, rfl⟩)

private lemma extract_pairs {I H : Type} [Fintype I] [AddCommGroup H] [Finite H]
    {A B : I → Finset H} (h : Green36Property A B)
    (hne : ∀ i, (A i).Nonempty ∧ (B i).Nonempty) (n : ℕ)
    (hs : 3 * n * Nat.card H ≤ ∑ i, (A i).card * (B i).card) :
    ∃ C D : Fin n → Finset H, (∀ i, n^2 ≤ (C i).card * (D i).card) ∧
      Green36Property C D := by
  let good (i : I) := n^2 ≤ (A i).card * (B i).card
  let T := Finset.univ.filter good
  have single (i : I) : (A i).card * (B i).card ≤ Nat.card H := by
    let _ := Fintype.ofFinite H
    rw [← h.1, Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have est (i : I) : (A i).card * (B i).card ≤
      (if good i then Nat.card H else 0) + n * ((A i).card + (B i).card) := by
    split
    · exact (single i).trans (Nat.le_add_right _ _)
    · rename_i hg
      rw [zero_add]
      by_cases ha : (A i).card ≤ n
      · exact Nat.mul_le_mul ha (Nat.le_add_left _ _)
      have hb : (B i).card ≤ n := by
        by_contra hn
        exact hg (by unfold good; rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega))
      rw [mul_comm (A i).card]
      exact Nat.mul_le_mul hb (Nat.le_add_right _ _)
  have count : n ≤ T.card := by
    obtain ⟨ha, hb⟩ := packing h hne
    have ht : (∑ i, if good i then Nat.card H else 0) = T.card * Nat.card H := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have he := hs.trans (Finset.sum_le_sum (s := Finset.univ) fun i _ => est i)
    rw [Finset.sum_add_distrib, ht, ← Finset.mul_sum, Finset.sum_add_distrib] at he
    apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := H))
    nlinarith [Nat.mul_le_mul_left n (Nat.add_le_add ha hb)]
  let e : Fin n ↪ ↥T := (Fin.castLEEmb count).trans T.equivFin.symm.toEmbedding
  refine ⟨fun i => A (e i), fun i => B (e i), fun i => (Finset.mem_filter.mp (e i).property).2,
    fun i => h.1 (e i), ?_⟩
  intro i j k hjk
  exact h.2 (e i) (e j) (e k) (fun he => hjk (e.injective (Subtype.ext he)))

theorem main : H1 → H2 → OMA.R_Green36_green_36_R2.H2 := by
  intro tensor seed j hj
  apply frequently_atTop.mpr
  intro N
  let d := 4 * j + 2
  obtain ⟨I, H, _, _, _, A, B, h, hne, hM, hS⟩ := seed d (by unfold d; omega)
  let l := N + 3
  let q := Nat.card H ^ l
  let n := q ^ (4*j)
  have hl : 0 < l := by unfold l; omega
  have hq : l < q := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hM l)
  have h3 : 3 ≤ q := by unfold l at hq; omega
  have hpos : 0 < q := by omega
  have hn : N ≤ n := by
    calc
      N ≤ q := by unfold l at hq; omega
      _ = q^1 := (pow_one _).symm
      _ ≤ n := Nat.pow_le_pow_right hpos (by omega)
  obtain ⟨J, K, _, _, _, C, D, hcd, hncd, hK, hsum⟩ :=
    tensor I H A B h hne (2*d*l) (by unfold d; positivity)
  have order : Nat.card K = q^(2*d) := by
    rw [hK, mul_comm (2*d) l, pow_mul]
  have mass : 3 * n * Nat.card K ≤ ∑ i, (C i).card * (D i).card := by
    rw [order, hsum]
    calc
      _ ≤ q * n * q^(2*d) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
      _ = q^(3*d-1) := by
        unfold n
        rw [← pow_succ', ← pow_add, show 4*j+1+2*d = 3*d-1 by unfold d; omega]
      _ = (Nat.card H ^ (3*d-1)) ^ l := by
        unfold q
        rw [← pow_mul, ← pow_mul, mul_comm l]
      _ ≤ _ := by rw [pow_mul _ (2*d) l]; exact Nat.pow_le_pow_left hS l
  obtain ⟨U, V, large, prop⟩ := extract_pairs hcd hncd n mass
  have low (x : ℕ) (hx : n^2 ≤ x) : n^(2*j) ≤ x^j*n := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hx j).trans (Nat.le_mul_of_pos_right _ (pow_pos hpos _))
  refine ⟨n, hn, K, inferInstance, inferInstance, U, V, low _ ?_, ?_, fun i => low _ (large i), prop⟩
  · rw [order]
    unfold n
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hpos (by unfold d; omega)
  · rw [order]
    unfold n d
    rw [← pow_mul q (2 * (4*j+2)) j, ← pow_mul q (4*j) (2*j+1)]
    exact le_of_eq (congrArg (q ^ ·) (by ring : (2*(4*j+2))*j = 4*j*(2*j+1)))

end OMA.R_Green36_green_36_R2_H2_R1
