import OMAReductions.R_Erdos1087_erdos_1087_R2_H2_R2
import Mathlib

/-!
# Two distribution estimates for pinned isosceles triangles

Fix a base endpoint b. Join a center a to another endpoint c when the
circle about a through b also contains c. The two degrees are the circle
occupancy away from b and the number of centers on the bisector of bc.
Charge each incidence to its lower degree end, breaking ties toward a.

Two centers cannot share two neighbors since both circles already contain b.
Consequently k charges at a vertex require k disjoint sets of at least k-1
other vertices on its own side. For a charged base the strict inequality
even gives k disjoint sets of size at least k. Only intermediate thresholds
remain. Summing the two distribution functions costs one harmonic factor.
-/

namespace OMA.R_Erdos1087_erdos_1087_R2_H2_R2_H2_R2

open Finset
open scoped EuclideanGeometry Classical

private lemma layers {α : Type} (s : Finset α) (f : α → ℕ) (n : ℕ)
    (h : ∀ p ∈ s, f p ≤ n) :
    (∑ p ∈ s, f p) = ∑ k ∈ Icc 1 n, (s.filter fun p => k ≤ f p).card := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have he : ((Icc 1 n).filter fun k => k ≤ f p) = Icc 1 (f p) := by
    ext k
    simp only [mem_filter, mem_Icc]
    have := h p hp
    omega
  rw [← card_filter, he, Nat.card_Icc]
  omega

private lemma integrate {P : Finset ℝ²} (hn : 0 < P.card) (f : ℝ² × ℝ² → ℕ)
    (hsize : ∀ p ∈ P ×ˢ P, f p ≤ P.card)
    (r : ℕ → ℕ) (cap : ∀ p ∈ P ×ˢ P, ∀ k ≤ f p, r k < P.card)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (tail : ∀ k : ℕ, (P.card : ℝ) ^ δ < k → r k < P.card →
      (k : ℝ) * ((P ×ˢ P).filter fun p => k ≤ f p).card ≤ C * (P.card : ℝ) ^ (2 + δ)) :
    ((∑ p ∈ P ×ˢ P, f p : ℕ) : ℝ) ≤
      (C + 1) * (1 + 1 / δ) * (P.card : ℝ) ^ (2 + (δ + δ)) := by
  let n := P.card
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hn0 : (0 : ℝ) < n := by linarith
  let B := (C + 1) * (n : ℝ) ^ (2 + δ)
  have hB : 0 ≤ B := by unfold B; positivity
  have ht (k : ℕ) (hk : k ∈ Icc 1 n) :
      (((P ×ˢ P).filter fun p => k ≤ f p).card : ℝ) ≤ B * (k : ℝ)⁻¹ := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (mem_Icc.mp hk).1
    rw [← div_eq_mul_inv, le_div_iff₀ hk0, mul_comm]
    by_cases small : (k : ℝ) ≤ (n : ℝ) ^ δ
    · have hs : (((P ×ˢ P).filter fun p => k ≤ f p).card : ℝ) ≤ (n : ℝ) ^ 2 := by
        rw [sq]
        exact_mod_cast (card_filter_le _ _).trans_eq (card_product P P)
      calc
        _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg small hs (by positivity)
          (by positivity)
        _ = (n : ℝ) ^ (2 + δ) := by rw [Real.rpow_add hn0, Real.rpow_two, mul_comm]
        _ ≤ B := le_mul_of_one_le_left (by positivity) (by linarith)
    by_cases hr : r k < n
    · exact (tail k (lt_of_not_ge small) hr).trans (mul_le_mul_of_nonneg_right
        (by linarith : C ≤ C + 1) (by positivity))
    have he : ((P ×ˢ P).filter fun p => k ≤ f p) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      exact hr (cap p (mem_filter.mp hp).1 k (mem_filter.mp hp).2)
    simpa [he] using hB
  have hh : (∑ k ∈ Icc 1 n, (k : ℝ)⁻¹) ≤ (1 + 1 / δ) * (n : ℝ) ^ δ := by
    have bound := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc] at bound
    push_cast at bound
    apply bound.trans
    have one := Real.one_le_rpow hn' hδ.le
    have log := Real.log_le_rpow_div hn0.le hδ
    rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
    exact add_le_add one log
  rw [layers _ _ n hsize, Nat.cast_sum]
  refine (sum_le_sum ht).trans ?_
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left hh hB).trans
  change B * _ ≤ (C + 1) * (1 + 1 / δ) * (n : ℝ) ^ (2 + (δ + δ))
  unfold B
  rw [← add_assoc (2 : ℝ) δ δ, Real.rpow_add hn0 (2 + δ)]
  exact le_of_eq (by ring)

/-- Count legs with k or more partners whose bisectors are at least as rich
as the pinned circle with the original endpoint removed. -/
def H1 : Prop :=
  let Inc (b a c : ℝ²) : Prop :=
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ dist a b = dist a c
  let rim (P : Finset ℝ²) (b a : ℝ²) : Finset ℝ² :=
    P.filter (Inc b a)
  let axis (P : Finset ℝ²) (b c : ℝ²) : Finset ℝ² :=
    P.filter fun a => Inc b a c
  let legCount (P : Finset ℝ²) (p : ℝ² × ℝ²) : ℕ :=
    (P.filter fun c => Inc p.1 p.2 c ∧
      (rim P p.1 p.2).card ≤ (axis P p.1 c).card).card
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℝ²) (k : ℕ),
    (P.card : ℝ) ^ δ < k → k * (k - 1) < P.card →
    (k : ℝ) * ((P ×ˢ P).filter fun p => k ≤ legCount P p).card ≤
      C * (P.card : ℝ) ^ (2 + δ)

/-- Count bases with k or more centers for which the punctured circle
is strictly richer than the bisector. -/
def H2 : Prop :=
  let Inc (b a c : ℝ²) : Prop :=
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ dist a b = dist a c
  let rim (P : Finset ℝ²) (b a : ℝ²) : Finset ℝ² :=
    P.filter (Inc b a)
  let axis (P : Finset ℝ²) (b c : ℝ²) : Finset ℝ² :=
    P.filter fun a => Inc b a c
  let baseCount (P : Finset ℝ²) (p : ℝ² × ℝ²) : ℕ :=
    (P.filter fun a => Inc p.1 a p.2 ∧
      (axis P p.1 p.2).card < (rim P p.1 a).card).card
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℝ²) (k : ℕ),
    (P.card : ℝ) ^ δ < k → k * k < P.card →
    (k : ℝ) * ((P ×ˢ P).filter fun p => k ≤ baseCount P p).card ≤
      C * (P.card : ℝ) ^ (2 + δ)

theorem main : H1 → H2 → OMA.R_Erdos1087_erdos_1087_R2_H2_R2.H2 := by
  intro hleg hbase ε hε
  let Inc (b a c : ℝ²) : Prop :=
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ dist a b = dist a c
  let rim (P : Finset ℝ²) (b a : ℝ²) : Finset ℝ² :=
    P.filter (Inc b a)
  let axis (P : Finset ℝ²) (b c : ℝ²) : Finset ℝ² :=
    P.filter fun a => Inc b a c
  let legCount (P : Finset ℝ²) (p : ℝ² × ℝ²) : ℕ :=
    (P.filter fun c => Inc p.1 p.2 c ∧
      (rim P p.1 p.2).card ≤ (axis P p.1 c).card).card
  let baseCount (P : Finset ℝ²) (p : ℝ² × ℝ²) : ℕ :=
    (P.filter fun a => Inc p.1 a p.2 ∧
      (axis P p.1 p.2).card < (rim P p.1 a).card).card
  have unique {b a d c e : ℝ²} (had : a ≠ d)
      (hac : Inc b a c) (hae : Inc b a e) (hdc : Inc b d c) (hde : Inc b d e) :
      e = c := by
    have flip {x y : ℝ²} (h : Inc b x y) : dist y x = dist b x := by
      rw [dist_comm y x, dist_comm b x, h.2.2.2]
    exact (EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (V := ℝ²)
      (by simp) had hac.2.2.1 rfl (flip hac) (flip hae) rfl (flip hdc) (flip hde)).resolve_left
        hae.2.2.1.symm

  have branches {P S : Finset ℝ²} {x : ℝ²} (hx : x ∈ P)
      (F : ℝ² → Finset ℝ²) {k m : ℕ} (hk : k ≤ S.card)
      (hF : ∀ y ∈ S, F y ⊆ P ∧ m + 1 ≤ (F y).card)
      (huniq : ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ F y, w ∈ F z → w ≠ x → y = z) :
      k * m < P.card := by
    let G (y : ℝ²) := (F y).erase x
    have dis : (S : Set ℝ²).PairwiseDisjoint G := by
      intro y hy z hz hne
      apply disjoint_left.mpr
      intro w hw hw'
      exact hne (huniq y hy z hz w (mem_erase.mp hw).2 (mem_erase.mp hw').2
        (mem_erase.mp hw).1)
    have sub : S.biUnion G ⊆ P.erase x := by
      intro w hw
      obtain ⟨y, hy, hwy⟩ := mem_biUnion.mp hw
      exact mem_erase.mpr ⟨(mem_erase.mp hwy).1, (hF y hy).1 (mem_erase.mp hwy).2⟩
    calc
      k * m ≤ S.card * m := Nat.mul_le_mul_right _ hk
      _ = ∑ _ ∈ S, m := by simp
      _ ≤ ∑ y ∈ S, (G y).card := by
        apply sum_le_sum
        intro y hy
        have := (hF y hy).2
        unfold G
        by_cases h : x ∈ F y
        · have := card_erase_add_one h
          omega
        · rw [erase_eq_of_notMem h]
          omega
      _ = (S.biUnion G).card := (card_biUnion dis).symm
      _ ≤ (P.erase x).card := card_le_card sub
      _ < P.card := card_erase_lt_of_mem hx

  have leg_cap {P : Finset ℝ²} {b a : ℝ²} (ha : a ∈ P) {k : ℕ}
      (hk : k ≤ legCount P (b, a)) : k * (k - 1) < P.card := by
    have le : k ≤ (rim P b a).card := by
      refine hk.trans (card_le_card ?_)
      intro y hy
      exact mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.1⟩
    by_cases h : k = 0
    · simpa [h] using card_pos.mpr (show P.Nonempty from ⟨a, ha⟩)
    apply branches ha (axis P b) hk
    · intro c hc
      have hd : k ≤ (axis P b c).card := le.trans (mem_filter.mp hc).2.2
      exact ⟨filter_subset _ _, by omega⟩
    · intro c hc e he d hdc hde hda
      exact unique hda (mem_filter.mp hde).2 (mem_filter.mp hdc).2
        (mem_filter.mp he).2.1 (mem_filter.mp hc).2.1

  have base_cap {P : Finset ℝ²} {b c : ℝ²} (hc : c ∈ P) {k : ℕ}
      (hk : k ≤ baseCount P (b, c)) : k * k < P.card := by
    have le : k ≤ (axis P b c).card := by
      refine hk.trans (card_le_card ?_)
      intro y hy
      exact mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.1⟩
    apply branches hc (rim P b) hk
    · intro a ha
      exact ⟨filter_subset _ _, Nat.succ_le_of_lt (le.trans_lt (mem_filter.mp ha).2.2)⟩
    · intro a ha d hd e hea hed hec
      by_contra h
      exact hec (unique h (mem_filter.mp ha).2.1 (mem_filter.mp hea).2
        (mem_filter.mp hd).2.1 (mem_filter.mp hed).2)

  have charges (P : Finset ℝ²) :
      ((P ×ˢ (P ×ˢ P)).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
        dist t.1 t.2.1 = dist t.1 t.2.2)).card =
      (∑ p ∈ P ×ˢ P, legCount P p) + ∑ p ∈ P ×ˢ P, baseCount P p := by
    rw [card_filter, sum_product, sum_product, sum_product]
    simp only [sum_product]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    simp only [legCount, baseCount, card_filter]
    conv_rhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    by_cases h : (rim P b a).card ≤ (axis P b c).card
    · simp [h, not_lt.mpr h, Inc]
    · simp [h, lt_of_not_ge h, Inc]

  let δ := ε / 2
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨A, hA, ha⟩ := hleg δ hδ
  obtain ⟨B, hB, hb⟩ := hbase δ hδ
  refine ⟨(A + 1) * (1 + 1 / δ) + (B + 1) * (1 + 1 / δ), by positivity, ?_⟩
  intro P
  rcases P.eq_empty_or_nonempty with rfl | hp
  · simp [Real.zero_rpow (by linarith : (2 : ℝ) + ε ≠ 0)]
  have L := integrate (card_pos.mpr hp) (legCount P) (fun _ _ => card_filter_le _ _)
    (fun k => k * (k - 1)) (fun _ h _ hk => leg_cap (mem_product.mp h).2 hk)
    hδ hA (ha P)
  have R := integrate (card_pos.mpr hp) (baseCount P) (fun _ _ => card_filter_le _ _)
    (fun k => k * k) (fun _ h _ hk => base_cap (mem_product.mp h).2 hk)
    hδ hB (hb P)
  rw [charges, Nat.cast_add, add_mul, ← show δ + δ = ε by unfold δ; ring]
  exact add_le_add L R

end OMA.R_Erdos1087_erdos_1087_R2_H2_R2_H2_R2
