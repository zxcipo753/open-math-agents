import OMAReductions.R_Erdos562_erdos_562_R1_H2_R1_H1_R1
import Mathlib

/-!
Count vertex sets supporting two disjoint monochromatic cliques. The
cliques may have different colours, and each union is counted only once.
A sparse family of these unions allows a sample of size 3n to be cleaned
in two stages. First hit every sampled union, then remove one remaining
clique, which necessarily meets all the others.
-/

open Finset Filter Real
open scoped Classical

namespace OMA.R_Erdos562_erdos_562_R1_H2_R1_H1_R1_H1_R1

/-- Sparse packing condition on a quadratically larger ground set. -/
def H1 : Prop :=
  ∃ A : ℕ, 0 < A ∧ ∀ᶠ m : ℕ in atTop,
    let n := ⌈2 * exp (exp (m : ℝ))⌉₊
    ∃ c : Finset (Fin (3*n*n)) → Bool,
      (((univ : Finset (Fin (3*n*n))).powersetCard (2*(A*m))).filter fun U =>
        ∃ X Y : Finset (Fin (3*n*n)), X.card = A*m ∧ Y.card = A*m ∧ Disjoint X Y ∧
          (∃ b, ∀ e ⊆ X, e.card = 3 → c e = b) ∧
          (∃ b, ∀ e ⊆ Y, e.card = 3 → c e = b) ∧ X ∪ Y = U).card ≤ n * n^(2*(A*m))

/-- Upper bound for the inclusion probability of a fixed set in a
uniform sample without replacement, after clearing denominators. -/
def H2 : Prop :=
  ∀ N k d : ℕ, 0 < d → k*d ≤ N → ∀ U : Finset (Fin N),
    (((univ : Finset (Fin N)).powersetCard k).filter fun S => U ⊆ S).card * d^U.card ≤
      (univ.powersetCard k : Finset (Finset (Fin N))).card

lemma hit {N : ℕ} (S : Finset (Fin N)) (F : Finset (Finset (Fin N)))
    (h : ∀ U ∈ F, U.Nonempty) :
    ∃ T ⊆ S, S.card ≤ T.card + F.card ∧ ∀ U ∈ F, ¬ U ⊆ T := by
  induction F using Finset.induction_on with
  | empty => exact ⟨S, Subset.rfl, by simp⟩
  | @insert U F hu ih =>
    obtain ⟨T, hT, ht, hf⟩ := ih (fun V hv => h V (mem_insert_of_mem hv))
    obtain ⟨x, hx⟩ := h U (mem_insert_self ..)
    refine ⟨T.erase x, (erase_subset _ _).trans hT, ?_, ?_⟩
    · rw [card_insert_of_notMem hu]
      have := Finset.card_le_card (show T ⊆ insert x (T.erase x) by
        intro y hy
        by_cases he : y = x
        · exact mem_insert.mpr (.inl he)
        · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨he, hy⟩)))
      rw [card_insert_of_notMem (notMem_erase _ _)] at this
      omega
    · intro V hv hs
      rcases mem_insert.mp hv with rfl | hv
      · exact notMem_erase _ _ (hs hx)
      · exact hf V hv (hs.trans (erase_subset _ _))

lemma sample (h : H2) {n t : ℕ} (hn : 0 < n)
    (F : Finset (Finset (Fin (3*n*n)))) (ht : ∀ U ∈ F, U.card = t)
    (hf : F.card ≤ n * n^t) :
    ∃ S : Finset (Fin (3*n*n)), S.card = 3*n ∧ (F.filter fun U => U ⊆ S).card ≤ n := by
  let P := (univ : Finset (Fin (3*n*n))).powersetCard (3*n)
  have hp : P.Nonempty := powersetCard_nonempty.mpr (by
    rw [card_univ, Fintype.card_fin]
    exact Nat.le_mul_of_pos_right _ hn)
  have he :
      (∑ S ∈ P, (F.filter fun U => U ⊆ S).card) =
        ∑ U ∈ F, (P.filter fun S => U ⊆ S).card := by
    simp only [card_filter]
    rw [sum_comm]
  have hsum : (∑ S ∈ P, (F.filter fun U => U ⊆ S).card) * n^t ≤ P.card * n * n^t := by
    rw [he, sum_mul]
    calc
      _ ≤ ∑ _U ∈ F, P.card := by
        apply sum_le_sum
        intro U hu
        rw [← ht U hu]
        exact h _ _ _ hn le_rfl U
      _ = F.card * P.card := by simp
      _ ≤ n * n^t * P.card := Nat.mul_le_mul_right _ hf
      _ = _ := by ring
  have hle := le_of_mul_le_mul_right hsum (pow_pos hn t)
  by_contra! hbad
  have hl : (∑ _S ∈ P, n) < ∑ S ∈ P, (F.filter fun U => U ⊆ S).card :=
    sum_lt_sum_of_nonempty hp (fun S hs => hbad S (mem_powersetCard.mp hs).2)
  simp only [sum_const, smul_eq_mul] at hl
  exact hl.not_ge hle

lemma clean {n r : ℕ} (c : Finset (Fin (3*n*n)) → Bool)
    (hr : 0 < r) (hrn : r ≤ n)
    (S : Finset (Fin (3*n*n))) (hs : S.card = 3*n)
    (F : Finset (Finset (Fin (3*n*n)))) (hsizeF : ∀ U ∈ F, U.card = 2*r)
    (hpack : ∀ X Y : Finset (Fin (3*n*n)), X.card = r → Y.card = r → Disjoint X Y →
      (∃ b, ∀ e ⊆ X, e.card = 3 → c e = b) →
      (∃ b, ∀ e ⊆ Y, e.card = 3 → c e = b) → X ∪ Y ∈ F)
    (hf : (F.filter fun U => U ⊆ S).card ≤ n) :
    ∃ W : Finset (Fin (3*n*n)), n ≤ W.card ∧
      ∀ X ⊆ W, X.card = r → ¬ (∃ b, ∀ e ⊆ X, e.card = 3 → c e = b) := by
  obtain ⟨T, hts, ht, hfree⟩ := hit S (F.filter fun U => U ⊆ S) (by
    intro U hu
    have hcard := hsizeF U (mem_filter.mp hu).1
    exact card_pos.mp (by omega))
  have hsize : 2*n ≤ T.card := by omega
  by_cases hex : ∃ X ⊆ T, X.card = r ∧ (∃ b, ∀ e ⊆ X, e.card = 3 → c e = b)
  · obtain ⟨X, hx, hxr, hxc⟩ := hex
    refine ⟨T \ X, by rw [card_sdiff_of_subset hx]; omega, ?_⟩
    intro Y hy hyr hyc
    have hd : Disjoint X Y :=
      disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp (hy h₂)).2 h₁
    have hxy : X ∪ Y ⊆ T := union_subset hx (hy.trans sdiff_subset)
    apply hfree (X ∪ Y) _ hxy
    exact mem_filter.mpr ⟨hpack X Y hxr hyr hd hxc hyc, hxy.trans hts⟩
  · exact ⟨T, by omega, fun X hx he hc => hex ⟨X, hx, he, hc⟩⟩

lemma transfer {n N r : ℕ} (c : Finset (Fin N) → Bool)
    (W : Finset (Fin N)) (hw : n ≤ W.card)
    (free : ∀ X ⊆ W, X.card = r → ¬ (∃ b, ∀ e ⊆ X, e.card = 3 → c e = b)) :
    ∃ f : Finset (Fin n) → Bool,
      ∀ S b, (∀ e ⊆ S, e.card = 3 → f e = b) → S.card < r := by
  obtain ⟨D, hd, he⟩ := exists_subset_card_eq hw
  let g : Fin n ↪ Fin N :=
    (equivFinOfCardEq he).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ D))
  refine ⟨fun e => c (e.map g), ?_⟩
  intro S b hb
  by_contra! hrs
  obtain ⟨X, hx, hxr⟩ := exists_subset_card_eq hrs
  have hsub : X.map g ⊆ W := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := mem_map.mp hy
    exact hd ((equivFinOfCardEq he).symm x).property
  refine free _ hsub ((card_map _).trans hxr) ⟨b, ?_⟩
  intro e hes he3
  let E := X.filter fun x => g x ∈ e
  have heq : E.map g = e := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, h, rfl⟩ := mem_map.mp hy
      exact (mem_filter.mp h).2
    · intro hy
      obtain ⟨x, h, rfl⟩ := mem_map.mp (hes hy)
      exact mem_map.mpr ⟨x, mem_filter.mpr ⟨h, hy⟩, rfl⟩
  have hc : E.card = 3 := by rw [← card_map g, heq, he3]
  rw [← heq]
  exact hb E ((filter_subset _ _).trans hx) hc

theorem main : H1 → H2 → OMA.R_Erdos562_erdos_562_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨A, ha, h⟩ hprob
  refine ⟨A, ha, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with m hm hm1
  let n := ⌈2 * exp (exp (m : ℝ))⌉₊
  have hr : 0 < A*m := Nat.mul_pos ha hm1
  by_cases hrn : A*m ≤ n
  · obtain ⟨c, hc⟩ := hm
    let F := ((univ : Finset (Fin (3*n*n))).powersetCard (2*(A*m))).filter fun U =>
        ∃ X Y : Finset (Fin (3*n*n)), X.card = A*m ∧ Y.card = A*m ∧ Disjoint X Y ∧
          (∃ b, ∀ e ⊆ X, e.card = 3 → c e = b) ∧
          (∃ b, ∀ e ⊆ Y, e.card = 3 → c e = b) ∧ X ∪ Y = U
    have ht : ∀ U ∈ F, U.card = 2*(A*m) :=
      fun _ hu => (mem_powersetCard.mp (mem_filter.mp hu).1).2
    obtain ⟨S, hs, hf⟩ := sample hprob (n := n) (t := 2*(A*m)) (hr.trans_le hrn)
      F ht hc
    obtain ⟨W, hw, hwf⟩ := clean c hr hrn S hs F ht (by
      intro X Y hx hy hd hxc hyc
      refine mem_filter.mpr ⟨?_, X, Y, hx, hy, hd, hxc, hyc, rfl⟩
      exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_union_of_disjoint hd, hx, hy, two_mul]⟩) hf
    exact transfer c W hw hwf
  · refine ⟨fun _ => false, fun S _ _ => ?_⟩
    exact lt_of_le_of_lt (card_le_univ S) (by rw [Fintype.card_fin]; exact lt_of_not_ge hrn)

end OMA.R_Erdos562_erdos_562_R1_H2_R1_H1_R1_H1_R1
