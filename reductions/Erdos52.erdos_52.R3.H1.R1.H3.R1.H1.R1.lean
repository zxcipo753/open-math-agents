import OMAReductions.R_Erdos52_erdos_52_R3_H1_R1_H3_R1

/-!
# Local repetitions on both sides of a pair

Index a pair by the rank of its first entry plus the reverse rank of
its second. Along a fixed sum or a fixed positive product, increasing
the first entry decreases the second. Thus an index change of less
than w bounds both rank changes by w.

Divide this single index into intervals of width w. In each interval
and each fiber only the two ends can lack many witnesses on both sides.
The use of a single index costs order n/w intervals per fiber even
though both coordinates are localized.

H1 proves this counting estimate for any bounded index. H2 is the
remaining expansion question when all but at most n^(2-ε/3) ordered
pairs simultaneously have these local repetitions for both operations.
-/

namespace OMA.R_Erdos52_erdos_52_R3_H1_R1_H3_R1_H1_R1

open Finset
open scoped Pointwise

private lemma count_ends (U : Finset (ℕ × ℕ)) (L : Finset (ℕ × ℕ))
    (g : ℕ × ℕ → ℕ × ℕ) (hg : ∀ p ∈ U, g p ∈ L)
    (R : ℕ × ℕ → ℕ × ℕ → Prop) [DecidableRel R]
    (hex : ∀ F : Finset (ℕ × ℕ), F.Nonempty → ∃ p ∈ F, ∀ q ∈ F, g q = g p → R q p)
    (t : ℝ) (ht : 0 ≤ t) :
    ((U.filter (fun p => ((U.filter (fun q => R q p)).card : ℝ) ≤ t)).card : ℝ) ≤
      L.card * t := by
  let B := U.filter (fun p => ((U.filter (fun q => R q p)).card : ℝ) ≤ t)
  have maps : Set.MapsTo g (B : Set (ℕ × ℕ)) (L : Set (ℕ × ℕ)) :=
    fun p hp => hg p (mem_filter.mp hp).1
  change (B.card : ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise maps, Nat.cast_sum]
  calc
    _ ≤ ∑ _i ∈ L, t := by
      refine sum_le_sum fun i _ => ?_
      let F := B.filter (fun p => g p = i)
      change (F.card : ℝ) ≤ t
      by_cases hF : F.Nonempty
      · obtain ⟨p, hp, hmax⟩ := hex F hF
        obtain ⟨hpB, hpi⟩ := mem_filter.mp hp
        have sub : F ⊆ U.filter (fun q => R q p) := by
          intro q hq
          obtain ⟨hqB, hqi⟩ := mem_filter.mp hq
          exact mem_filter.mpr ⟨(mem_filter.mp hqB).1, hmax q hq (hqi.trans hpi.symm)⟩
        exact (Nat.cast_le.mpr (card_le_card sub)).trans (mem_filter.mp hpB).2
      · rw [not_nonempty_iff_eq_empty.mp hF, card_empty, Nat.cast_zero]
        exact ht
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- A bound on the number of pairs near the ends of their local fibers. -/
def H1 : Prop :=
  ∀ (U : Finset (ℕ × ℕ)) (D : Finset ℕ) (f s : ℕ × ℕ → ℕ) (t w : ℝ),
    1 ≤ t → 0 < w → (∀ p ∈ U, f p ∈ D) → (∀ p ∈ U, (s p : ℝ) ≤ 2 * t * w) →
    ∃ B ⊆ U, (B.card : ℝ) ≤ 6 * t ^ 2 * D.card ∧ ∀ p ∈ U, p ∉ B →
      t < ((U.filter (fun q => f q = f p ∧ s q ≤ s p ∧ (s p : ℝ) < s q + w)).card : ℝ) ∧
      t < ((U.filter (fun q => f q = f p ∧ s p ≤ s q ∧ (s q : ℝ) < s p + w)).card : ℝ)

/-- Expansion under simultaneous local repetition on almost every pair. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℕ,
    17 ≤ A.card →
    (∃ a ∈ A, ¬ Nat.Prime a) →
    (∀ a ∈ A, 0 < a) → A.gcd id = 1 →
    (A.card : ℝ) ^ ((3 : ℝ) / 2) < ((A + A).card : ℝ) →
    (A.card : ℝ) ^ ((3 : ℝ) / 2) < ((A * A).card : ℝ) →
    (A.card : ℝ) ^ (2 + ε) < (addEnergy A A : ℝ) →
    (A.card : ℝ) ^ (2 + ε) < (mulEnergy A A : ℝ) →
    (A + A).card ≤ (A * A).card →
    let s := fun p : ℕ × ℕ => (A.filter (· ≤ p.1)).card + (A.filter (p.2 < ·)).card
    let t := (A.card : ℝ) ^ (ε / 3)
    let w := (A.card : ℝ) ^ (1 - ε / 3)
    let rich := fun (f : ℕ × ℕ → ℕ) (p : ℕ × ℕ) =>
      t < (((A ×ˢ A).filter (fun q => f q = f p ∧ s q ≤ s p ∧ (s p : ℝ) < s q + w)).card : ℝ) ∧
      t < (((A ×ˢ A).filter (fun q => f q = f p ∧ s p ≤ s q ∧ (s q : ℝ) < s p + w)).card : ℝ)
    (∃ B ⊆ A ×ˢ A, (B.card : ℝ) ≤ (A.card : ℝ) ^ (2 - ε / 3) ∧
      ∀ p ∈ A ×ˢ A, p ∉ B → rich (fun q => q.1 + q.2) p ∧ rich (fun q => q.1 * q.2) p) →
    C * (A.card : ℝ) ^ (2 - ε) ≤ ((A * A).card : ℝ)

theorem local_count : H1 := by
  intro U D f s t w ht hw hf hs
  let L := D ×ˢ range (⌊2 * t⌋₊ + 1)
  let g := fun p => (f p, ⌊(s p : ℝ) / w⌋₊)
  have hg : ∀ p ∈ U, g p ∈ L := by
    intro p hp
    exact mem_product.mpr ⟨hf p hp, mem_range.mpr
      (Nat.lt_succ_of_le (Nat.floor_mono ((div_le_iff₀ hw).mpr (hs p hp))))⟩
  have near (p q : ℕ × ℕ) (he : g q = g p) : (s p : ℝ) < s q + w := by
    have eq : ⌊(s q : ℝ) / w⌋₊ = ⌊(s p : ℝ) / w⌋₊ := congrArg Prod.snd he
    have h := Nat.lt_floor_add_one ((s p : ℝ) / w)
    rw [← eq] at h
    have hlo := Nat.floor_le (show 0 ≤ (s q : ℝ) / w by positivity)
    have hu := (div_lt_iff₀ hw).mp h
    have hl := (le_div_iff₀ hw).mp hlo
    linarith
  let R := fun q p => f q = f p ∧ s q ≤ s p ∧ (s p : ℝ) < s q + w
  let T := fun q p => f q = f p ∧ s p ≤ s q ∧ (s q : ℝ) < s p + w
  let B := U.filter (fun p => ((U.filter (fun q => R q p)).card : ℝ) ≤ t)
  let C := U.filter (fun p => ((U.filter (fun q => T q p)).card : ℝ) ≤ t)
  have hB : (B.card : ℝ) ≤ L.card * t := by
    apply count_ends U L g hg R _ t (by linarith)
    intro F hF
    obtain ⟨p, hp, h⟩ := F.exists_max_image s hF
    exact ⟨p, hp, fun q hq he => ⟨congrArg Prod.fst he, h q hq, near p q he⟩⟩
  have hC : (C.card : ℝ) ≤ L.card * t := by
    apply count_ends U L g hg T _ t (by linarith)
    intro F hF
    obtain ⟨p, hp, h⟩ := F.exists_min_image s hF
    exact ⟨p, hp, fun q hq he => ⟨congrArg Prod.fst he, h q hq, near q p he.symm⟩⟩
  refine ⟨B ∪ C, union_subset (filter_subset _ _) (filter_subset _ _), ?_, ?_⟩
  · have hL : (L.card : ℝ) ≤ D.card * (3 * t) := by
      unfold L
      rw [card_product, card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_left (by linarith [Nat.floor_le (show 0 ≤ 2 * t by linarith)])
        (by positivity)
    calc
      ((B ∪ C).card : ℝ) ≤ (B.card : ℝ) + C.card := by exact_mod_cast card_union_le B C
      _ ≤ L.card * t + L.card * t := add_le_add hB hC
      _ ≤ 6 * t ^ 2 * D.card := by
        linarith [mul_le_mul_of_nonneg_right hL (show 0 ≤ t by linarith)]
  · intro p hp h
    exact ⟨lt_of_not_ge (fun hle => h (mem_union.mpr (.inl (mem_filter.mpr ⟨hp, hle⟩)))),
      lt_of_not_ge (fun hle => h (mem_union.mpr (.inr (mem_filter.mpr ⟨hp, hle⟩))))⟩

theorem main : H1 → H2 → OMA.R_Erdos52_erdos_52_R3_H1_R1_H3_R1.H1 := by
  intro hc he ε hε hhalf
  obtain ⟨C, hC, hbound⟩ := he ε hε hhalf
  refine ⟨min (1 / 12) C, lt_min (by norm_num) hC, ?_⟩
  intro A hsize hnp hpos hgcd ha hm hea hem hdom
  let n := (A.card : ℝ)
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast (show 1 ≤ A.card by omega)
  have hn0 : 0 < n := by linarith
  by_cases hlarge : 1 / 12 * n ^ (2 - ε) ≤ ((A * A).card : ℝ)
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ C)
      (show 0 ≤ n ^ (2 - ε) by positivity)).trans hlarge
  refine (mul_le_mul_of_nonneg_right (min_le_right (1 / 12) C)
    (show 0 ≤ n ^ (2 - ε) by positivity)).trans
      (hbound A hsize hnp hpos hgcd ha hm hea hem hdom ?_)
  let t := n ^ (ε / 3)
  let w := n ^ (1 - ε / 3)
  let s := fun p : ℕ × ℕ => (A.filter (· ≤ p.1)).card + (A.filter (p.2 < ·)).card
  have ht : 1 ≤ t := Real.one_le_rpow hn (by linarith)
  have hw : 0 < w := by unfold w; positivity
  have tw : t * w = n := by
    unfold t w
    rw [← Real.rpow_add hn0, show ε / 3 + (1 - ε / 3) = 1 by ring, Real.rpow_one]
  have hs : ∀ p ∈ A ×ˢ A, (s p : ℝ) ≤ 2 * t * w := by
    intro p _
    rw [mul_assoc, tw]
    have h : s p ≤ 2 * A.card := by
      rw [two_mul]
      exact Nat.add_le_add (card_filter_le _ _) (card_filter_le _ _)
    unfold n
    exact_mod_cast h
  obtain ⟨B, hB, bB, rB⟩ := hc (A ×ˢ A) (A + A) (fun p => p.1 + p.2) s t w ht hw
    (fun p hp => mem_add.mpr ⟨_, (mem_product.mp hp).1, _, (mem_product.mp hp).2, rfl⟩) hs
  obtain ⟨D, hD, bD, rD⟩ := hc (A ×ˢ A) (A * A) (fun p => p.1 * p.2) s t w ht hw
    (fun p hp => mem_mul.mpr ⟨_, (mem_product.mp hp).1, _, (mem_product.mp hp).2, rfl⟩) hs
  refine ⟨B ∪ D, union_subset hB hD, ?_, fun p hp h => ?_⟩
  · have scale : t ^ 2 * n ^ (2 - ε) = n ^ (2 - ε / 3) := by
      unfold t
      rw [sq, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
      congr 1
      ring
    calc
      ((B ∪ D).card : ℝ) ≤ (B.card : ℝ) + D.card := by exact_mod_cast card_union_le B D
      _ ≤ 6 * t ^ 2 * ((A * A).card : ℝ) + 6 * t ^ 2 * ((A * A).card : ℝ) :=
        add_le_add (bB.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdom)
          (by positivity))) bD
      _ ≤ n ^ (2 - ε / 3) := by
        linarith only [scale, mul_le_mul_of_nonneg_left (le_of_not_ge hlarge) (sq_nonneg t)]
  · exact ⟨rB p hp (fun hb => h (mem_union.mpr (.inl hb))),
      rD p hp (fun hd => h (mem_union.mpr (.inr hd)))⟩

end OMA.R_Erdos52_erdos_52_R3_H1_R1_H3_R1_H1_R1
