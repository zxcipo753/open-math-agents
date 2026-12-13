import OMAReductions.R_OeisA238281_conjecture_1_R1_H2_R1
import Mathlib

/-!
# From single-block moments to jumps in prime counts

Center the count in block k at n / log(kn). Discard the first quarter of
a square root of n indices. On the remaining range the center moves by at
most one eighth of the integer square root per step. A jump of twice the
integer square root therefore forces a large one-sided deviation in one
of its two blocks. Each exceptional block can account for at most two jumps.

Both moment estimates below concern individual blocks, with no joint
distribution hypothesis on adjacent blocks.
-/

namespace OMA.R_OeisA238281_conjecture_1_R1_H2_R1_H2_R1

open Finset

private def countIn (n k : ℕ) : ℕ :=
  Nat.primeCounting ((k + 1) * n) - Nat.primeCounting (k * n)

private noncomputable def center (n k : ℕ) : ℝ :=
  (n : ℝ) / Real.log ((k : ℝ) * n)

private noncomputable def deviation (n k : ℕ) : ℝ :=
  (countIn n k : ℝ) - center n k

private lemma tail_bound (s : Finset ℕ) (f : ℕ → ℝ) (m b : ℕ) {t : ℝ} (ht : 0 < t)
    (h : (∑ k ∈ s, max (f k) 0 ^ m) ≤ (b : ℝ) * t ^ m) :
    (s.filter fun k => t ≤ f k).card ≤ b := by
  let a := s.filter fun k => t ≤ f k
  have ha : (a.card : ℝ) * t ^ m ≤ (b : ℝ) * t ^ m := by
    calc
      _ = ∑ _k ∈ a, t ^ m := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ a, max (f k) 0 ^ m := by
        refine sum_le_sum fun k hk => pow_le_pow_left₀ ht.le ?_ _
        exact (mem_filter.mp hk).2.trans (le_max_left _ _)
      _ ≤ ∑ k ∈ s, max (f k) 0 ^ m := by
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun k _ _ => pow_nonneg (le_max_right _ _) _
      _ ≤ _ := h
  have hc : (a.card : ℝ) ≤ b := le_of_mul_le_mul_right ha (pow_pos ht m)
  exact_mod_cast hc

private lemma log_lower {n : ℕ} (hn : 5000 < n) :
    8 ≤ Real.log (n : ℝ) := by
  apply (Real.le_log_iff_exp_le (by positivity : (0 : ℝ) < n)).2
  calc
    Real.exp 8 = Real.exp 1 ^ 8 := by
      norm_num
    _ ≤ (2.72 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos _).le
      (by linarith [Real.exp_one_lt_d9]) _
    _ ≤ 5000 := by norm_num
    _ ≤ (n : ℝ) := by exact_mod_cast hn.le

private lemma drift {n k : ℕ} (hn : 5000 < n) (hk : n.sqrt / 4 ≤ k) :
    center n (k + 1) ≤ center n k ∧
    center n k - center n (k + 1) ≤ (n.sqrt : ℝ) / 8 := by
  have hr : 70 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk0 : (0 : ℝ) < k := by linarith
  have hn0 : (0 : ℝ) < n := by positivity
  have hsize : n ≤ 8 * n.sqrt * k := by
    calc
      n ≤ (n.sqrt + 1) * (n.sqrt + 1) := (Nat.lt_succ_sqrt n).le
      _ ≤ 8 * n.sqrt * k := by
        have hfour : n.sqrt ≤ 4 * k + 3 := by omega
        nlinarith [Nat.mul_le_mul_left n.sqrt hfour]
  let x := Real.log ((k : ℝ) * n)
  let y := Real.log (((k : ℝ) + 1) * n)
  have hx : 8 ≤ x := (log_lower hn).trans (Real.log_le_log hn0
    (le_mul_of_one_le_left hn0.le hk1))
  have hxy : x ≤ y := Real.log_le_log (by positivity)
    (mul_le_mul_of_nonneg_right (by linarith) hn0.le)
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hlog : y - x ≤ 1 / (k : ℝ) := by
    dsimp only [x, y]
    rw [← Real.log_div (by positivity) (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    apply le_of_eq
    field_simp
    ring
  unfold center
  rw [Nat.cast_add, Nat.cast_one]
  change (n : ℝ) / y ≤ n / x ∧ (n : ℝ) / x - n / y ≤ (n.sqrt : ℝ) / 8
  refine ⟨div_le_div_of_nonneg_left hn0.le hx0 hxy, ?_⟩
  rw [div_sub_div _ _ hx0.ne' hy0.ne', div_le_iff₀ (by positivity)]
  calc
    _ = (n : ℝ) * (y - x) := by ring
    _ ≤ (n : ℝ) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hlog hn0.le
    _ ≤ 8 * (n.sqrt : ℝ) := by
      rw [← mul_div_assoc, mul_one, div_le_iff₀ hk0]
      exact_mod_cast hsize
    _ ≤ (n.sqrt : ℝ) / 8 * (x * y) := by
      have hprod : 8 * 8 ≤ x * y := mul_le_mul hx (hx.trans hxy) (by norm_num) hx0.le
      linarith [mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (α := ℝ) n.sqrt)]

private lemma small_jump {n k : ℕ} (hn : 5000 < n) (hk : n.sqrt / 4 ≤ k)
    (h : ∀ j ∈ ({k, k + 1} : Finset ℕ),
      deviation n j < 15 * (n.sqrt : ℝ) / 16 ∧
      -deviation n j < 15 * (n.sqrt : ℝ) / 16) :
    Nat.dist (countIn n k) (countIn n (k + 1)) < 2 * n.sqrt := by
  obtain ⟨ha, hb⟩ := h k (by simp)
  obtain ⟨hc, hd⟩ := h (k + 1) (by simp)
  unfold deviation at ha hb hc hd
  obtain ⟨hm, hs⟩ := drift hn hk
  rcases le_total (countIn n k) (countIn n (k + 1)) with he | he
  · rw [Nat.dist_eq_sub_of_le he]
    suffices (countIn n (k + 1) : ℝ) - countIn n k < 2 * (n.sqrt : ℝ) by
      have he' : countIn n (k + 1) < 2 * n.sqrt + countIn n k := by
        exact_mod_cast (sub_lt_iff_lt_add.mp this)
      omega
    linarith
  · rw [Nat.dist_eq_sub_of_le_right he]
    suffices (countIn n k : ℝ) - countIn n (k + 1) < 2 * (n.sqrt : ℝ) by
      have he' : countIn n k < 2 * n.sqrt + countIn n (k + 1) := by
        exact_mod_cast (sub_lt_iff_lt_add.mp this)
      omega
    linarith

/-- Upper partial moment of the block counts, of logarithmic order. -/
def H1 : Prop :=
  ∀ n : ℕ, 5000 < n →
    let err := fun k : ℕ =>
      ((Nat.primeCounting ((k + 1) * n) - Nat.primeCounting (k * n) : ℕ) : ℝ) -
        (n : ℝ) / Real.log ((k : ℝ) * n)
    (∑ k ∈ Icc (n.sqrt / 4) n, max (err k) 0 ^ (Nat.log 2 n)) ≤
      ((n.sqrt / 16 : ℕ) : ℝ) * (15 * (n.sqrt : ℝ) / 16) ^ (Nat.log 2 n)

/-- Lower partial moment of the same order. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n →
    let err := fun k : ℕ =>
      ((Nat.primeCounting ((k + 1) * n) - Nat.primeCounting (k * n) : ℕ) : ℝ) -
        (n : ℝ) / Real.log ((k : ℝ) * n)
    (∑ k ∈ Icc (n.sqrt / 4) n, max (-err k) 0 ^ (Nat.log 2 n)) ≤
      ((n.sqrt / 16 : ℕ) : ℝ) * (15 * (n.sqrt : ℝ) / 16) ^ (Nat.log 2 n)

theorem main : H1 → H2 → OMA.R_OeisA238281_conjecture_1_R1_H2_R1.H2 := by
  intro hi lo n hn
  let s := Icc (n.sqrt / 4) n
  let t : ℝ := 15 * (n.sqrt : ℝ) / 16
  let u := s.filter fun k => t ≤ deviation n k
  let l := s.filter fun k => t ≤ -deviation n k
  let bad := u ∪ l
  let jumps := (Ico 1 n).filter fun k =>
    2 * n.sqrt ≤ Nat.dist (countIn n k) (countIn n (k + 1))
  change jumps.card ≤ n.sqrt / 2
  have hr : 70 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have ht : 0 < t := by
    have : 0 < n.sqrt := by omega
    unfold t
    positivity
  have hu : u.card ≤ n.sqrt / 16 :=
    tail_bound s (deviation n) (Nat.log 2 n) _ ht (hi n hn)
  have hl : l.card ≤ n.sqrt / 16 :=
    tail_bound s (fun k => -deviation n k) (Nat.log 2 n) _ ht (lo n hn)
  have hb : bad.card ≤ n.sqrt / 16 + n.sqrt / 16 :=
    (card_union_le u l).trans (Nat.add_le_add hu hl)
  have cover : jumps ⊆ range (n.sqrt / 4) ∪ (bad ∪ bad.image Nat.pred) := by
    intro k hk
    obtain ⟨hkn, hj⟩ := mem_filter.mp hk
    have hlt := (mem_Ico.mp hkn).2
    by_cases hsmall : k < n.sqrt / 4
    · exact mem_union_left _ (mem_range.mpr hsmall)
    have hk0 := le_of_not_gt hsmall
    apply mem_union_right
    by_contra hmiss
    apply (not_lt_of_ge hj)
    apply small_jump hn hk0
    intro j hjk
    have hpair : j = k ∨ j = k + 1 := by simpa using hjk
    have hs : j ∈ s := mem_Icc.mpr (by omega)
    have hgood : j ∉ bad := by
      intro hbad
      apply hmiss
      rcases hpair with rfl | rfl
      · exact mem_union_left _ hbad
      · exact mem_union_right _ (mem_image.mpr ⟨k + 1, hbad, rfl⟩)
    exact ⟨lt_of_not_ge fun hh => hgood (mem_union_left _ (mem_filter.mpr ⟨hs, hh⟩)),
      lt_of_not_ge fun hh => hgood (mem_union_right _ (mem_filter.mpr ⟨hs, hh⟩))⟩
  calc
    jumps.card ≤ _ := card_le_card cover
    _ ≤ (range (n.sqrt / 4)).card + (bad.card + bad.card) :=
      (card_union_le _ _).trans (Nat.add_le_add_left
        ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _)
    _ ≤ n.sqrt / 2 := by
      rw [card_range]
      omega

end OMA.R_OeisA238281_conjecture_1_R1_H2_R1_H2_R1
