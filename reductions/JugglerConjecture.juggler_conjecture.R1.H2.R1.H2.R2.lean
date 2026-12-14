import OMAReductions.R_JugglerConjecture_juggler_conjecture_R1_H2_R1

/-!
# Period `p ≤ 2` elimination, even-visit necessity, and `p = 3` vs `p ≥ 4` split for odd Juggler cycles

Refines `OMA.R_JugglerConjecture_juggler_conjecture_R1_H2_R1.H2` by proving unconditionally:
1. For every odd integer `n > 1`, `n < jugglerStep n` (since `(n + 1)^2 ≤ n^3` for `n ≥ 3`).
2. If `jugglerStep n` is even (for odd `n > 1`), then `jugglerStep (jugglerStep n) < n`
   (since `⌊n^(3/2)⌋ < n^2`, hence `⌊⌊n^(3/2)⌋^(1/2)⌋ < n`).
3. Consequently, no odd integer `n > 1` can be periodic of period `p = 1` or `p = 2`, and every
   periodic orbit of odd `n > 1` with period `p ≥ 3` must visit an even integer strictly before `p`.
4. Splits the remaining `3 ≤ p` frontier into `p = 3` (`H1`) and `4 ≤ p` (`H2`).
-/

namespace OMA.R_JugglerConjecture_juggler_conjecture_R1_H2_R1_H2_R2

open JugglerConjecture

private lemma jugglerStep_gt_of_odd {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    n < jugglerStep n := by
  have hn3 : 3 ≤ n := by obtain ⟨k, hk⟩ := hodd; omega
  have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
  unfold jugglerStep
  rw [if_neg hnot]
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
    have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
      have hr : ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (n : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
        norm_num
      rw [hr]
      have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      push_cast
      nlinarith
    have hpos : (0 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hnn _
    nlinarith [sq_nonneg (((n + 1 : ℕ) : ℝ) - (n : ℝ) ^ (3 / 2 : ℝ))]
  have hle : n + 1 ≤ ⌊(n : ℝ) ^ (3 / 2 : ℝ)⌋₊ := Nat.le_floor h1
  omega

private lemma jugglerStep_two_lt_of_odd_even {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    (heven : Even (jugglerStep n)) :
    jugglerStep (jugglerStep n) < n := by
  set m := jugglerStep n
  have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
  have hm_eq : m = ⌊(n : ℝ) ^ (3 / 2 : ℝ)⌋₊ := by
    simp only [m, jugglerStep, if_neg hnot]
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hm_le : (m : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [hm_eq]
    exact Nat.floor_le (Real.rpow_nonneg hnn _)
  have hlt_sq : (m : ℝ) < (n : ℝ) ^ (2 : ℕ) := by
    have hr : ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (n : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
      norm_num
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hlt4 : ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 < ((n : ℝ) ^ (2 : ℕ)) ^ 2 := by
      rw [hr]
      nlinarith
    have hpos1 : (0 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hnn _
    have hpos2 : (0 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by positivity
    have hstrict : (n : ℝ) ^ (3 / 2 : ℝ) < (n : ℝ) ^ (2 : ℕ) := by nlinarith
    linarith
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hsqrt_lt : (m : ℝ) ^ (1 / 2 : ℝ) < (n : ℝ) := by
    have hsq : ((m : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (m : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_nn]
      norm_num
    have hpos : (0 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hm_nn _
    nlinarith
  have hstep : jugglerStep m = ⌊(m : ℝ) ^ (1 / 2 : ℝ)⌋₊ := by
    simp only [jugglerStep, if_pos heven]
  rw [hstep]
  exact (Nat.floor_lt (Real.rpow_nonneg hm_nn _)).mpr hsqrt_lt

private lemma exists_even_in_odd_cycle {n p : ℕ} (hn : 1 < n) (hp : 0 < p)
    (hcyc : jugglerStep^[p] n = n) :
    ∃ j < p, Even (jugglerStep^[j] n) := by
  by_contra hall
  push Not at hall
  have hmono : ∀ k ≤ p, 0 < k → n < jugglerStep^[k] n := by
    intro k hk hkp
    induction k with
    | zero => omega
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hk_lt : k < p := by omega
      have hodd_k : Odd (jugglerStep^[k] n) := Nat.not_even_iff_odd.mp (hall k hk_lt)
      by_cases hk0 : k = 0
      · subst hk0
        simpa using jugglerStep_gt_of_odd hn hodd_k
      · have hgt : n < jugglerStep^[k] n := ih (by omega) (by omega)
        have hstep := jugglerStep_gt_of_odd (by omega) hodd_k
        omega
  have hlt := hmono p le_rfl hp
  omega

/-- Period-3 odd Juggler cycles above `1` contain a strictly smaller value within their period. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → jugglerStep^[3] n = n →
    (∃ j < 3, Even (jugglerStep^[j] n)) →
    ∃ k < 3, jugglerStep^[k] n < n

/-- Higher-period (`4 ≤ p`) odd Juggler cycles above `1` contain a strictly smaller value within
their period. -/
def H2 : Prop :=
  ∀ n p : ℕ, 1 < n → Odd n → 4 ≤ p → jugglerStep^[p] n = n →
    (∃ j < p, Even (jugglerStep^[j] n)) →
    ∃ k < p, jugglerStep^[k] n < n

theorem main : H1 → H2 → OMA.R_JugglerConjecture_juggler_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n p hn hodd hp hcyc
  have hp1 : p ≠ 1 := by
    rintro rfl
    have hlt := jugglerStep_gt_of_odd hn hodd
    simp only [Function.iterate_one] at hcyc
    omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h2eq : jugglerStep (jugglerStep n) = n := by
      simpa [Function.iterate_succ_apply'] using hcyc
    by_cases he : Even (jugglerStep n)
    · have hlt := jugglerStep_two_lt_of_odd_even hn hodd he
      omega
    · have h1lt := jugglerStep_gt_of_odd hn hodd
      have h2lt := jugglerStep_gt_of_odd (by omega) (Nat.not_even_iff_odd.mp he)
      omega
  have heven := exists_even_in_odd_cycle hn hp hcyc
  by_cases hp3 : p = 3
  · subst hp3
    exact h1 n hn hodd hcyc heven
  · have hp4 : 4 ≤ p := by omega
    exact h2 n p hn hodd hp4 hcyc heven

end OMA.R_JugglerConjecture_juggler_conjecture_R1_H2_R1_H2_R2
