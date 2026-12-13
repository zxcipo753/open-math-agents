import OMAReductions.R_RiemannZetaValues_irrational_seven_R1
import Mathlib

/-! Dyadic recurrence and escape for finite odd reciprocal sums.
The first estimate allows an exactly dyadic limit. The second rules this
out by testing a later multiple, without any infinite series in either test. -/

namespace OMA.R_RiemannZetaValues_irrational_seven_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (k : ℕ) (p : ℤ), let q : ℕ := 2 ^ k
    1 / (q : ℝ) < δ ∧
    |(q : ℝ) * (∑ n ∈ range q, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 7) - p| < δ

def H2 : Prop :=
  ∀ k : ℕ, ∃ j : ℕ, k ≤ j ∧ 8 ≤ 2 ^ j ∧
    ∀ p : ℤ, let q : ℕ := 2 ^ j
      (1 : ℝ) / 4 ≤ |(q : ℝ) * (∑ n ∈ range q, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 7) - p|

private noncomputable def term (n : ℕ) : ℝ := 1 / ((2 * n + 1 : ℕ) : ℝ) ^ 7

private theorem trunc (q : ℕ) (hq : 0 < q) :
    |(q : ℝ) * (∑' n, term n) - q * (∑ n ∈ range q, term n)| ≤ 1 / (q : ℝ) := by
  have hs : Summable term := by
    have h : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 7) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    exact h.comp_injective (i := fun n : ℕ => 2*n+1) (by intro a b e; dsimp at e; omega)
  rw [← hs.sum_add_tsum_nat_add q, mul_add, add_sub_cancel_left,
    abs_of_nonneg (by unfold term; positivity), ← tsum_mul_left]
  have ht : Summable (fun i : ℕ => term (i + q)) :=
    hs.comp_injective (fun a b e => Nat.add_right_cancel e)
  apply le_of_tendsto ((ht.mul_left (q : ℝ)).hasSum.tendsto_sum_nat)
  apply Filter.Eventually.of_forall
  intro N
  let f (i : ℕ) := 1 / ((i : ℝ) + q)
  calc
    _ ≤ ∑ i ∈ range N, (f i - f (i+1)) := by
      apply sum_le_sum
      intro i _
      dsimp [term, f]
      push_cast
      have h : (0 : ℝ) < q := by exact_mod_cast hq
      have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
      field_simp
      nlinarith [show (q : ℝ) * (i + (q : ℝ)) * (i + (q : ℝ) + 1) ≤
          (2 * (i + (q : ℝ)) + 1) ^ 7 from calc
        _ ≤ (2 * (i + (q : ℝ)) + 1) ^ 3 := by
          rw [pow_succ, sq]
          gcongr ?_ * ?_ * ?_ <;> linarith
        _ ≤ _ := by gcongr <;> linarith]
    _ ≤ _ := by
      rw [sum_range_sub']
      simpa [f] using sub_le_self (f 0) (show 0 ≤ f N by unfold f; positivity)

theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_seven_R1.H2 := by
  intro h1 h2 ε hε
  obtain ⟨k, p, hq, hp⟩ := h1 (ε/2) (by positivity)
  let q : ℕ := 2 ^ k
  refine ⟨p, q, abs_pos.mpr ?_, ?_⟩
  · intro e
    obtain ⟨j, hj, hb, hfar⟩ := h2 k
    obtain ⟨m, hm⟩ := pow_dvd_pow (2 : ℕ) hj
    have he : (↑(2 ^ j : ℕ) : ℝ) * (∑' n, term n) = ↑(p * (m : ℤ)) := by
      change (q : ℝ) * (∑' n, term n) - p = 0 at e
      rw [hm, Nat.cast_mul, mul_right_comm, sub_eq_zero.mp e]
      push_cast
      rfl
    have ht := trunc (2 ^ j) (by positivity)
    rw [he, abs_sub_comm] at ht
    have hsmall : 1 / (↑(2 ^ j : ℕ) : ℝ) < 1 / 4 := by
      apply one_div_lt_one_div_of_lt (by norm_num)
      exact_mod_cast (show 4 < (2 : ℕ) ^ j by omega)
    exact (hsmall.not_ge ((hfar (p * (m : ℤ))).trans ht))
  · have ht := (trunc q (by unfold q; positivity)).trans_lt hq
    exact lt_of_le_of_lt (abs_sub_le _ ((q : ℝ) * ∑ n ∈ range q, term n) _)
      ((add_lt_add ht hp).trans_eq (add_halves ε))

end OMA.R_RiemannZetaValues_irrational_seven_R1_H2_R1
