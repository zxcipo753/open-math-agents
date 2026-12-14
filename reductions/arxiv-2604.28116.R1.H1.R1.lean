import OMAReductions.R_arxiv_2604_28116_R1

namespace OMA.R_arxiv_2604_28116_R1_H1_R1

open Filter OMA.S_arxiv_2604_28116
open scoped Topology ContDiff

/-- A finite permutation estimate with additive error, uniform beyond the cubic cutoff.
The kernel is nonnegative, with a fixed lower bound only on one unit interval. -/
def H1 : Prop :=
  ∃ (W : SchwartzMap ℝ ℝ) (c : ℝ), 0 < c ∧ (∀ x, 0 ≤ W x) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, c ≤ W x) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k ^ 3 ≤ n →
      |fixedSetProbability n k * (k : ℝ) ^ δ * Real.log (k : ℝ) ^ (3 / 2 : ℝ) -
        ∑' j : ℤ, W (Real.log (k : ℝ) / Real.log 2 - j)| ≤ ε

/-- The analytic part only concerns integer translates of rapidly decreasing functions. -/
def H2 : Prop :=
  ∀ W : SchwartzMap ℝ ℝ, (∀ x : ℝ, Summable (fun j : ℤ => W (x - j))) ∧
    ContDiff ℝ ∞ (fun x : ℝ => ∑' j : ℤ, W (x - j))

theorem main : H1 → H2 → OMA.R_arxiv_2604_28116_R1.H1 := by
  rintro ⟨W, c, hc, nonneg, core, approx⟩ analytic p hp
  obtain ⟨summ, smooth⟩ := analytic W
  let f (x : ℝ) := ∑' j : ℤ, W (x - j)
  have lower (x : ℝ) : c ≤ f x := by
    have h : x - (⌊x⌋ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
    exact (core _ h).trans ((summ x).le_tsum ⌊x⌋ (fun j _ => nonneg _))
  have per : Function.Periodic f 1 := by
    intro x
    unfold f
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun j : ℤ => W (x + 1 - j))]
    simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one, add_sub_add_right_eq_sub]
  refine ⟨f, smooth, per, fun x => hc.trans_le (lower x), ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [approx (ε * c / 2) (by positivity)] with k hk
  let x := Real.log (k : ℝ) / Real.log 2
  have lim : |p k * (k : ℝ) ^ δ * Real.log (k : ℝ) ^ (3 / 2 : ℝ) - f x| ≤ ε * c / 2 := by
    apply le_of_tendsto ((((hp k).mul_const ((k : ℝ) ^ δ)).mul_const
      (Real.log (k : ℝ) ^ (3 / 2 : ℝ))).sub_const (f x) |>.abs)
    exact (eventually_ge_atTop (k ^ 3)).mono hk
  have pos := hc.trans_le (lower x)
  rw [Real.dist_eq, div_sub_one pos.ne', abs_div, abs_of_pos pos, div_lt_iff₀ pos]
  exact lim.trans_lt (lt_of_lt_of_le (by nlinarith : ε * c / 2 < ε * c)
    (mul_le_mul_of_nonneg_left (lower x) he.le))

end OMA.R_arxiv_2604_28116_R1_H1_R1
