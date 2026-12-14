import FormalConjectures.ErdosProblems.«852»

/-!
# Reduction for Erdős Problem 852, Part (ii)

We unconditionally discharge trivial runs `H ≤ 1` for all `x ≥ exp (1 / ε)`
(since `ε * log x ≥ 1 ≥ H`). For genuine runs `2 ≤ H`, we split on the parity of
the starting prime-gap index `n`:
* `H1`: even starting index `n`,
* `H2`: odd starting index `n`.
-/

namespace OMA.R_Erdos852_erdos_852_parts_ii_R4

open Filter

private lemma small_H_bound {ε x : ℝ} (hε : 0 < ε) (hx : Real.exp (1 / ε) ≤ x)
    {H : ℕ} (hH : H ≤ 1) : (H : ℝ) ≤ ε * Real.log x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlog : 1 / ε ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hmul : 1 ≤ ε * Real.log x := by
    have := mul_le_mul_of_nonneg_left hlog hε.le
    rwa [mul_one_div_cancel hε.ne'] at this
  have hH_r : (H : ℝ) ≤ 1 := by exact_mod_cast hH
  linarith

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    ∀ n : ℕ, Even n → (n : ℝ) < x → ∀ H : ℕ, 2 ≤ H →
      Erdos852.DistinctGapRun n H → (H : ℝ) ≤ ε * Real.log x

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    ∀ n : ℕ, Odd n → (n : ℝ) < x → ∀ H : ℕ, 2 ≤ H →
      Erdos852.DistinctGapRun n H → (H : ℝ) ≤ ε * Real.log x

theorem main : H1 → H2 → type_of% @Erdos852.erdos_852.parts.ii := by
  intro h1 h2 ε hε
  filter_upwards [h1 ε hε, h2 ε hε, Filter.eventually_ge_atTop (Real.exp (1 / ε))] with x hx1 hx2 hxexp n hnx H hrun
  by_cases hH : H ≤ 1
  · exact small_H_bound hε hxexp hH
  · have hH2 : 2 ≤ H := by omega
    rcases Nat.even_or_odd n with hev | hodd
    · exact hx1 n hev hnx H hH2 hrun
    · exact hx2 n hodd hnx H hH2 hrun

end OMA.R_Erdos852_erdos_852_parts_ii_R4
