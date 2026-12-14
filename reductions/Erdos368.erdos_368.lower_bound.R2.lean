import FormalConjectures.ErdosProblems.«368»

/-!
# Reduction for Erdős Problem 368 (Lower Bound)

We unconditionally discharge `n = 1` (since `Real.log 1 = 0`) and split the open regime
`n ≥ 2` by parity into even (`H1`) and odd (`H2`) integers `n`, combining constants via `min`.
-/

namespace OMA.R_Erdos368_erdos_368_lower_bound_R2

private lemma case_one (c : ℝ) : c * Real.log (1 : ℕ) ^ 2 ≤ (Erdos368.F 1 : ℝ) := by
  simp only [Nat.cast_one, Real.log_one, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
  exact Nat.cast_nonneg _

def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → Even n → c * Real.log n ^ 2 ≤ (Erdos368.F n : ℝ)

def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → Odd n → c * Real.log n ^ 2 ≤ (Erdos368.F n : ℝ)

theorem main : H1 → H2 → type_of% @Erdos368.erdos_368.lower_bound := by
  rintro ⟨c1, hc1, h1⟩ ⟨c2, hc2, h2⟩
  refine ⟨min c1 c2, lt_min hc1 hc2, fun n hn => ?_⟩
  by_cases hn1 : n = 1
  · subst hn1
    exact case_one (min c1 c2)
  · have hn2 : 2 ≤ n := by omega
    have hsq : 0 ≤ Real.log (n : ℝ) ^ 2 := sq_nonneg _
    rcases Nat.even_or_odd n with hev | hodd
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left c1 c2) hsq) (h1 n hn2 hev)
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_right c1 c2) hsq) (h2 n hn2 hodd)

end OMA.R_Erdos368_erdos_368_lower_bound_R2
