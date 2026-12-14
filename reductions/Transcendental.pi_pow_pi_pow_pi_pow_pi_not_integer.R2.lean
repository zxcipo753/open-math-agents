import FormalConjectures.Wikipedia.Transcendental

/-!
# Reduction for `π ^ π ^ π ^ π` Not Being an Integer

We unconditionally prove the strict lower bound `3 < π ^ π ^ π ^ π`, which immediately
discharges all integers `n ≤ 3` and reduces the problem to positive integers `n ≥ 4`,
split by parity into even (`H1`) and odd (`H2`) integer targets.
-/

namespace OMA.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_not_integer_R2

open Real

private lemma three_lt_pi_tower : (3 : ℝ) < π ^ π ^ π ^ π := by
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have hpi1 : (1 : ℝ) < π := by linarith
  have h1 : (1 : ℝ) < π ^ π := Real.one_lt_rpow hpi1 (by linarith)
  have h2 : (1 : ℝ) < π ^ (π ^ π) := Real.one_lt_rpow hpi1 (by linarith)
  have h3 : π < π ^ (π ^ (π ^ π)) := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hpi1 h2
  linarith

def H1 : Prop :=
  ¬ ∃ n : ℤ, 4 ≤ n ∧ Even n ∧ π ^ π ^ π ^ π = (n : ℝ)

def H2 : Prop :=
  ¬ ∃ n : ℤ, 4 ≤ n ∧ Odd n ∧ π ^ π ^ π ^ π = (n : ℝ)

theorem main : H1 → H2 → type_of% @Transcendental.pi_pow_pi_pow_pi_pow_pi_not_integer := by
  intro h1 h2 ⟨n, hn⟩
  have hgt3 : (3 : ℝ) < (n : ℝ) := by linarith [three_lt_pi_tower]
  have hn_gt3 : (3 : ℤ) < n := by exact_mod_cast hgt3
  have hn4 : (4 : ℤ) ≤ n := by omega
  rcases Int.even_or_odd n with hev | hodd
  · exact h1 ⟨n, hn4, hev, hn⟩
  · exact h2 ⟨n, hn4, hodd, hn⟩

end OMA.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_not_integer_R2
