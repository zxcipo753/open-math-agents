import FormalConjectures.Wikipedia.LonelyRunnerConjecture

/-
# Bounded-Integer-Velocity vs. Remaining-Velocity Split for the Lonely Runner Conjecture

Splits the Lonely Runner Conjecture into:
1. `H1`: Instances whose runner speeds are integers bounded in magnitude by `2 * n` (where `n` is
   the number of runners).
2. `H2`: All remaining instances (non-integer speeds or integer speeds exceeding `2 * n` in
   magnitude).
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R3

def H1 : Prop :=
  ∀ (n : ℕ) (speed : Fin n ↪ ℝ) (lonely : Fin n → ℝ → Prop),
    (∀ r t, lonely r t ↔
      ∀ r2 : Fin n, r2 ≠ r →
      dist (t * speed r : UnitAddCircle) (t * speed r2) ≥ 1 / n) →
    (∃ v : Fin n → ℤ, (∀ i, speed i = (v i : ℝ)) ∧ ∀ i, |v i| ≤ 2 * (n : ℤ)) →
    ∀ (r : Fin n), ∃ t ≥ 0, lonely r t

def H2 : Prop :=
  ∀ (n : ℕ) (speed : Fin n ↪ ℝ) (lonely : Fin n → ℝ → Prop),
    (∀ r t, lonely r t ↔
      ∀ r2 : Fin n, r2 ≠ r →
      dist (t * speed r : UnitAddCircle) (t * speed r2) ≥ 1 / n) →
    ¬ (∃ v : Fin n → ℤ, (∀ i, speed i = (v i : ℝ)) ∧ ∀ i, |v i| ≤ 2 * (n : ℤ)) →
    ∀ (r : Fin n), ∃ t ≥ 0, lonely r t

theorem main : H1 → H2 → type_of% @LonelyRunnerConjecture.lonely_runner_conjecture := by
  intro h1 h2 n speed lonely lonely_def r
  by_cases h : ∃ v : Fin n → ℤ, (∀ i, speed i = (v i : ℝ)) ∧ ∀ i, |v i| ≤ 2 * (n : ℤ)
  · exact h1 n speed lonely lonely_def h r
  · exact h2 n speed lonely lonely_def h r

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R3
