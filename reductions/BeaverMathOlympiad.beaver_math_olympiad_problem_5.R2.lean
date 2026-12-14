import FormalConjectures.Other.BeaverMathOlympiad
import Mathlib

/-!
# Bounded-Exponent vs High-Exponent Regime Split (BeaverMathOlympiad.beaver_math_olympiad_problem_5)

Splits termination of the Beaver Math Olympiad Problem 5 Collatz-like recurrence according
to whether the exponent counter `a n` remains strictly below `10` along the entire orbit
(`H1`) or reaches at least `10` (`H2`).
-/

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_5_R2

/-- Termination when `a n < 10` for all `n`. -/
def H1 : Prop :=
  ∀ (a b f : ℕ → ℕ),
    f = (fun x => 10 * 2 ^ x - 1) →
    a 0 = 0 → b 0 = 5 →
    (∀ n, a (n + 1) = if f (a n) ≤ b n then a n + 1 else a n) →
    (∀ n, b (n + 1) = if f (a n) ≤ b n then b n - f (a n) else 3 * b n + a n + 5) →
    (∀ n, a n < 10) →
    ∃ i, b i = f (a i) - 1

/-- Termination when `a n` reaches at least `10` at some step. -/
def H2 : Prop :=
  ∀ (a b f : ℕ → ℕ),
    f = (fun x => 10 * 2 ^ x - 1) →
    a 0 = 0 → b 0 = 5 →
    (∀ n, a (n + 1) = if f (a n) ≤ b n then a n + 1 else a n) →
    (∀ n, b (n + 1) = if f (a n) ≤ b n then b n - f (a n) else 3 * b n + a n + 5) →
    (∃ n, 10 ≤ a n) →
    ∃ i, b i = f (a i) - 1

theorem main : H1 → H2 → type_of% @BeaverMathOlympiad.beaver_math_olympiad_problem_5 := by
  intro h1 h2 a b f hf ha0 hb0 harec hbrec
  by_cases hlt : ∀ n, a n < 10
  · exact h1 a b f hf ha0 hb0 harec hbrec hlt
  · push Not at hlt
    exact h2 a b f hf ha0 hb0 harec hbrec hlt

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_5_R2
