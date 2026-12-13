import OMAStatements.S_wp_are_there_any_pairs_of_relatively_prime_amicable_numbers

/-!
# Multiplicative Divisor-Sum Reduction for Coprime Amicable Numbers (`R1`)

Reduces `wp-are-there-any-pairs-of-relatively-prime-amicable-numbers`
(`∃ a b : ℕ, IsAmicablePair a b ∧ a.Coprime b`) to:
- `H1`: multiplicativity of `sigma` on coprime natural numbers (`a.Coprime b → sigma (a * b) = sigma a * sigma b`),
- `H2`: existence of coprime integers `1 < a < b` satisfying `sigma a = a + b` and
  `sigma (a * b) = (a + b) ^ 2`.

Cancelling `0 < a + b` yields `sigma b = a + b` and `a ≠ b`, closing `IsAmicablePair a b ∧ a.Coprime b`.
-/

namespace OMA.R_wp_are_there_any_pairs_of_relatively_prime_amicable_numbers_R1

open OMA.S_wp_are_there_any_pairs_of_relatively_prime_amicable_numbers

/-- Multiplicativity of the divisor-sum function `sigma` on coprime integers. -/
def H1 : Prop :=
  ∀ a b : ℕ, a.Coprime b → sigma (a * b) = sigma a * sigma b

/-- Existence of coprime integers `1 < a < b` with `sigma a = a + b` and `sigma (a * b) = (a + b) ^ 2`. -/
def H2 : Prop :=
  ∃ a b : ℕ, 1 < a ∧ a < b ∧ a.Coprime b ∧ sigma a = a + b ∧ sigma (a * b) = (a + b) ^ 2

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_are_there_any_pairs_of_relatively_prime_amicable_numbers.main := by
  intro h1 h2
  rcases h2 with ⟨a, b, ha, hab, hcop, hsigA, hsigAB⟩
  have hmul : sigma (a * b) = sigma a * sigma b := h1 a b hcop
  rw [hsigAB, hsigA, sq] at hmul
  have hpos : 0 < a + b := by omega
  have hsigB : sigma b = a + b := (Nat.mul_left_cancel hpos hmul).symm
  exact ⟨a, b, ⟨Nat.ne_of_lt hab, hsigA, hsigB⟩, hcop⟩

end OMA.R_wp_are_there_any_pairs_of_relatively_prime_amicable_numbers_R1
