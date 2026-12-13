import FormalConjectures.Wikipedia.QuasiperfectNumbers

/-!
# Odd-Square Prime-Power Reduction for Quasiperfect Numbers (`R2`)

Reduces `QuasiperfectNumbers.exists_quasiperfect` (`∃ n, σ 1 n = 2 * n + 1`) to:
- `H1`: the multiplicative prime-power formula for `σ 1 (m ^ 2)` for every positive integer `m`,
- `H2`: existence of an odd integer `m > 1` whose prime-power divisor sum equals `2 * m ^ 2 + 1`.
-/

namespace OMA.R_QuasiperfectNumbers_exists_quasiperfect_R2

open QuasiperfectNumbers
open scoped ArithmeticFunction.sigma

/-- Multiplicative prime-power formula for `σ 1 (m ^ 2)`. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m →
    σ 1 (m ^ 2) = ∏ p ∈ m.primeFactors, ∑ j ∈ Finset.range (2 * m.factorization p + 1), p ^ j

/-- Existence of an odd `m > 1` satisfying the prime-power quasiperfect equation for `m ^ 2`. -/
def H2 : Prop :=
  ∃ m : ℕ, Odd m ∧ 1 < m ∧
    (∏ p ∈ m.primeFactors, ∑ j ∈ Finset.range (2 * m.factorization p + 1), p ^ j) = 2 * m ^ 2 + 1

theorem main : H1 → H2 → type_of% @QuasiperfectNumbers.exists_quasiperfect := by
  intro h1 h2
  rcases h2 with ⟨m, _, hm1, heq⟩
  refine ⟨m ^ 2, ?_⟩
  unfold Quasiperfect
  rw [h1 m (by omega)]
  exact heq

end OMA.R_QuasiperfectNumbers_exists_quasiperfect_R2
