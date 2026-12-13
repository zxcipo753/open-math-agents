import FormalConjectures.Paper.Dubner

/-!
# Residue-Mod-6 Split (`6 ∣ n` vs. `¬ 6 ∣ n`) for Dubner's Twin-Prime Goldbach Conjecture (`R2`)

Splits even integers `n > 4208` in `DubnerConjecture.dubner_conjecture` into:
- `H1`: multiples of `6` (sums of opposite-sign twin primes `≡ ±1 (mod 6)`),
- `H2`: even integers not divisible by `6` (`n % 6 = 2` or `n % 6 = 4`).
-/

open DubnerConjecture

namespace OMA.R_DubnerConjecture_dubner_conjecture_R2

/-- Dubner's conjecture for even integers `n > 4208` divisible by `6`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4208 < n → Even n → 6 ∣ n →
    ∃ p q : ℕ, IsTwinPrime p ∧ IsTwinPrime q ∧ p + q = n

/-- Dubner's conjecture for even integers `n > 4208` not divisible by `6`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4208 < n → Even n → ¬ 6 ∣ n →
    ∃ p q : ℕ, IsTwinPrime p ∧ IsTwinPrime q ∧ p + q = n

theorem main : H1 → H2 → type_of% @DubnerConjecture.dubner_conjecture := by
  intro h1 h2 n hn hev
  by_cases h6 : 6 ∣ n
  · exact h1 n hn hev h6
  · exact h2 n hn hev h6

end OMA.R_DubnerConjecture_dubner_conjecture_R2
