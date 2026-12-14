import FormalConjectures.Paper.IrvingLeatherStableMatchings

/-!
# Even-vs-Odd Exponent Split of the Irving-Leather Power-of-Two Conjecture

Splits `maxStableMatchings (2 ^ k) = irvingLeatherCount k` into even exponents `k = 2m`
(powers of 4) and odd exponents `k = 2m + 1`.
-/

namespace OMA.R_IrvingLeather_irving_leather_pow_two_R3

open IrvingLeather

/-- Even exponents `k = 2 * m`. -/
def H1 : Prop :=
  ∀ m : ℕ, maxStableMatchings (2 ^ (2 * m)) = irvingLeatherCount (2 * m)

/-- Odd exponents `k = 2 * m + 1`. -/
def H2 : Prop :=
  ∀ m : ℕ, maxStableMatchings (2 ^ (2 * m + 1)) = irvingLeatherCount (2 * m + 1)

theorem main : H1 → H2 → type_of% @IrvingLeather.irving_leather_pow_two := by
  intro h1 h2 k
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : m + m = 2 * m := by omega
    rw [hm]
    exact h1 m
  · exact h2 m

end OMA.R_IrvingLeather_irving_leather_pow_two_R3
