import FormalConjectures.OEIS.«945»

/-!
# Unconditional Verification of `p = 2` and Residue-Mod-4 Split for the Euclid–Mullin Sequence (`R3`)

Unconditionally proves that `p = 2` (`a 1 = 2`) occurs in the Euclid–Mullin sequence `OeisA945.a`,
and splits all odd primes `p > 2` into:
- `H1`: primes `p ≡ 1 (mod 4)`,
- `H2`: primes `p ≡ 3 (mod 4)`.
-/

namespace OMA.R_OeisA945_every_prime_occurs_R3

open OeisA945

/-- Euclid–Mullin prime occurrence for primes `p ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∃ n ≥ 1, a n = p

/-- Euclid–Mullin prime occurrence for primes `p ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → ∃ n ≥ 1, a n = p

theorem main : H1 → H2 → type_of% @OeisA945.every_prime_occurs := by
  intro h1 h2 p hp
  by_cases hp2 : p = 2
  · subst hp2
    exact ⟨1, le_rfl, by simp [a, b]⟩
  · have hodd : p % 2 = 1 := by
      have := hp.eq_two_or_odd
      omega
    have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases h4 with h4 | h4
    · exact h1 p hp h4
    · exact h2 p hp h4

end OMA.R_OeisA945_every_prime_occurs_R3
