import FormalConjectures.Paper.Kurepa

/-!
# Prime Reduction and Residue-Mod-4 Split for Kurepa's Left-Factorial Conjecture (`R3`)

Uses `Kurepa.kurepa_conjecture.prime_reduction` to unconditionally discharge all composite integers
`n > 2`, reducing `Kurepa.kurepa_conjecture` to odd primes `p > 2`, split by residue modulo `4`:
- `H1`: primes `p ≡ 1 (mod 4)`,
- `H2`: primes `p ≡ 3 (mod 4)`.
-/

namespace OMA.R_Kurepa_kurepa_conjecture_R3

open Kurepa

/-- Kurepa's conjecture for primes `p ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → left_factorial p % p ≠ 0

/-- Kurepa's conjecture for primes `p ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → left_factorial p % p ≠ 0

theorem main : H1 → H2 → type_of% @Kurepa.kurepa_conjecture := by
  intro h1 h2
  refine Kurepa.kurepa_conjecture.prime_reduction.mpr ?_
  intro p hp hprime
  have hodd : p % 2 = 1 := by
    have := hprime.eq_two_or_odd
    omega
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases h4 with h4 | h4
  · exact h1 p hprime h4
  · exact h2 p hprime h4

end OMA.R_Kurepa_kurepa_conjecture_R3
