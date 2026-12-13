import FormalConjectures.Wikipedia.LychrelNumbers

/-!
# Threshold Split (`0 < n < 196` vs. `196 ≤ n`) for the Base-10 Lychrel Conjecture (`R3`)

Splits `LychrelNumbers.no_lychrel_numbers_base10` (`∀ n > 0, ¬ IsLychrel10 n`) at the first
widely studied candidate `n = 196`:
- `H1`: finite verification below `196` (`0 < n < 196`),
- `H2`: open regime starting at `196` (`196 ≤ n`).
-/

open LychrelNumbers

namespace OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R3

/-- Finite verification below the first Lychrel candidate `196` (`0 < n < 196`). -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n < 196 → ¬ IsLychrel10 n

/-- Open regime starting at `196` (`196 ≤ n`). -/
def H2 : Prop :=
  ∀ n : ℕ, 196 ≤ n → ¬ IsLychrel10 n

theorem main : H1 → H2 → type_of% @LychrelNumbers.no_lychrel_numbers_base10 := by
  intro h1 h2 n hn
  by_cases hlt : n < 196
  · exact h1 n hn hlt
  · exact h2 n (by omega)

end OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R3
