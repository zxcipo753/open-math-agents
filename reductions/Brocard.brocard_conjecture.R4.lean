import FormalConjectures.Wikipedia.BrocardConjecture

/-!
# Bounded (`1 ≤ n ≤ 10^6`) vs. Asymptotic (`10^6 < n`) Split for Brocard's Conjecture (`R4`)

Splits `Brocard.brocard_conjecture` into:
- `H1`: Finite bounded verification `1 ≤ n ≤ 10^6`.
- `H2`: Explicit asymptotic regime `10^6 < n`.
-/

namespace OMA.R_Brocard_brocard_conjecture_R4

open Finset

/-- Bounded regime (`1 ≤ n ≤ 10^6`) of Brocard's conjecture. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 1000000 →
    4 ≤ ((Ioo ((n.nth Nat.Prime) ^ 2) (((n + 1).nth Nat.Prime) ^ 2)).filter Nat.Prime).card

/-- Asymptotic regime (`10^6 < n`) of Brocard's conjecture. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n →
    4 ≤ ((Ioo ((n.nth Nat.Prime) ^ 2) (((n + 1).nth Nat.Prime) ^ 2)).filter Nat.Prime).card

theorem main : H1 → H2 → type_of% @Brocard.brocard_conjecture := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 1000000
  · exact h1 n hn hle
  · exact h2 n (lt_of_not_ge hle)

end OMA.R_Brocard_brocard_conjecture_R4
