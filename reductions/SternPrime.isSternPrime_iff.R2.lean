import FormalConjectures.Wikipedia.SternPrime

/-!
# Membership, Finite Exclusion, and Infinite Cutoff Split of Stern Primes

Splits the exact classification of Stern primes into:
1. `H1`: each of the 8 known candidates `{2, 3, 17, 137, 227, 977, 1187, 1493}` is a Stern prime,
2. `H2`: no other integer `q ≤ 1493` is a Stern prime, and
3. `H3`: no integer `q > 1493` is a Stern prime.
-/

namespace OMA.R_SternPrime_isSternPrime_iff_R2

open SternPrime

/-- The 8 known candidates are Stern primes. -/
def H1 : Prop :=
  ∀ q ∈ ({2, 3, 17, 137, 227, 977, 1187, 1493} : Set ℕ), IsSternPrime q

/-- No integer `q ≤ 1493` outside the 8 known examples is a Stern prime. -/
def H2 : Prop :=
  ∀ q : ℕ, q ≤ 1493 → q ∉ ({2, 3, 17, 137, 227, 977, 1187, 1493} : Set ℕ) → ¬ IsSternPrime q

/-- No integer `q > 1493` is a Stern prime. -/
def H3 : Prop :=
  ∀ q : ℕ, 1493 < q → ¬ IsSternPrime q

theorem main : H1 → H2 → H3 → type_of% @SternPrime.isSternPrime_iff := by
  intro h1 h2 h3 q
  constructor
  · intro hq
    by_contra hnot
    rcases le_or_gt q 1493 with hle | hgt
    · exact h2 q hle hnot hq
    · exact h3 q hgt hq
  · exact h1 q

end OMA.R_SternPrime_isSternPrime_iff_R2
