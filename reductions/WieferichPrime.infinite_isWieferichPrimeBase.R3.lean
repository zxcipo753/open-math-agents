import FormalConjectures.Wikipedia.WieferichPrime

/-!
# Reduction for Infinitely Many Wieferich Primes to Base `a`

We split the base `a : ℕ` by parity into even bases (`H1`) and odd bases (`H2`).
-/

namespace OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R3

def H1 : Prop :=
  ∀ a : ℕ, Even a → {p : ℕ | IsWieferichPrimeBase a p}.Infinite

def H2 : Prop :=
  ∀ a : ℕ, Odd a → {p : ℕ | IsWieferichPrimeBase a p}.Infinite

theorem main : H1 → H2 → type_of% @WieferichPrime.infinite_isWieferichPrimeBase := by
  intro h1 h2 a
  rcases Nat.even_or_odd a with hev | hodd
  · exact h1 a hev
  · exact h2 a hodd

end OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R3
