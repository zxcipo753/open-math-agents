import FormalConjectures.Wikipedia.WieferichPrime

/-!
# Fermat-Quotient `ZMod (p^2)` Reduction for Base-47 Wieferich Primes (`R2`)

Reduces `WieferichPrime.exists_isWieferichPrimeBase_47` to:
- `H1`: Bridge from `(47 : ZMod (p^2)) ^ (p - 1) = 1` (for prime `p ≠ 47`) to
  `IsWieferichPrimeBase 47 p`.
- `H2`: Existence of a prime `p ≠ 47` such that `(47 : ZMod (p^2)) ^ (p - 1) = 1`.
-/

namespace OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R2

/-- Bridge from the `ZMod (p^2)` power congruence to `IsWieferichPrimeBase 47 p`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 47 →
    (47 : ZMod (p ^ 2)) ^ (p - 1) = 1 → IsWieferichPrimeBase 47 p

/-- Existence of a prime `p ≠ 47` whose base-47 Fermat quotient vanishes modulo `p`. -/
def H2 : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ≠ 47 ∧ (47 : ZMod (p ^ 2)) ^ (p - 1) = 1

theorem main : H1 → H2 → type_of% @WieferichPrime.exists_isWieferichPrimeBase_47 := by
  intro h1 h2
  rcases h2 with ⟨p, hp, hne, hpow⟩
  exact ⟨p, h1 p hp hne hpow⟩

end OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R2
