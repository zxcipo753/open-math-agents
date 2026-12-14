import FormalConjectures.Wikipedia.EllipticDivisibilitySequence

/-!
# Even/Odd Index Parity Split for Einsiedler–Everest–Ward Prime Finiteness (`R2`)

Splits the set `{n : ℕ | 1 ≤ n ∧ (W n).natAbs.Prime}` of prime terms in any non-degenerate
nonsingular elliptic divisibility sequence into:
- `H1`: Even indices (`Even n`),
- `H2`: Odd indices (`Odd n`),
and recombines unconditionally via `Set.Finite.union`.
-/

namespace OMA.R_EllipticDivisibilitySequence_einsiedler_everest_ward_finite_primes_R2

open EllipticDivisibilitySequence

/-- Finiteness of prime terms at even positive indices of a non-degenerate nonsingular EDS. -/
def H1 : Prop :=
  ∀ W : ℤ → ℤ,
    IsNonsingularEDS W →
    (∀ n : ℤ, n ≠ 0 → W n ≠ 0) →
    {n : ℕ | 1 ≤ n ∧ Even n ∧ (W n).natAbs.Prime}.Finite

/-- Finiteness of prime terms at odd positive indices of a non-degenerate nonsingular EDS. -/
def H2 : Prop :=
  ∀ W : ℤ → ℤ,
    IsNonsingularEDS W →
    (∀ n : ℤ, n ≠ 0 → W n ≠ 0) →
    {n : ℕ | 1 ≤ n ∧ Odd n ∧ (W n).natAbs.Prime}.Finite

theorem main :
    H1 → H2 → type_of% @EllipticDivisibilitySequence.einsiedler_everest_ward_finite_primes := by
  intro h1 h2 W hEDS hne
  have hsub : {n : ℕ | 1 ≤ n ∧ (W n).natAbs.Prime} ⊆
      {n : ℕ | 1 ≤ n ∧ Even n ∧ (W n).natAbs.Prime} ∪
      {n : ℕ | 1 ≤ n ∧ Odd n ∧ (W n).natAbs.Prime} := by
    rintro n ⟨hn, hp⟩
    rcases Nat.even_or_odd n with hev | hodd
    · exact Or.inl ⟨hn, hev, hp⟩
    · exact Or.inr ⟨hn, hodd, hp⟩
  exact ((h1 W hEDS hne).union (h2 W hEDS hne)).subset hsub

end OMA.R_EllipticDivisibilitySequence_einsiedler_everest_ward_finite_primes_R2
