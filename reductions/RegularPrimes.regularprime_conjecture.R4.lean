import FormalConjectures.Wikipedia.RegularPrimes
import Mathlib

/-!
# Kummer–Bernoulli Half-Index Reduction of the Infinitude of Regular Primes

Reduces `RegularPrimes.regularprime_conjecture` (`regularPrimes.Infinite`) to:
- `H1`: Kummer's criterion (classical theorem) — a prime `p` is regular whenever `p` divides no
  numerator of the even-indexed Bernoulli numbers `B_k` for `2 ≤ k ≤ p - 3`;
- `H2`: existence of arbitrarily large odd primes `p ≥ 5` whose half-indexed Bernoulli numerators
  `(bernoulli' (2 * j)).num` (`1 ≤ j ≤ (p - 3) / 2`) are all indivisible by `p`.

In `main`, proves unconditionally for every prime `p ≥ 5` that `p` is odd and that the map
`j ↦ 2 * j` surjects `Finset.Icc 1 ((p - 3) / 2)` onto `{k ∈ Finset.Icc 2 (p - 3) | Even k}`,
converting `H2` into Kummer's criterion and deducing `regularPrimes.Infinite`.
-/

namespace OMA.R_RegularPrimes_regularprime_conjecture_R4

open RegularPrimes

/-- Kummer's criterion (sufficient direction): a prime `p` is regular if it does not divide the
numerator of any even-indexed Bernoulli number `B_k` for `2 ≤ k ≤ p - 3`. -/
def H1 : Prop :=
  ∀ (p : ℕ) (hp : p.Prime),
    (∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num) →
    @IsRegularPrime p ⟨hp⟩

/-- Infinitude of odd primes `p ≥ 5` passing the half-indexed Bernoulli non-divisibility test
`∀ j ∈ Icc 1 ((p - 3) / 2), ¬ (p : ℤ) ∣ (bernoulli' (2 * j)).num`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ p : ℕ, M < p ∧ 5 ≤ p ∧ p.Prime ∧
    ∀ j ∈ Finset.Icc 1 ((p - 3) / 2), ¬ (p : ℤ) ∣ (bernoulli' (2 * j)).num

theorem main : H1 → H2 → type_of% @RegularPrimes.regularprime_conjecture := by
  intro h1 h2
  refine Set.infinite_of_forall_exists_gt ?_
  intro M
  obtain ⟨p, hMp, hp5, hp, hbern⟩ := h2 M
  refine ⟨p, ⟨hp, h1 p hp ?_⟩, hMp⟩
  intro k hk heven
  obtain ⟨hk2, hkp⟩ := Finset.mem_Icc.mp hk
  rcases heven with ⟨j, rfl⟩
  have h2j : j + j = 2 * j := by omega
  rw [h2j] at hk2 hkp ⊢
  have hj_mem : j ∈ Finset.Icc 1 ((p - 3) / 2) := by
    rw [Finset.mem_Icc]
    omega
  exact hbern j hj_mem

end OMA.R_RegularPrimes_regularprime_conjecture_R4
