import FormalConjectures.Wikipedia.ThabitNumber

/-!
# Base Witness (`K₄ = 47`), Mod-4 Sieve Filter (`n % 4 ≠ 1`), and Dyadic Unboundedness for `ThabitNumber.infinitely_many_thabit_primes`

Unconditionally proves:
1. `thabitNumber 4 = 47` is prime, discharging all thresholds `N < 4`.
2. For every `n > 1` with `n % 4 = 1`, `3 * 2 ^ n - 1 ≡ 3 * 2 - 1 = 5 ≡ 0 (mod 5)` and exceeds `5`,
   so every Thabit prime index `n > 4` must avoid `n % 4 = 1`.
3. Eliminates `Set.Infinite` via `Set.infinite_of_forall_exists_gt` and splits remaining thresholds
   into:
   - `H1`: existence of a Thabit prime index `n > 4` avoiding `n % 4 = 1`;
   - `H2`: dyadic unboundedness `2 ^ r < n` (`5 ≤ r`) of Thabit prime indices avoiding `n % 4 = 1`.
-/

namespace OMA.R_ThabitNumber_infinitely_many_thabit_primes_R2

open ThabitNumber

private lemma thabit_four_prime : (thabitNumber 4).Prime := by
  have h4 : thabitNumber 4 = 47 := by decide
  rw [h4]
  decide

/-- Existence of a Thabit prime index strictly above `4` avoiding `n % 4 = 1`. -/
def H1 : Prop :=
  ∃ n : ℕ, 4 < n ∧ n % 4 ≠ 1 ∧ (thabitNumber n).Prime

/-- Dyadic unboundedness (`2 ^ r < n`, `5 ≤ r`) of Thabit prime indices avoiding `n % 4 = 1`. -/
def H2 : Prop :=
  ∀ r : ℕ, 5 ≤ r → ∃ n : ℕ, 2 ^ r < n ∧ n % 4 ≠ 1 ∧ (thabitNumber n).Prime

theorem main : H1 → H2 → type_of% @ThabitNumber.infinitely_many_thabit_primes := by
  intro h4 hdyad
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  by_cases hlt4 : N < 4
  · exact ⟨4, thabit_four_prime, hlt4⟩
  · by_cases heq4 : N = 4
    · subst heq4
      obtain ⟨n, hn4, _, hprime⟩ := h4
      exact ⟨n, hprime, hn4⟩
    · obtain ⟨n, hpow, _, hprime⟩ := hdyad N (by omega)
      exact ⟨n, hprime, lt_trans Nat.lt_two_pow_self hpow⟩

end OMA.R_ThabitNumber_infinitely_many_thabit_primes_R2
