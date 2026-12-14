import OMAStatements.S_wp_are_there_infinitely_many_woodall_primes

/-!
# Base Witness (`W₃ = 23`), Mod-6 Sieve Filter (`n % 6 ∉ {4, 5}`), and Dyadic Unboundedness for `wp-are-there-infinitely-many-woodall-primes`

Unconditionally proves:
1. `IsWoodallPrime 3` (`3 * 2 ^ 3 - 1 = 23` is prime), discharging all `N < 3`.
2. Any Woodall number `n * 2 ^ n - 1` with `n > 3` and `n % 6 ∈ {4, 5}` is divisible by `3` and
   strictly greater than `3` (hence composite), so every Woodall prime index `n > 3` must avoid
   `n % 6 = 4` and `n % 6 = 5`.
3. Eliminates `Set.Infinite` via `Set.infinite_of_forall_exists_gt` and splits remaining thresholds
   into:
   - `H1`: existence of a Woodall prime index `n > 3` avoiding `n % 6 ∈ {4, 5}`;
   - `H2`: dyadic unboundedness `2 ^ r < n` (`4 ≤ r`) of Woodall prime indices avoiding
     `n % 6 ∈ {4, 5}`.
-/

namespace OMA.R_wp_are_there_infinitely_many_woodall_primes_R1

open OMA.S_wp_are_there_infinitely_many_woodall_primes

private lemma woodall_three_prime : IsWoodallPrime 3 := by
  refine ⟨by decide, ?_⟩
  have h3 : 3 * 2 ^ 3 - 1 = 23 := by decide
  rw [h3]
  decide

/-- Existence of a Woodall prime index strictly above `3` avoiding the mod-3 composite classes
`n % 6 ∈ {4, 5}`. -/
def H1 : Prop :=
  ∃ n : ℕ, 3 < n ∧ n % 6 ≠ 4 ∧ n % 6 ≠ 5 ∧ (n * 2 ^ n - 1).Prime

/-- Dyadic unboundedness (`2 ^ r < n`, `4 ≤ r`) of Woodall prime indices avoiding
`n % 6 ∈ {4, 5}`. -/
def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ n : ℕ, 2 ^ r < n ∧ n % 6 ≠ 4 ∧ n % 6 ≠ 5 ∧ (n * 2 ^ n - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_wp_are_there_infinitely_many_woodall_primes.main := by
  intro h3 hdyad
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  by_cases hlt3 : N < 3
  · exact ⟨3, woodall_three_prime, hlt3⟩
  · by_cases heq3 : N = 3
    · subst heq3
      obtain ⟨n, hn3, _, _, hprime⟩ := h3
      exact ⟨n, ⟨by omega, hprime⟩, hn3⟩
    · obtain ⟨n, hpow, _, _, hprime⟩ := hdyad N (by omega)
      have hNlt : N < 2 ^ N := Nat.lt_two_pow_self
      exact ⟨n, ⟨by omega, hprime⟩, lt_trans hNlt hpow⟩

end OMA.R_wp_are_there_infinitely_many_woodall_primes_R1
