import OMAStatements.S_wp_are_there_infinitely_many_newman_shanks_williams_primes

/-!
# Index-Based Reduction, `S₃ = 7` Discharge, and Dyadic Unboundedness for `wp-are-there-infinitely-many-newman-shanks-williams-primes`

Unconditionally proves:
1. `nswSeq 3 = 7` is prime, discharging all thresholds `N < 7`.
2. `2 * n ≤ nswSeq n` for all `n ≥ 3`, so every odd-index witness `m ≥ 2` satisfies
   `10 ≤ nswSeq (2 * m + 1)` and every `m > 2 ^ r` satisfies `2 ^ r < nswSeq (2 * m + 1)`.
3. Eliminates `Set.Infinite` and the prime-value existential in favor of odd indices `m`:
   - `H1`: existence of an NSW prime index `m ≥ 2` (`(nswSeq (2 * m + 1)).Prime`);
   - `H2`: dyadic unboundedness `2 ^ r < m` (`8 ≤ r`) of NSW prime indices.
-/

namespace OMA.R_wp_are_there_infinitely_many_newman_shanks_williams_primes_R1

open OMA.S_wp_are_there_infinitely_many_newman_shanks_williams_primes

private lemma two_mul_le_nswSeq : ∀ k : ℕ, 2 * (k + 3) ≤ nswSeq (k + 3) ∧
    2 * (k + 4) ≤ nswSeq (k + 4) := by
  intro k
  induction k with
  | zero =>
    constructor <;> decide
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hrec : nswSeq (k + 1 + 4) = 2 * nswSeq (k + 4) + nswSeq (k + 3) := by
      rw [show k + 1 + 4 = k + 5 by omega]
      rfl
    omega

private lemma nsw_three_prime : (nswSeq 3).Prime := by
  have h3 : nswSeq 3 = 7 := by decide
  rw [h3]
  decide

/-- Existence of an NSW prime index `m ≥ 2`. -/
def H1 : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ (nswSeq (2 * m + 1)).Prime

/-- Dyadic unboundedness (`2 ^ r < m`, `8 ≤ r`) of NSW prime indices. -/
def H2 : Prop :=
  ∀ r : ℕ, 8 ≤ r → ∃ m : ℕ, 2 ^ r < m ∧ (nswSeq (2 * m + 1)).Prime

theorem main :
    H1 → H2 → type_of% @OMA.S_wp_are_there_infinitely_many_newman_shanks_williams_primes.main := by
  intro h2 hdyad
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  by_cases hlt7 : N < 7
  · exact ⟨nswSeq 3, ⟨nsw_three_prime, ⟨1, rfl⟩⟩, by
      have h3 : nswSeq 3 = 7 := by decide
      omega⟩
  · by_cases heq7 : N = 7
    · subst heq7
      obtain ⟨m, hm2, hprime⟩ := h2
      have hge := (two_mul_le_nswSeq (2 * m - 2)).1
      have heq : 2 * m - 2 + 3 = 2 * m + 1 := by omega
      rw [heq] at hge
      exact ⟨nswSeq (2 * m + 1), ⟨hprime, ⟨m, rfl⟩⟩, by omega⟩
    · obtain ⟨m, hpow, hprime⟩ := hdyad N (by omega)
      have hNlt : N < 2 ^ N := Nat.lt_two_pow_self
      have hge := (two_mul_le_nswSeq (2 * m - 2)).1
      have heq : 2 * m - 2 + 3 = 2 * m + 1 := by omega
      rw [heq] at hge
      exact ⟨nswSeq (2 * m + 1), ⟨hprime, ⟨m, rfl⟩⟩, by omega⟩

end OMA.R_wp_are_there_infinitely_many_newman_shanks_williams_primes_R1
