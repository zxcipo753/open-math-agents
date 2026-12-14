import OMAStatements.S_wp_are_there_infinitely_many_cluster_primes

/-!
# Base Witness (`p = 5`) and Dyadic Unboundedness Reduction for `wp-are-there-infinitely-many-cluster-primes`

Unconditionally proves `IsClusterPrime 5` (since the only positive even `k` with `k + 3 ≤ 5` is
`k = 2 = 5 - 3`), discharging all `N < 5` and dropping the `p ≠ 2` guard for `p > 5`.
Eliminates `Set.Infinite` via `Set.infinite_of_forall_exists_gt` and splits remaining thresholds
into:
- `H1`: existence of a cluster prime strictly above `5`;
- `H2`: dyadic unboundedness `2 ^ r < p` (`6 ≤ r`) of cluster primes.
-/

namespace OMA.R_wp_are_there_infinitely_many_cluster_primes_R1

open OMA.S_wp_are_there_infinitely_many_cluster_primes

private lemma isClusterPrime_five : IsClusterPrime 5 := by
  refine ⟨by decide, by decide, fun k hev hk0 hk5 => ?_⟩
  obtain ⟨m, rfl⟩ := hev
  have hm1 : m = 1 := by omega
  subst hm1
  exact ⟨5, 3, by decide, by decide, le_rfl, by decide, by decide⟩

/-- Existence of a cluster prime strictly above `5`. -/
def H1 : Prop :=
  ∃ p : ℕ, 5 < p ∧ p.Prime ∧
    ∀ k : ℕ, Even k → 0 < k → k + 3 ≤ p →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ p ∧ r ≤ p ∧ q - r = k

/-- Dyadic unboundedness (`2 ^ r < p`, `6 ≤ r`) of cluster primes. -/
def H2 : Prop :=
  ∀ m : ℕ, 6 ≤ m → ∃ p : ℕ, 2 ^ m < p ∧ p.Prime ∧
    ∀ k : ℕ, Even k → 0 < k → k + 3 ≤ p →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ p ∧ r ≤ p ∧ q - r = k

theorem main :
    H1 → H2 → type_of% @OMA.S_wp_are_there_infinitely_many_cluster_primes.main := by
  intro h5 hdyad
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  by_cases hlt5 : N < 5
  · exact ⟨5, isClusterPrime_five, hlt5⟩
  · by_cases heq5 : N = 5
    · subst heq5
      obtain ⟨p, hp5, hp, hdiff⟩ := h5
      exact ⟨p, ⟨hp, by omega, hdiff⟩, hp5⟩
    · obtain ⟨p, hpow, hp, hdiff⟩ := hdyad N (by omega)
      have hNlt : N < 2 ^ N := Nat.lt_two_pow_self
      exact ⟨p, ⟨hp, by omega, hdiff⟩, lt_trans hNlt hpow⟩

end OMA.R_wp_are_there_infinitely_many_cluster_primes_R1
