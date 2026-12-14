import FormalConjectures.ErdosProblems.«203»

/-!
# Covering-Prime Congruence and Chinese-Remainder Reduction for Erdős Problem 203 (`R3`)

Reduces `Erdos203.erdos_203` (`∃ m, m.Coprime 6 ∧ ∀ k l, ¬ (2^k * 3^l * m + 1).Prime`) to:
- `H1`: Chinese Remainder realization (for any finite set `P` of primes greater than `3` and
  residues `c : ℕ → ℕ`, there exists `m` coprime to `6` with `∀ p ∈ P, p < m ∧ m % p = c p % p`),
- `H2`: existence of a finite covering set `P` of primes greater than `3` and residues `c : ℕ → ℕ`
  such that for every `k, l : ℕ`, some `p ∈ P` divides `2^k * 3^l * c p + 1`.

Unconditionally proves that every `2^k * 3^l * m + 1` is divisible by a prime `p < m ≤ 2^k * 3^l * m + 1`,
hence composite.
-/

namespace OMA.R_Erdos203_erdos_203_R3

/-- Chinese Remainder realization of prime congruences with `m.Coprime 6` and `∀ p ∈ P, p < m`. -/
def H1 : Prop :=
  ∀ (P : Finset ℕ) (c : ℕ → ℕ), (∀ p ∈ P, p.Prime ∧ 3 < p) →
    ∃ m : ℕ, m.Coprime 6 ∧ ∀ p ∈ P, p < m ∧ m % p = c p % p

/-- Existence of a finite covering prime system for `2^k * 3^l * m + 1`. -/
def H2 : Prop :=
  ∃ (P : Finset ℕ) (c : ℕ → ℕ), (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
    ∀ k l : ℕ, ∃ p ∈ P, p ∣ 2 ^ k * 3 ^ l * c p + 1

theorem main : H1 → H2 → type_of% @Erdos203.erdos_203 := by
  intro h1 h2
  rcases h2 with ⟨P, c, hP, hcov⟩
  rcases h1 P c hP with ⟨m, hcop, hm⟩
  refine ⟨m, hcop, fun k l hprime => ?_⟩
  obtain ⟨p, hpP, hdvd_c⟩ := hcov k l
  obtain ⟨hpPrime, _⟩ := hP p hpP
  obtain ⟨hpm, hmod⟩ := hm p hpP
  have hmod_eq : (2 ^ k * 3 ^ l * m + 1) % p = (2 ^ k * 3 ^ l * c p + 1) % p := by
    rw [Nat.add_mod, Nat.mul_mod, hmod, ← Nat.mul_mod, ← Nat.add_mod]
  have hdvd_m : p ∣ 2 ^ k * 3 ^ l * m + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero, hmod_eq]
    exact Nat.mod_eq_zero_of_dvd hdvd_c
  have heq : p = 2 ^ k * 3 ^ l * m + 1 :=
    (hprime.eq_one_or_self_of_dvd p hdvd_m).resolve_left hpPrime.ne_one
  have hpow : 1 ≤ 2 ^ k * 3 ^ l := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hmle : m ≤ 2 ^ k * 3 ^ l * m := Nat.le_mul_of_pos_left m hpow
  omega

end OMA.R_Erdos203_erdos_203_R3
