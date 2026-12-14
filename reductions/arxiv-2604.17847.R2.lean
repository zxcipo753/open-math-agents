import OMAStatements.S_arxiv_2604_17847
import Mathlib

/-!
# Quadratic-Residue Mod-5 Splitting for Pisano Rank Divisibility (arxiv-2604.17847)

Partitions odd primes `q` according to their splitting behavior in `ℚ(√5)`: the ramified
prime `q = 5`, split primes `q ≡ ±1 (mod 5)`, and inert primes `q ≡ ±2 (mod 5)`.
-/

namespace OMA.R_arxiv_2604_17847_R2

open OMA.S_arxiv_2604_17847

/-- Ramified prime `q = 5`. -/
def H1 : Prop :=
  (S 5).Nonempty →
    ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD 5] ∧ rankOfApparition p ∣ pisano 5

/-- Split odd primes `q ≡ 1` or `4 (mod 5)`. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → (q % 5 = 1 ∨ q % 5 = 4) → (S q).Nonempty →
    ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ rankOfApparition p ∣ pisano q

/-- Inert odd primes `q ≡ 2` or `3 (mod 5)`. -/
def H3 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → (q % 5 = 2 ∨ q % 5 = 3) → (S q).Nonempty →
    ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ rankOfApparition p ∣ pisano q

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2604_17847.main := by
  intro h1 h2 h3 q hq hq2 hne
  by_cases hq5 : q = 5
  · subst hq5
    exact h1 hne
  · have hndvd : ¬ 5 ∣ q := by
      intro hd
      rcases (Nat.dvd_prime hq).mp hd with h51 | h5q
      · omega
      · exact hq5 h5q.symm
    have hmod : q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by
      have : q % 5 ≠ 0 := by intro h0; exact hndvd (Nat.dvd_of_mod_eq_zero h0)
      omega
    rcases hmod with h | h | h | h
    · exact h2 q hq hq2 (Or.inl h) hne
    · exact h3 q hq hq2 (Or.inl h) hne
    · exact h3 q hq hq2 (Or.inr h) hne
    · exact h2 q hq hq2 (Or.inr h) hne

end OMA.R_arxiv_2604_17847_R2
