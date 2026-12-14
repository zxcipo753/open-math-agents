import OMAStatements.S_opg_alexas_conjecture_on_primality
import Mathlib

/-!
# Primality Forward Direction and Even/Odd Composite Exclusion Split (opg-alexas-conjecture-on-primality)

Decomposes Alexa's primality equivalence for `p ≥ 8` into three independent arithmetic parts:
the forward congruence sum for primes (`H1`), ruling out even composites (`H2`), and ruling
out odd composites (`H3`).
-/

namespace OMA.R_opg_alexas_conjecture_on_primality_R2

open OMA.S_opg_alexas_conjecture_on_primality

/-- Forward direction: every prime `p ≥ 8` satisfies the Fermat-sum identity. -/
def H1 : Prop :=
  ∀ p : ℕ, 8 ≤ p → p.Prime →
    ∑ i ∈ Finset.Icc 1 ⌊(p : ℝ) ^ ((1 : ℝ) / 3) / 2⌋₊, (2 * i + 1) ^ (p - 1) % p =
      ⌊(p : ℝ) ^ ((1 : ℝ) / 3) / 2⌋₊

/-- Even composites `p ≥ 8` never satisfy the Fermat-sum identity. -/
def H2 : Prop :=
  ∀ p : ℕ, 8 ≤ p → Even p →
    ∑ i ∈ Finset.Icc 1 ⌊(p : ℝ) ^ ((1 : ℝ) / 3) / 2⌋₊, (2 * i + 1) ^ (p - 1) % p ≠
      ⌊(p : ℝ) ^ ((1 : ℝ) / 3) / 2⌋₊

/-- Odd composites `p ≥ 8` never satisfy the Fermat-sum identity. -/
def H3 : Prop :=
  ∀ p : ℕ, 8 ≤ p → Odd p → ¬ p.Prime →
    ∑ i ∈ Finset.Icc 1 ⌊(p : ℝ) ^ ((1 : ℝ) / 3) / 2⌋₊, (2 * i + 1) ^ (p - 1) % p ≠
      ⌊(p : ℝ) ^ ((1 : ℝ) / 3) / 2⌋₊

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_alexas_conjecture_on_primality.main := by
  intro h1 h2 h3 p hp
  constructor
  · exact h1 p hp
  · intro hsum
    by_contra hnp
    rcases Nat.even_or_odd p with he | ho
    · exact h2 p hp he hsum
    · exact h3 p hp ho hnp hsum

end OMA.R_opg_alexas_conjecture_on_primality_R2
