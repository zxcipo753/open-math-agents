import OMAStatements.S_arxiv_2605_00573
import Mathlib

/-!
# Parity and Mod-3 Congruence Split for Space-Diagonal Square-Free Primes (arxiv-2605.00573)

Splits master hits `(a, b, m, n)` according to the parity and divisibility by `3` of
`spaceDiagonalSquared a b m n`.
-/

namespace OMA.R_arxiv_2605_00573_R2

open OMA.S_arxiv_2605_00573

/-- Even `spaceDiagonalSquared a b m n`. -/
def H1 : Prop :=
  ∀ a b m n : ℕ, IsMasterHit a b m n → Even (spaceDiagonalSquared a b m n) →
    ∃ p : ℕ, p.Prime ∧ p ∣ spaceDiagonalSquared a b m n ∧
      ¬ p ^ 2 ∣ spaceDiagonalSquared a b m n ∧
      ∀ z ∈ canonicalValues a b m n, p.Coprime z

/-- Odd `spaceDiagonalSquared a b m n` divisible by `3`. -/
def H2 : Prop :=
  ∀ a b m n : ℕ, IsMasterHit a b m n → Odd (spaceDiagonalSquared a b m n) →
    3 ∣ spaceDiagonalSquared a b m n →
    ∃ p : ℕ, p.Prime ∧ p ∣ spaceDiagonalSquared a b m n ∧
      ¬ p ^ 2 ∣ spaceDiagonalSquared a b m n ∧
      ∀ z ∈ canonicalValues a b m n, p.Coprime z

/-- Odd `spaceDiagonalSquared a b m n` coprime to `3`. -/
def H3 : Prop :=
  ∀ a b m n : ℕ, IsMasterHit a b m n → Odd (spaceDiagonalSquared a b m n) →
    ¬ 3 ∣ spaceDiagonalSquared a b m n →
    ∃ p : ℕ, p.Prime ∧ p ∣ spaceDiagonalSquared a b m n ∧
      ¬ p ^ 2 ∣ spaceDiagonalSquared a b m n ∧
      ∀ z ∈ canonicalValues a b m n, p.Coprime z

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2605_00573.main := by
  intro h1 h2 h3 a b m n hhit
  rcases Nat.even_or_odd (spaceDiagonalSquared a b m n) with he | ho
  · exact h1 a b m n hhit he
  · by_cases h3d : 3 ∣ spaceDiagonalSquared a b m n
    · exact h2 a b m n hhit ho h3d
    · exact h3 a b m n hhit ho h3d

end OMA.R_arxiv_2605_00573_R2
