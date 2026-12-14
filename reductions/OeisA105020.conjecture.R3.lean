import FormalConjectures.OEIS.«105020»
import Mathlib

/-!
# Parity Split on Index Parameter n (OeisA105020.conjecture)

Separates the existence of a semiprime term between consecutive odd-value occurrences
`a i = 2*n + 1` and `a j = 2*n + 3` (`j = i + n + 1`) into even `n ≥ 2` (`H1`) and odd
`n ≥ 1` (`H2`).
-/

namespace OMA.R_OeisA105020_conjecture_R3

open OeisA105020

/-- Even parameter `n ≥ 2`. -/
def H1 : Prop :=
  ∀ (n i j : ℕ), 2 ≤ n → Even n →
    a i = 2 * n + 1 → a j = 2 * n + 3 → j = i + n + 1 →
    ∃ k : ℕ, i < k ∧ k < j ∧ (a k).IsSemiprime

/-- Odd parameter `n ≥ 1`. -/
def H2 : Prop :=
  ∀ (n i j : ℕ), 1 ≤ n → Odd n →
    a i = 2 * n + 1 → a j = 2 * n + 3 → j = i + n + 1 →
    ∃ k : ℕ, i < k ∧ k < j ∧ (a k).IsSemiprime

theorem main : H1 → H2 → type_of% @OeisA105020.conjecture := by
  intro h1 h2 n i j hn hi hj hij
  rcases Nat.even_or_odd n with he | ho
  · have hn2 : 2 ≤ n := by rcases he with ⟨m, rfl⟩; omega
    exact h1 n i j hn2 he hi hj hij
  · exact h2 n i j hn ho hi hj hij

end OMA.R_OeisA105020_conjecture_R3
