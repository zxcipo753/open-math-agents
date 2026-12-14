import FormalConjectures.OEIS.«38098»
import Mathlib

/-!
# Separating Global Injectivity and Tail Monotonicity of Prime-Square Density (OeisA38098.conjecture2)

Separates the conjecture on `π(n^2) / n^2` into global injectivity for all `m, n ≥ 1` (`H1`)
and strict monotone decrease for all `n > 15646` (`H2`).
-/

namespace OMA.R_OeisA38098_conjecture2_R4

open OeisA38098

/-- Global injectivity of `π(n^2) / n^2` on positive integers. -/
def H1 : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
    (Nat.primeCounting (m ^ 2) : ℚ) / (m ^ 2 : ℚ) =
    (Nat.primeCounting (n ^ 2) : ℚ) / (n ^ 2 : ℚ) → m = n

/-- Strict monotone decrease of `π(n^2) / n^2` for `15646 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 15646 < n →
    (Nat.primeCounting ((n + 1) ^ 2) : ℚ) / ((n + 1) ^ 2 : ℚ) <
    (Nat.primeCounting (n ^ 2) : ℚ) / (n ^ 2 : ℚ)

theorem main : H1 → H2 → type_of% @OeisA38098.conjecture2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_OeisA38098_conjecture2_R4
