import FormalConjectures.Paper.LatinSquare

/-!
# Order-Parity Split (`Even n` vs. `Odd n`) for Brualdi's Latin-Square Near-Transversal Conjecture (`R3`)

Splits `LatinSquare.latinSquareNearTransversal` into even orders (`Even n`, `H1`, where full
transversals need not exist) and odd orders (`Odd n`, `H2`, the Ryser full-transversal regime).
-/

open LatinSquare

namespace OMA.R_LatinSquare_latinSquareNearTransversal_R3

/-- Brualdi's near-transversal conjecture for Latin squares of even order. -/
def H1 : Prop :=
  ∀ (n : ℕ), Even n → ∀ (L : LatinSquare n), ∃ ρ σ, IsNearTransversal L ρ σ

/-- Brualdi's near-transversal conjecture for Latin squares of odd order. -/
def H2 : Prop :=
  ∀ (n : ℕ), Odd n → ∀ (L : LatinSquare n), ∃ ρ σ, IsNearTransversal L ρ σ

theorem main : H1 → H2 → type_of% @LatinSquare.latinSquareNearTransversal := by
  intro h1 h2 n L
  rcases Nat.even_or_odd n with hev | hodd
  · exact h1 n hev L
  · exact h2 n hodd L

end OMA.R_LatinSquare_latinSquareNearTransversal_R3
