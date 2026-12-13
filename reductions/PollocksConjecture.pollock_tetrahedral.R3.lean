import FormalConjectures.Wikipedia.PollocksConjecture

/-!
# Parity Split (`Even N` vs. `Odd N`) for Pollock's Tetrahedral Numbers Conjecture (`R3`)

Splits `PollocksConjecture.pollock_tetrahedral` (`∀ N, ∃ f : Fin 5 → ℕ, N = ∑ i, tetrahedral (f i)`)
into even integers (`H1`) and odd integers (`H2`).
-/

open PollocksConjecture

namespace OMA.R_PollocksConjecture_pollock_tetrahedral_R3

/-- Pollock's tetrahedral conjecture for even natural numbers. -/
def H1 : Prop :=
  ∀ N : ℕ, Even N → ∃ f : Fin 5 → ℕ, N = ∑ i, tetrahedral (f i)

/-- Pollock's tetrahedral conjecture for odd natural numbers. -/
def H2 : Prop :=
  ∀ N : ℕ, Odd N → ∃ f : Fin 5 → ℕ, N = ∑ i, tetrahedral (f i)

theorem main : H1 → H2 → type_of% @PollocksConjecture.pollock_tetrahedral := by
  intro h1 h2 N
  rcases Nat.even_or_odd N with hev | hodd
  · exact h1 N hev
  · exact h2 N hodd

end OMA.R_PollocksConjecture_pollock_tetrahedral_R3
