import FormalConjectures.Paper.LatinSquare

/-!
# Orthogonal Array `OA(144, 13, 12, 2)` Reduction for `LatinSquare.molsOrder12` (`R1`)

Reduces `LatinSquare.molsOrder12` (`HasCompleteMOLS 12`) to the Bose–Bush orthogonal array
formulation:
- `H1`: Any orthogonal array `OA(144, 13, 12, 2)` (a `144 × 13` table over `Fin 12` whose every
  ordered pair of distinct columns is injective) induces `11` mutually orthogonal Latin squares
  of order `12`.
- `H2`: Existence of an orthogonal array `OA(144, 13, 12, 2)`.
-/

namespace OMA.R_LatinSquare_molsOrder12_R1

/-- Bose–Bush construction: an `OA(144, 13, 12, 2)` yields a complete set of `11` MOLS of order `12`. -/
def H1 : Prop :=
  (∃ A : Fin 144 → Fin 13 → Fin 12,
    ∀ i j : Fin 13, i ≠ j → Function.Injective (fun r : Fin 144 => (A r i, A r j))) →
  LatinSquare.HasCompleteMOLS 12

/-- Existence of an orthogonal array `OA(144, 13, 12, 2)`. -/
def H2 : Prop :=
  ∃ A : Fin 144 → Fin 13 → Fin 12,
    ∀ i j : Fin 13, i ≠ j → Function.Injective (fun r : Fin 144 => (A r i, A r j))

theorem main : H1 → H2 → type_of% @LatinSquare.molsOrder12 := by
  intro h1 h2
  exact h1 h2

end OMA.R_LatinSquare_molsOrder12_R1
