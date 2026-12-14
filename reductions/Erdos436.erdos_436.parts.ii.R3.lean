import FormalConjectures.ErdosProblems.«436»

/-!
# Cubic Base Case and Mod-4 Split of Erdos Problem 436 (Part ii)

Separates the cubic case `k = 3` (`runLimsup 3 3 < ⊤`) from higher odd powers split by
residue modulo 4 (`k ≡ 1 [MOD 4]` with `k ≥ 5` vs `k ≡ 3 [MOD 4]` with `k ≥ 7`).
-/

namespace OMA.R_Erdos436_erdos_436_parts_ii_R3

open Erdos436

/-- Cubic three-consecutive power-residue finiteness (`k = 3`). -/
def H1 : Prop :=
  runLimsup 3 3 < ⊤

/-- Odd exponents `k ≥ 5` with `k ≡ 1 [MOD 4]`. -/
def H2 : Prop :=
  ∀ k ≥ 5, k % 4 = 1 → runLimsup k 3 < ⊤

/-- Odd exponents `k ≥ 7` with `k ≡ 3 [MOD 4]`. -/
def H3 : Prop :=
  ∀ k ≥ 7, k % 4 = 3 → runLimsup k 3 < ⊤

theorem main : H1 → H2 → H3 → type_of% @Erdos436.erdos_436.parts.ii := by
  intro h1 h2 h3 k hk hodd
  by_cases hk3 : k = 3
  · subst hk3
    exact h1
  · rcases hodd with ⟨r, rfl⟩
    by_cases hr : r % 2 = 0
    · exact h2 (2 * r + 1) (by omega) (by omega)
    · exact h3 (2 * r + 1) (by omega) (by omega)

end OMA.R_Erdos436_erdos_436_parts_ii_R3
