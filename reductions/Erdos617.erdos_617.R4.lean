import FormalConjectures.ErdosProblems.«617»


/-!
Reduction R4 for `Erdos617.erdos_617`.
-/

namespace OMA.R_Erdos617_erdos_617_R4

open Erdos617

def H1 : Prop :=
  ∀ (r : ℕ), r ≥ 3 → r % 2 = 0 → ∀ {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V = r ^ 2 + 1 → ∀ coloring : Sym2 V → Fin r,
    ∃ (S : Finset V) (k : Fin r),
      S.card = r + 1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k

def H2 : Prop :=
  ∀ (r : ℕ), r ≥ 3 → r % 2 = 1 → ∀ {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V = r ^ 2 + 1 → ∀ coloring : Sym2 V → Fin r,
    ∃ (S : Finset V) (k : Fin r),
      S.card = r + 1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k

theorem main : H1 → H2 → type_of% @Erdos617.erdos_617 := by
  intro hev hodd r hr V _ _ hV coloring
  by_cases hp : r % 2 = 0
  · exact hev r hr hp hV coloring
  · exact hodd r hr (by omega) hV coloring

end OMA.R_Erdos617_erdos_617_R4
