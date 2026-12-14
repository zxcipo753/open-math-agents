import OMAStatements.S_arxiv_2205_09237
import Mathlib

/-!
# Inductive Single-Step Homotopy Equivalence Reduction (arxiv-2205.09237)

Reduces homotopy equivalence between `Realization G` and every iterated clique graph
`Realization (iterateClique G n)` (`n ≥ 1`) for eventually Helly finite graphs to:
the base step `G ≃ iterateClique G 1` and the inductive one-step equivalence
`iterateClique G k ≃ iterateClique G (k + 1)` via transitivity of homotopy equivalence.
-/

namespace OMA.R_arxiv_2205_09237_R2

open OMA.S_arxiv_2205_09237

/-- Base case `n = 1`: an eventually Helly finite graph is homotopy equivalent to its clique graph. -/
def H1 : Prop :=
  ∀ (G : Graph), Finite G.Vertex →
    (∃ m : ℕ, 1 ≤ m ∧ IsHelly (iterateClique G m)) →
      Nonempty (ContinuousMap.HomotopyEquiv (Realization G) (Realization (iterateClique G 1)))

/-- Inductive step: consecutive iterates of an eventually Helly finite graph are homotopy equivalent. -/
def H2 : Prop :=
  ∀ (G : Graph), Finite G.Vertex →
    (∃ m : ℕ, 1 ≤ m ∧ IsHelly (iterateClique G m)) →
    ∀ k : ℕ, 1 ≤ k →
      Nonempty (ContinuousMap.HomotopyEquiv
        (Realization (iterateClique G k))
        (Realization (iterateClique G (k + 1))))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2205_09237.main := by
  intro h1 h2 G hfin hhelly n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      exact h1 G hfin hhelly
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rcases ih hk1 with ⟨e1⟩
      rcases h2 G hfin hhelly k hk1 with ⟨e2⟩
      exact ⟨e1.trans e2⟩

end OMA.R_arxiv_2205_09237_R2
