import OMAStatements.S_mo_105613

/-!
# Reduce mo-105613 by separating the boundary order n = 5 and comparability structure for n ≥ 6

Splits acyclic digraph reconstruction on `n ≥ 5` vertices into the boundary case `n = 5` (`H1`),
acyclic tournaments (total orders) on `n ≥ 6` vertices (`H2`), and acyclic digraphs on `n ≥ 6`
vertices having at least one pair of non-adjacent distinct vertices (`H3`).
-/

namespace OMA.R_mo_105613_R3

open OMA.S_mo_105613

/-- Boundary case `n = 5` for acyclic digraph reconstruction. -/
def H1 : Prop :=
  ∀ A B : Fin 5 → Fin 5 → Prop,
    WellFounded A → Std.Irrefl B → HaveSameDeck A B → Isomorphic A B

/-- Acyclic digraphs on `n ≥ 6` vertices where every pair of distinct vertices is adjacent in `A`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ A B : Fin n → Fin n → Prop,
    (∀ u v : Fin n, u ≠ v → A u v ∨ A v u) →
    WellFounded A → Std.Irrefl B → HaveSameDeck A B → Isomorphic A B

/-- Acyclic digraphs on `n ≥ 6` vertices possessing a pair of distinct non-adjacent vertices in `A`. -/
def H3 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ A B : Fin n → Fin n → Prop,
    (∃ u v : Fin n, u ≠ v ∧ ¬ A u v ∧ ¬ A v u) →
    WellFounded A → Std.Irrefl B → HaveSameDeck A B → Isomorphic A B

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_105613.main := by
  intro h1 h2 h3 n hn A B hwf hirr hdeck
  by_cases hn5 : n = 5
  · subst hn5
    exact h1 A B hwf hirr hdeck
  · have hn6 : 6 ≤ n := by omega
    by_cases htot : ∀ u v : Fin n, u ≠ v → A u v ∨ A v u
    · exact h2 n hn6 A B htot hwf hirr hdeck
    · push Not at htot
      exact h3 n hn6 A B htot hwf hirr hdeck

end OMA.R_mo_105613_R3
