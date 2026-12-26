import OMAStatements.S_opg_acyclic_edge_coloring

/-!
# Bounded-Degree (`Δ ≤ 6`) vs. Higher-Degree (`7 ≤ Δ`) Split for Acyclic Edge Colouring

Splits the acyclic edge-colouring conjecture (`a'(G) ≤ Δ + 2`) by maximum degree:
1. `H1`: Graphs with maximum degree at most `6`.
2. `H2`: Graphs with maximum degree at least `7`.
-/

namespace OMA.R_opg_acyclic_edge_coloring_R2

open OMA.S_opg_acyclic_edge_coloring

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ 6 →
    ∃ c : Sym2 V → Fin (G.maxDegree + 2),
      (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    7 ≤ G.maxDegree →
    ∃ c : Sym2 V → Fin (G.maxDegree + 2),
      (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card

theorem main : H1 → H2 → type_of% @OMA.S_opg_acyclic_edge_coloring.main := by
  intro h1 h2 V _ G _
  by_cases hdeg : G.maxDegree ≤ 6
  · exact h1 V G hdeg
  · exact h2 V G (by omega)

end OMA.R_opg_acyclic_edge_coloring_R2
