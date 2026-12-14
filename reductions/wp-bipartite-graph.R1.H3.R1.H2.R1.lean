import OMAReductions.R_wp_bipartite_graph_R1_H3_R1

/-!
# Edge-Density Split (`≤ 32` vs. `33 ≤`) for `wp-bipartite-graph.R1.H3.R1.H2`

Splits the balanced `8 × 8` Boolean bipartite word-representation leaf
`OMA.R_wp_bipartite_graph_R1_H3_R1.H2` at half the `64` entries:
- `H1`: sparse `8 × 8` matrices with at most `32` `true` entries;
- `H2`: dense `8 × 8` matrices with at least `33` `true` entries.
-/

namespace OMA.R_wp_bipartite_graph_R1_H3_R1_H2_R1

open OMA.S_wp_bipartite_graph

/-- Sparse `8 × 8` Boolean bipartite matrices (at most `32` edges). -/
def H1 : Prop :=
  ∀ M : Fin 8 → Fin 8 → Bool,
    ((Finset.univ : Finset (Fin 8 × Fin 8)).filter fun p => M p.1 p.2 = true).card ≤ 32 →
    ∃ w, IsRepresentedBy
      (SimpleGraph.fromRel fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ M i j = true) 4 w

/-- Dense `8 × 8` Boolean bipartite matrices (at least `33` edges). -/
def H2 : Prop :=
  ∀ M : Fin 8 → Fin 8 → Bool,
    33 ≤ ((Finset.univ : Finset (Fin 8 × Fin 8)).filter fun p => M p.1 p.2 = true).card →
    ∃ w, IsRepresentedBy
      (SimpleGraph.fromRel fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ M i j = true) 4 w

theorem main : H1 → H2 → OMA.R_wp_bipartite_graph_R1_H3_R1.H2 := by
  intro hsp hdn M
  by_cases hle :
      ((Finset.univ : Finset (Fin 8 × Fin 8)).filter fun p => M p.1 p.2 = true).card ≤ 32
  · exact hsp M hle
  · exact hdn M (by omega)

end OMA.R_wp_bipartite_graph_R1_H3_R1_H2_R1
