import OMAReductions.R_wp_bipartite_graph_R1_H3_R1

/-!
# Edge-Density Split (`≤ 18` vs. `19 ≤`) for `wp-bipartite-graph.R1.H3.R1.H1`

Splits the balanced `6 × 6` Boolean bipartite word-representation leaf
`OMA.R_wp_bipartite_graph_R1_H3_R1.H1` at half the `36` entries:
- `H1`: sparse `6 × 6` matrices with at most `18` `true` entries;
- `H2`: dense `6 × 6` matrices with at least `19` `true` entries.
-/

namespace OMA.R_wp_bipartite_graph_R1_H3_R1_H1_R1

open OMA.S_wp_bipartite_graph

/-- Sparse `6 × 6` Boolean bipartite matrices (at most `18` edges). -/
def H1 : Prop :=
  ∀ M : Fin 6 → Fin 6 → Bool,
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter fun p => M p.1 p.2 = true).card ≤ 18 →
    ∃ w, IsRepresentedBy
      (SimpleGraph.fromRel fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ M i j = true) 3 w

/-- Dense `6 × 6` Boolean bipartite matrices (at least `19` edges). -/
def H2 : Prop :=
  ∀ M : Fin 6 → Fin 6 → Bool,
    19 ≤ ((Finset.univ : Finset (Fin 6 × Fin 6)).filter fun p => M p.1 p.2 = true).card →
    ∃ w, IsRepresentedBy
      (SimpleGraph.fromRel fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ M i j = true) 3 w

theorem main : H1 → H2 → OMA.R_wp_bipartite_graph_R1_H3_R1.H1 := by
  intro hsp hdn M
  by_cases hle :
      ((Finset.univ : Finset (Fin 6 × Fin 6)).filter fun p => M p.1 p.2 = true).card ≤ 18
  · exact hsp M hle
  · exact hdn M (by omega)

end OMA.R_wp_bipartite_graph_R1_H3_R1_H1_R1
