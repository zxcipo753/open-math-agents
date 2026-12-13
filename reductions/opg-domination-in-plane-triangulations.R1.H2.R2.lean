import OMAReductions.R_opg_domination_in_plane_triangulations_R1

/-!
# Order Lower Bound (`8 ≤ |V|`), `γ(G) ≤ 2` Discharge, and Minimum-Degree Split (`δ ≤ 3` vs. `δ ≥ 4`) for Domination in Plane Triangulations (`R1.H2`)

Unconditionally establishes two structural reductions for
`opg-domination-in-plane-triangulations.R1.H2` (plane triangulations having a vertex of degree at
least `7`):
1. Any finite graph with a vertex of degree at least `7` has at least `8` vertices
   (`8 ≤ Fintype.card V`).
2. Consequently, every such triangulation admitting a dominating set of size at most `2`
   (`∃ u v : V, IsDominatingSet G {u, v}`) automatically satisfies `4 * S.card ≤ 8 ≤ Fintype.card V`
   and is discharged directly.
3. Splits the remaining triangulations (`8 ≤ |V|`, `Δ ≥ 7`, `γ(G) ≥ 3`) by minimum degree:
   - `H1`: triangulations containing a vertex of degree at most `3` (`∃ v, (G.neighborSet v).ncard ≤ 3`);
   - `H2`: triangulations of minimum degree at least `4` (`∀ v, 4 ≤ (G.neighborSet v).ncard`).
-/

open scoped Classical
open OMA.S_opg_domination_in_plane_triangulations

namespace OMA.R_opg_domination_in_plane_triangulations_R1_H2_R2

private lemma eight_le_card_of_deg_ge_seven {V : Type} [Fintype V] {G : SimpleGraph V}
    (hdeg : ∃ v, 7 ≤ (G.neighborSet v).ncard) : 8 ≤ Fintype.card V := by
  obtain ⟨v, hv⟩ := hdeg
  have hv_not : v ∉ G.neighborSet v := by simp [SimpleGraph.mem_neighborSet]
  have hins : (insert v (G.neighborSet v)).ncard = (G.neighborSet v).ncard + 1 :=
    Set.ncard_insert_of_notMem hv_not (Set.toFinite _)
  have hle : (insert v (G.neighborSet v)).ncard ≤ (Set.univ : Set V).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hle
  omega

/-- Large plane triangulations with `Δ ≥ 7`, `γ(G) ≥ 3`, and a vertex of degree at most `3`. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    N ≤ Fintype.card V → 8 ≤ Fintype.card V → IsTriangulation G →
    (∃ v, 7 ≤ (G.neighborSet v).ncard) →
    (∀ u v : V, ¬ IsDominatingSet G ({u, v} : Finset V)) →
    (∃ v, (G.neighborSet v).ncard ≤ 3) →
      ∃ S : Finset V, IsDominatingSet G S ∧ 4 * S.card ≤ Fintype.card V

/-- Large plane triangulations with `Δ ≥ 7`, `γ(G) ≥ 3`, and minimum degree at least `4`. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    N ≤ Fintype.card V → 8 ≤ Fintype.card V → IsTriangulation G →
    (∃ v, 7 ≤ (G.neighborSet v).ncard) →
    (∀ u v : V, ¬ IsDominatingSet G ({u, v} : Finset V)) →
    (∀ v, 4 ≤ (G.neighborSet v).ncard) →
      ∃ S : Finset V, IsDominatingSet G S ∧ 4 * S.card ≤ Fintype.card V

theorem main :
    H1 → H2 → OMA.R_opg_domination_in_plane_triangulations_R1.H2 := by
  classical
  rintro ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
  refine ⟨max N₁ N₂, fun V _ G hN hT hdeg => ?_⟩
  have h8 : 8 ≤ Fintype.card V := eight_le_card_of_deg_ge_seven hdeg
  by_cases hdom2 : ∃ u v : V, IsDominatingSet G ({u, v} : Finset V)
  · obtain ⟨u, v, huv⟩ := hdom2
    refine ⟨{u, v}, huv, ?_⟩
    have hcard : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  · push Not at hdom2
    by_cases hmin : ∀ v, 4 ≤ (G.neighborSet v).ncard
    · exact h₂ V G (le_trans (le_max_right _ _) hN) h8 hT hdeg hdom2 hmin
    · push Not at hmin
      obtain ⟨v, hv⟩ := hmin
      exact h₁ V G (le_trans (le_max_left _ _) hN) h8 hT hdeg hdom2 ⟨v, by omega⟩

end OMA.R_opg_domination_in_plane_triangulations_R1_H2_R2
