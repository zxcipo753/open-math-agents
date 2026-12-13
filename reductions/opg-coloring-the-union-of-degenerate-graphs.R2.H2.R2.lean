import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R2

/-!
# 4-Degeneracy Discharge and Subcubic-Forest Split for Unions of Degenerate Graphs (`R2.H2`)

Unconditionally proves that every `4`-degenerate finite simple graph is `5`-colorable by strong
induction on vertex subsets, discharging all `(G₁, G₂)` whose union `G₁ ⊔ G₂` is `4`-degenerate
(which includes all graphs on `≤ 5` vertices and all unions with `Δ ≤ 4`). For the remaining
non-`4`-degenerate unions, we derive `6 ≤ Fintype.card V` and split on the maximum degree of the
forest `G₁`:
- `H1`: subcubic forests (`Δ(G₁) ≤ 3`, hence exact max degree `3`);
- `H2`: forests with a vertex of degree at least `4`.
-/

namespace OMA.R_opg_coloring_the_union_of_degenerate_graphs_R2_H2_R2

open Classical
open OMA.S_opg_coloring_the_union_of_degenerate_graphs

private lemma colorable_five_of_four_degenerate {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : IsDegenerate G 4) :
    G.Colorable 5 := by
  have haux : ∀ n : ℕ, ∀ S : Finset V, S.card = n →
      ∃ c : V → Fin 5, ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → c u ≠ c w := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hScard
      by_cases hne : S.Nonempty
      · obtain ⟨v, hvS, hvdeg⟩ := hdeg S hne
        let S' : Finset V := S.erase v
        have hS'card : S'.card < n := by
          rw [← hScard]
          exact Finset.card_erase_lt_of_mem hvS
        obtain ⟨c, hc⟩ := ih S'.card hS'card S' rfl
        let used : Finset (Fin 5) := (S'.filter (fun w => G.Adj v w)).image c
        have hused_le : used.card ≤ 4 := by
          have hsub : S'.filter (fun w => G.Adj v w) ⊆ S.filter (fun w => G.Adj v w) :=
            Finset.filter_subset_filter _ (Finset.erase_subset v S)
          exact le_trans Finset.card_image_le (le_trans (Finset.card_le_card hsub) hvdeg)
        have hex_col : ∃ col : Fin 5, col ∉ used := by
          by_contra hall
          push Not at hall
          have hsub : (Finset.univ : Finset (Fin 5)) ⊆ used := fun col _ => hall col
          have hle := Finset.card_le_card hsub
          rw [Finset.card_univ, Fintype.card_fin] at hle
          omega
        obtain ⟨col, hcol⟩ := hex_col
        refine ⟨fun w => if w = v then col else c w, fun u hu w hw hadj => ?_⟩
        dsimp only
        by_cases huv : u = v
        · subst huv
          have hwu : w ≠ u := hadj.ne.symm
          rw [if_pos rfl, if_neg hwu]
          intro heq
          apply hcol
          exact Finset.mem_image.mpr
            ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwu, hw⟩, hadj⟩, heq.symm⟩
        · by_cases hwv : w = v
          · subst hwv
            rw [if_neg huv, if_pos rfl]
            intro heq
            apply hcol
            exact Finset.mem_image.mpr
              ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huv, hu⟩, hadj.symm⟩, heq⟩
          · rw [if_neg huv, if_neg hwv]
            exact hc u (Finset.mem_erase.mpr ⟨huv, hu⟩) w (Finset.mem_erase.mpr ⟨hwv, hw⟩) hadj
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨fun _ => 0, by simp [hne]⟩
  obtain ⟨c, hc⟩ := haux (Finset.univ : Finset V).card Finset.univ rfl
  exact ⟨SimpleGraph.Coloring.mk c (fun {u w} hadj => hc u (Finset.mem_univ u) w (Finset.mem_univ w) hadj)⟩

private lemma six_le_card_of_not_four_degenerate {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hndeg : ¬ IsDegenerate G 4) :
    6 ≤ Fintype.card V := by
  unfold IsDegenerate at hndeg
  push Not at hndeg
  obtain ⟨S, hSne, hS⟩ := hndeg
  obtain ⟨v, hvS⟩ := hSne
  have h5 := hS v hvS
  have hv_not : v ∉ S.filter (fun w => G.Adj v w) := by
    simp
  have hsub : insert v (S.filter (fun w => G.Adj v w)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hv_not, Finset.card_univ] at hle
  omega

/-- Non-`4`-degenerate unions with subcubic forest `G₁` (`Δ(G₁) = 3`) and `6 ≤ |V|`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
    6 ≤ Fintype.card V →
    IsDegenerate G₁ 1 → IsDegenerate G₂ 2 → ¬ IsDegenerate (G₁ ⊔ G₂) 4 →
    (∃ v, 3 ≤ (Finset.univ.filter (fun w => G₁.Adj v w)).card) →
    (∀ v, (Finset.univ.filter (fun w => G₁.Adj v w)).card ≤ 3) →
    (G₁ ⊔ G₂).Colorable 5

/-- Non-`4`-degenerate unions where the forest `G₁` has a vertex of degree at least `4` and `6 ≤ |V|`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
    6 ≤ Fintype.card V →
    IsDegenerate G₁ 1 → IsDegenerate G₂ 2 → ¬ IsDegenerate (G₁ ⊔ G₂) 4 →
    (∃ v, 4 ≤ (Finset.univ.filter (fun w => G₁.Adj v w)).card) →
    (G₁ ⊔ G₂).Colorable 5

theorem main : H1 → H2 → OMA.R_opg_coloring_the_union_of_degenerate_graphs_R2.H2 := by
  intro h1 h2 V _ _ G₁ G₂ _ _ hd1 hd2 hdeg3
  by_cases hd4 : IsDegenerate (G₁ ⊔ G₂) 4
  · exact colorable_five_of_four_degenerate (G₁ ⊔ G₂) hd4
  · have hn6 : 6 ≤ Fintype.card V := six_le_card_of_not_four_degenerate (G₁ ⊔ G₂) hd4
    by_cases hle3 : ∀ v, (Finset.univ.filter (fun w => G₁.Adj v w)).card ≤ 3
    · exact h1 V G₁ G₂ hn6 hd1 hd2 hd4 hdeg3 hle3
    · push Not at hle3
      obtain ⟨v, hv⟩ := hle3
      exact h2 V G₁ G₂ hn6 hd1 hd2 hd4 ⟨v, hv⟩

end OMA.R_opg_coloring_the_union_of_degenerate_graphs_R2_H2_R2
