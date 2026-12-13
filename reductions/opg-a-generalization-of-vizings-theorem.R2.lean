import OMAStatements.S_opg_a_generalization_of_vizings_theorem

/-!
# Unconditional `r ≤ 1` and Small-Edge-Count Cases and Graph vs. Hypergraph Split (`R2`)

Unconditionally proves the hypergraph Vizing conjecture in two regimes:
1. `r ≤ 1`: if `r = 0`, then `E = ∅`; if `r = 1`, no two distinct edges of size `d` can share
   `d - 1` vertices, so the constant coloring `0 : Fin (r + d - 1)` is valid.
2. `E.card ≤ r + d - 1`: an injection from `E` into `Fin (r + d - 1)` assigns distinct colors to
   all edges.

Splits the remaining `2 ≤ r` and `r + d ≤ E.card` regime into classical simple graphs (`d = 2`,
`H1`) and higher-uniformity hypergraphs (`3 ≤ d`, `H2`).
-/

namespace OMA.R_opg_a_generalization_of_vizings_theorem_R2

/-- Classical graph case (`d = 2`, `2 ≤ r`, `r + 2 ≤ E.card`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (r : ℕ) (E : Finset (Finset V)),
    2 ≤ r → r + 2 ≤ E.card → (∀ e ∈ E, e.card = 2) →
    (∀ T : Finset V, T.card = 1 → (E.filter fun e => T ⊆ e).card ≤ r) →
    ∃ c : Finset V → Fin (r + 1), ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → (e ∩ e').card = 1 →
      c e ≠ c e'

/-- Higher-uniformity hypergraph case (`3 ≤ d`, `2 ≤ r`, `r + d ≤ E.card`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (d r : ℕ) (E : Finset (Finset V)),
    3 ≤ d → 2 ≤ r → r + d ≤ E.card → (∀ e ∈ E, e.card = d) →
    (∀ T : Finset V, T.card = d - 1 → (E.filter fun e => T ⊆ e).card ≤ r) →
    ∃ c : Finset V → Fin (r + d - 1), ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → (e ∩ e').card = d - 1 →
      c e ≠ c e'

theorem main : H1 → H2 → type_of% @OMA.S_opg_a_generalization_of_vizings_theorem.main := by
  intro h1 h2 V _ _ d r E hd hunif hdeg
  have hpos : 0 < r + d - 1 := by omega
  by_cases hr1 : r ≤ 1
  · refine ⟨fun _ => ⟨0, hpos⟩, ?_⟩
    intro e he e' he' hne hinter
    have hsub : {e, e'} ⊆ E.filter (fun f => e ∩ e' ⊆ f) := by
      intro f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨he, Finset.inter_subset_left⟩
      · exact Finset.mem_filter.mpr ⟨he', Finset.inter_subset_right⟩
    have h2 : 2 ≤ (E.filter (fun f => e ∩ e' ⊆ f)).card := by
      have hpair : ({e, e'} : Finset (Finset V)).card = 2 := Finset.card_pair hne
      rw [← hpair]
      exact Finset.card_le_card hsub
    have hbound := hdeg (e ∩ e') hinter
    omega
  · by_cases hsmall : E.card ≤ r + d - 1
    · let emb : E ≃ Fin E.card := E.equivFin
      let c : Finset V → Fin (r + d - 1) := fun e =>
        if he : e ∈ E then Fin.castLE hsmall (emb ⟨e, he⟩) else ⟨0, hpos⟩
      refine ⟨c, ?_⟩
      intro e he e' he' hne _
      simp only [c, dif_pos he, dif_pos he']
      intro heq
      have h1' : emb ⟨e, he⟩ = emb ⟨e', he'⟩ := Fin.castLE_injective hsmall heq
      have h2' : (⟨e, he⟩ : {x // x ∈ E}) = ⟨e', he'⟩ := emb.injective h1'
      exact hne (congrArg Subtype.val h2')
    · have hr2 : 2 ≤ r := by omega
      have hcard : r + d ≤ E.card := by omega
      by_cases hd2 : d = 2
      · subst hd2
        exact h1 V r E hr2 hcard hunif hdeg
      · have hd3 : 3 ≤ d := by omega
        exact h2 V d r E hd3 hr2 hcard hunif hdeg

end OMA.R_opg_a_generalization_of_vizings_theorem_R2
