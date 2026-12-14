import FormalConjectures.Paper.CardinalityLindelof

/-!
# Regular-to-Normal Reduction for Arhangel'skii's Lindelöf Cardinality Problem

Reduces the existence of a Tychonoff (`T35Space`) Lindelöf space with `G_δ`-singletons of
cardinality `> 𝔠` into:
- `H1`: existence of a regular `T1` (`T3Space`) Lindelöf space with `G_δ`-singletons of
  cardinality `> 𝔠`,
- `H2`: Morita's regularity-plus-Lindelöf normality theorem (every `T3Space` Lindelöf space
  is `NormalSpace`).

In `main`, `T1Space` + `NormalSpace` yields `T4Space` and hence `T35Space` via Urysohn's lemma.
-/

open Cardinal CardinalityLindelof

namespace OMA.R_CardinalityLindelof_HasG_Singletons_lindelof_card_R1

/-- Existence of a regular `T1` (`T3Space`) Lindelöf space with `G_δ`-singletons of cardinality
strictly greater than the continuum. -/
def H1 : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    T3Space X ∧ HasGδSingletons X ∧ LindelofSpace X ∧ 𝔠 < #X

/-- Every regular `T1` (`T3Space`) Lindelöf topological space is normal. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X], T3Space X → LindelofSpace X → NormalSpace X

theorem main : H1 → H2 → type_of% @CardinalityLindelof.HasGδSingletons.lindelof_card := by
  rintro ⟨X, tX, hT3, hGδ, hLind, hCard⟩ h2
  let _ : TopologicalSpace X := tX
  have _ : T3Space X := hT3
  have _ : NormalSpace X := h2 X hT3 hLind
  have _ : T4Space X := T4Space.mk
  exact ⟨X, tX, inferInstance, hGδ, hLind, hCard⟩

end OMA.R_CardinalityLindelof_HasG_Singletons_lindelof_card_R1
