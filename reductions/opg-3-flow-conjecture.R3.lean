import OMAStatements.S_opg_3_flow_conjecture

/-!
# 5-Edge-Connected vs. 4-Edge-Cut Split for Tutte's 3-Flow Conjecture

Splits 4-edge-connected finite multigraphs into:
1. `H1`: 5-edge-connected multigraphs (`EdgeConnected tail head 5`, Kochol's reduction regime).
2. `H2`: 4-edge-connected multigraphs that are not 5-edge-connected (admitting a 4-edge cut).
-/

namespace OMA.R_opg_3_flow_conjecture_R3

open OMA.S_opg_3_flow_conjecture

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    EdgeConnected tail head 5 → ∃ f : E → ℤ, IsNowhereZeroFlow tail head 3 f

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    EdgeConnected tail head 4 → ¬ EdgeConnected tail head 5 →
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 3 f

theorem main : H1 → H2 → type_of% @OMA.S_opg_3_flow_conjecture.main := by
  intro h1 h2 V E _ _ _ tail head h4
  by_cases h5 : EdgeConnected tail head 5
  · exact h1 V E tail head h5
  · exact h2 V E tail head h4 h5

end OMA.R_opg_3_flow_conjecture_R3
