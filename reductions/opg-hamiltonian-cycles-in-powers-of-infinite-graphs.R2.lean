import OMAStatements.S_opg_hamiltonian_cycles_in_powers_of_infinite_graphs

/-!
# Finite vs. Countably Infinite Graph Decomposition for Powers of Graphs (`R2`)

Splits `OMA.S_opg_hamiltonian_cycles_in_powers_of_infinite_graphs.main` into three structural regimes:
- `H1`: Finite graphs (`Finite V`), covering both `G^3` (connected) and `G^2` (2-connected) in the
  end compactification (`graphEndTopology`).
- `H2`: Countably infinite connected graphs (`Infinite V`), `HasHamiltonCircle (graphPower G 3)`.
- `H3`: Countably infinite 2-connected graphs (`Infinite V`), `HasHamiltonCircle (graphPower G 2)`.
-/

namespace OMA.R_opg_hamiltonian_cycles_in_powers_of_infinite_graphs_R2

open OMA.S_opg_hamiltonian_cycles_in_powers_of_infinite_graphs

/-- Finite-graph regime (both cube of connected graphs and square of 2-connected graphs). -/
def H1 : Prop :=
  ∀ (V : Type) [Countable V] [LinearOrder V] [Finite V] (G : SimpleGraph V),
    Nonempty (Fin 3 ↪ V) →
    (G.Connected → HasHamiltonCircle (graphPower G 3)) ∧
    (IsTwoConnected G → HasHamiltonCircle (graphPower G 2))

/-- Countably infinite connected graphs: existence of a Hamilton circle in `G^3`. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [LinearOrder V] [Infinite V] (G : SimpleGraph V),
    G.Connected → HasHamiltonCircle (graphPower G 3)

/-- Countably infinite 2-connected graphs: existence of a Hamilton circle in `G^2`. -/
def H3 : Prop :=
  ∀ (V : Type) [Countable V] [LinearOrder V] [Infinite V] (G : SimpleGraph V),
    IsTwoConnected G → HasHamiltonCircle (graphPower G 2)

theorem main :
    H1 → H2 → H3 → type_of% @OMA.S_opg_hamiltonian_cycles_in_powers_of_infinite_graphs.main := by
  intro h1 h2 h3 V _ _ G h3v
  rcases finite_or_infinite V with hfin | hinf
  · exact @h1 V _ _ hfin G h3v
  · exact ⟨@h2 V _ _ hinf G, @h3 V _ _ hinf G⟩

end OMA.R_opg_hamiltonian_cycles_in_powers_of_infinite_graphs_R2
