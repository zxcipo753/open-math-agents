import FormalConjectures.Paper.BurningNumberConjecture

/-!
# Singleton Discharge and Tree vs. Cyclic-Graph Split for the Burning Number Conjecture (`R4`)

Unconditionally discharges `|V| = 1` via `burning_number_conjecture.variants.unique`, and splits
connected graphs with `2 ≤ |V|` into trees (`G.IsAcyclic`, `H1`) and cyclic connected graphs (`H2`).
-/

open BurningNumberConjecture

namespace OMA.R_BurningNumberConjecture_burning_number_conjecture_R4

/-- Tree burning number conjecture (`2 ≤ |V|`, `G.Connected`, `G.IsAcyclic`). -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    2 ≤ Fintype.card V → G.Connected → G.IsAcyclic →
    burningNumber G ≤ ⌈Real.sqrt (Fintype.card V)⌉₊

/-- Cyclic connected graph burning number conjecture (`2 ≤ |V|`, `G.Connected`, `¬ G.IsAcyclic`). -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    2 ≤ Fintype.card V → G.Connected → ¬ G.IsAcyclic →
    burningNumber G ≤ ⌈Real.sqrt (Fintype.card V)⌉₊

theorem main : H1 → H2 → type_of% @BurningNumberConjecture.burning_number_conjecture := by
  intro h1 h2 V _ G hc
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hc.nonempty
  by_cases hcard1 : Fintype.card V = 1
  · have : Unique V := Fintype.card_eq_one_iff_nonempty_unique.mp hcard1 |>.some
    rw [burning_number_conjecture.variants.unique G, hcard1]
    norm_num
  · by_cases hacyc : G.IsAcyclic
    · exact h1 G (by omega) hc hacyc
    · exact h2 G (by omega) hc hacyc

end OMA.R_BurningNumberConjecture_burning_number_conjecture_R4
