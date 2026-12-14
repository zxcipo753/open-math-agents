import OMAStatements.S_arxiv_2303_05723
import Mathlib

/-!
# Small-Order and Parity Regime Split for 3-Admissibility of Split Graphs (arxiv-2303.05723)

Partitions finite connected split graphs into small graphs (`|V| ≤ 4`), larger even-order
graphs (`5 ≤ |V|`, even), and larger odd-order graphs (`5 ≤ |V|`, odd).
-/

namespace OMA.R_arxiv_2303_05723_R1

open OMA.S_arxiv_2303_05723

/-- Small connected split graphs (`Fintype.card V ≤ 4`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Fintype.card V ≤ 4 → G.Connected → IsSplit G → IsAdmissible G 3

/-- Larger even-order connected split graphs (`5 ≤ Fintype.card V`, even). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    5 ≤ Fintype.card V → Even (Fintype.card V) → G.Connected → IsSplit G → IsAdmissible G 3

/-- Larger odd-order connected split graphs (`5 ≤ Fintype.card V`, odd). -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    5 ≤ Fintype.card V → Odd (Fintype.card V) → G.Connected → IsSplit G → IsAdmissible G 3

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2303_05723.main := by
  intro h1 h2 h3 V _ G hconn hsplit
  by_cases h4 : Fintype.card V ≤ 4
  · exact h1 V G h4 hconn hsplit
  · rcases Nat.even_or_odd (Fintype.card V) with he | ho
    · exact h2 V G (by omega) he hconn hsplit
    · exact h3 V G (by omega) ho hconn hsplit

end OMA.R_arxiv_2303_05723_R1
