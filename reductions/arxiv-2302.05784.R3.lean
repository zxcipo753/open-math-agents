import OMAStatements.S_arxiv_2302_05784
import Mathlib

/-!
# Solvable vs Non-Solvable Split of Even-Order Group Edge-Count Minimum (arxiv-2302.05784)

Splits the cyclic-group edge-count minimality `edgeCount (ZMod |G|) ≤ edgeCount G` for
even-order finite groups into solvable groups and non-solvable groups.
-/

namespace OMA.R_arxiv_2302_05784_R3

open OMA.S_arxiv_2302_05784

/-- Finite solvable groups of even order. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G → Even (Nat.card G) →
    edgeCount (Multiplicative (ZMod (Nat.card G))) ≤ edgeCount G

/-- Finite non-solvable groups of even order. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ Group.IsSolvable G → Even (Nat.card G) →
    edgeCount (Multiplicative (ZMod (Nat.card G))) ≤ edgeCount G

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2302_05784.main := by
  intro h1 h2 G _ _ hev
  by_cases hsol : Group.IsSolvable G
  · exact h1 G hsol hev
  · exact h2 G hsol hev

end OMA.R_arxiv_2302_05784_R3
