import OMAStatements.S_erdos_993
import Mathlib

namespace OMA.R_erdos_993_R1

open OMA.S_erdos_993

/-- Connected tree case (Alavi–Malde–Schwenk–Erdős conjecture): the independent-set sequence
of every finite tree is unimodal. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.IsTree → ∃ m : ℕ,
      (∀ k : ℕ, k < m → independentCount G k ≤ independentCount G (k + 1)) ∧
      (∀ k : ℕ, m ≤ k → independentCount G (k + 1) ≤ independentCount G k)

/-- Disconnected forest case: the independent-set sequence of every disconnected finite forest
is unimodal. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.IsAcyclic → ¬ G.Connected → ∃ m : ℕ,
      (∀ k : ℕ, k < m → independentCount G k ≤ independentCount G (k + 1)) ∧
      (∀ k : ℕ, m ≤ k → independentCount G (k + 1) ≤ independentCount G k)

theorem main : H1 → H2 → type_of% @OMA.S_erdos_993.main := by
  intro h1 h2 V _ _ G hacyc
  by_cases hconn : G.Connected
  · exact h1 G ⟨hconn, hacyc⟩
  · exact h2 G hacyc hconn

end OMA.R_erdos_993_R1
