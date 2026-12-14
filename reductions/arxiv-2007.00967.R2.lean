import OMAStatements.S_arxiv_2007_00967
import Mathlib

/-!
# Solvable vs Non-Solvable Split of Sylow p-Element Lower Bound (arxiv-2007.00967)

Splits the Sylow `p`-element ratio lower bound into finite solvable groups (`Group.IsSolvable G`)
and finite non-solvable groups (`¬ Group.IsSolvable G`).
-/

namespace OMA.R_arxiv_2007_00967_R2

open OMA.S_arxiv_2007_00967

/-- Sylow `p`-element lower bound for finite solvable groups. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G →
    (numPElements p G : ℝ) / (sylowOrder p G : ℝ) ≥
      (Nat.card (Sylow p G) : ℝ) ^ (1 - 1 / (p : ℝ))

/-- Sylow `p`-element lower bound for finite non-solvable groups. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Finite G], ¬ Group.IsSolvable G →
    (numPElements p G : ℝ) / (sylowOrder p G : ℝ) ≥
      (Nat.card (Sylow p G) : ℝ) ^ (1 - 1 / (p : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2007_00967.main := by
  intro h1 h2 p hp G _ _
  by_cases hsol : Group.IsSolvable G
  · exact h1 p hp G hsol
  · exact h2 p hp G hsol

end OMA.R_arxiv_2007_00967_R2
