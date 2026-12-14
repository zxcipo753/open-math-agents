import OMAStatements.S_arxiv_1908_04125
import Mathlib

/-!
# Solvable vs Non-Solvable Finite-Group Split of Minimal Logarithmic Signatures (arxiv-1908.04125)

Splits existence of a minimal-length logarithmic signature for every finite group `G` into
finite solvable groups (`Group.IsSolvable G`) and finite non-solvable groups (`¬ Group.IsSolvable G`).
-/

namespace OMA.R_arxiv_1908_04125_R3

open OMA.S_arxiv_1908_04125

/-- Minimal logarithmic signatures for finite solvable groups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G →
    ∃ α : List (Finset G), IsLogSignature α ∧
      (α.map Finset.card).sum = (Nat.card G).factorization.sum (fun p β => β * p)

/-- Minimal logarithmic signatures for finite non-solvable groups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ Group.IsSolvable G →
    ∃ α : List (Finset G), IsLogSignature α ∧
      (α.map Finset.card).sum = (Nat.card G).factorization.sum (fun p β => β * p)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1908_04125.main := by
  intro h1 h2 G _ _
  by_cases hsol : Group.IsSolvable G
  · exact h1 G hsol
  · exact h2 G hsol

end OMA.R_arxiv_1908_04125_R3
