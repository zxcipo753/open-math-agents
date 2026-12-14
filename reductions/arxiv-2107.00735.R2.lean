import OMAStatements.S_arxiv_2107_00735

/-!
Reduction R1 for `arxiv-2107.00735`.

Splits the derived-length vs codegree-count conjecture for finite solvable groups by group-order
parity:
* `H1`: even-order finite solvable groups;
* `H2`: odd-order finite solvable groups.
-/

namespace OMA.R_arxiv_2107_00735_R2

open OMA.S_arxiv_2107_00735

/-- Derived-length bound `dl G ≤ |(codegrees G)|` for even-order finite solvable groups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Even (Nat.card G) → (∃ n : ℕ, derivedSeries G n = ⊥) →
    dl G ≤ (codegrees G).ncard

/-- Derived-length bound `dl G ≤ |(codegrees G)|` for odd-order finite solvable groups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → (∃ n : ℕ, derivedSeries G n = ⊥) →
    dl G ≤ (codegrees G).ncard

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2107_00735.main := by
  intro h1 h2 G _ _ hsolv
  rcases Nat.even_or_odd (Nat.card G) with hev | hodd
  · exact h1 G hev hsolv
  · exact h2 G hodd hsolv

end OMA.R_arxiv_2107_00735_R2
