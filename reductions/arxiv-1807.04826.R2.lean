import OMAStatements.S_arxiv_1807_04826
import Mathlib

/-!
# Base Case r = 3 and Parity Split of Grid-Segment Transversal Bound (arxiv-1807.04826)

Separates the base case `r = 3` (simplifying `tau E ≤ 2 * nu E`) from higher even (`r ≥ 4`)
and odd (`r ≥ 5`) segment lengths.
-/

namespace OMA.R_arxiv_1807_04826_R2

open OMA.S_arxiv_1807_04826

/-- Base case `r = 3`: `tau E ≤ 2 * nu E`. -/
def H1 : Prop :=
  ∀ E : Finset (Finset (ℤ × ℤ)), (∀ e ∈ E, IsSeg 3 e) → tau E ≤ 2 * nu E

/-- Even segment lengths `r ≥ 4`. -/
def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → Even r → ∀ E : Finset (Finset (ℤ × ℤ)),
    (∀ e ∈ E, IsSeg r e) → tau E ≤ (r - 1) * nu E

/-- Odd segment lengths `r ≥ 5`. -/
def H3 : Prop :=
  ∀ r : ℕ, 5 ≤ r → Odd r → ∀ E : Finset (Finset (ℤ × ℤ)),
    (∀ e ∈ E, IsSeg r e) → tau E ≤ (r - 1) * nu E

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1807_04826.main := by
  intro h1 h2 h3 r hr E hE
  by_cases hr3 : r = 3
  · subst hr3
    exact h1 E hE
  · rcases Nat.even_or_odd r with hev | hodd
    · exact h2 r (by omega) hev E hE
    · exact h3 r (by obtain ⟨m, hm⟩ := hodd; omega) hodd E hE

end OMA.R_arxiv_1807_04826_R2
