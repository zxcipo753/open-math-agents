import OMAStatements.S_arxiv_2609_28509
import Mathlib

/-!
# Real-Axis vs Off-Real Split of Mod-62 Nahm / Rogers-Ramanujan Identity (arxiv-2609.28509)

Splits the mod-62 Nahm-sum Rogers-Ramanujan identity on the open unit disk `‖q‖ < 1`
into real parameters (`q.im = 0`) and genuinely complex parameters (`q.im ≠ 0`).
-/

namespace OMA.R_arxiv_2609_28509_R2

open OMA.S_arxiv_2609_28509

/-- Identity on the real interval `(-1, 1)` (`q.im = 0`, `‖q‖ < 1`). -/
def H1 : Prop :=
  ∀ q : ℂ, ‖q‖ < 1 → q.im = 0 →
    nahm q 0 0 + q ^ 2 * nahm q 5 31 + q ^ 8 * nahm q 9 62 +
      q ^ 9 * nahm q 11 62 =
    rogersRamanujan q 1 * rogersRamanujan (q ^ 31) 0 -
      q ^ 6 * rogersRamanujan q 0 * rogersRamanujan (q ^ 31) 1

/-- Identity on off-real points of the open unit disk (`q.im ≠ 0`, `‖q‖ < 1`). -/
def H2 : Prop :=
  ∀ q : ℂ, ‖q‖ < 1 → q.im ≠ 0 →
    nahm q 0 0 + q ^ 2 * nahm q 5 31 + q ^ 8 * nahm q 9 62 +
      q ^ 9 * nahm q 11 62 =
    rogersRamanujan q 1 * rogersRamanujan (q ^ 31) 0 -
      q ^ 6 * rogersRamanujan q 0 * rogersRamanujan (q ^ 31) 1

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_28509.main := by
  intro h1 h2 q hq
  by_cases him : q.im = 0
  · exact h1 q hq him
  · exact h2 q hq him

end OMA.R_arxiv_2609_28509_R2
