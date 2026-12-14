import OMAStatements.S_arxiv_2603_29973
import Mathlib

/-!
# Three-Way Separation of Trinomial Ramanujan-Type Series (arxiv-2603.29973)

Separates the three conjectured trinomial `1/π` series identities with parameters `z = 76^2`,
`z = -85^2`, and `z = -202^2` into independent analytic summation subproblems.
-/

namespace OMA.R_arxiv_2603_29973_R3

open OMA.S_arxiv_2603_29973

/-- First Ramanujan-type trinomial series (`z = 76^2`). -/
def H1 : Prop :=
  HasSum (term 24 5 1 (-12) 8 (-3) ((76 : ℝ) ^ 2))
    (Real.sqrt (38 * (120 + 73 * Real.sqrt 3)) / (6 * Real.pi))

/-- Second Ramanujan-type trinomial series (`z = -85^2`). -/
def H2 : Prop :=
  HasSum (term 585 136 8 (-9) 7 (-9) (-((85 : ℝ) ^ 2)))
    (85 * Real.sqrt 255 / (6 * Real.pi))

/-- Third Ramanujan-type trinomial series (`z = -202^2`). -/
def H3 : Prop :=
  HasSum (term 16 3 19 (-20) 9 (-5) (-((202 : ℝ) ^ 2)))
    (43 * Real.sqrt 101 / (75 * Real.pi))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2603_29973.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_arxiv_2603_29973_R3
