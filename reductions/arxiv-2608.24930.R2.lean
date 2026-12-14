import OMAStatements.S_arxiv_2608_24930
import Mathlib

/-!
# Short-Window vs Long-Window Split of Window-Sum Limit (arxiv-2608.24930)

Splits `Tendsto (windowSum C) atTop (nhds (4 * C))` for `C > 0` into short windows
`0 < C ≤ 1` and long windows `1 < C`.
-/

namespace OMA.R_arxiv_2608_24930_R2

open Filter OMA.S_arxiv_2608_24930

/-- Short windows `0 < C ≤ 1`. -/
def H1 : Prop :=
  ∀ C : ℝ, 0 < C → C ≤ 1 → Tendsto (windowSum C) atTop (nhds (4 * C))

/-- Long windows `1 < C`. -/
def H2 : Prop :=
  ∀ C : ℝ, 1 < C → Tendsto (windowSum C) atTop (nhds (4 * C))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2608_24930.main := by
  intro h1 h2 C hC
  rcases le_or_gt C 1 with hle | hgt
  · exact h1 C hC hle
  · exact h2 C hgt

end OMA.R_arxiv_2608_24930_R2
