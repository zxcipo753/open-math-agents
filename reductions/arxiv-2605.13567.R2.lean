import OMAStatements.S_arxiv_2605_13567
import Mathlib

/-!
# Three-Regime Split for the 4/9 Hypergraph Jump Conjecture (arxiv-2605.13567)

Separates the non-jump barrier at `4/9` (`H1`), the classical low-density jump regime
`0 ≤ α < 2/9` (`H2`), and the upper interval `2/9 ≤ α < 4/9` (`H3`).
-/

namespace OMA.R_arxiv_2605_13567_R2

open OMA.S_arxiv_2605_13567

/-- Non-jump barrier at `α = 4/9`. -/
def H1 : Prop :=
  ¬ IsJump (4 / 9)

/-- Low-density jump regime `0 ≤ α < 2/9`. -/
def H2 : Prop :=
  ∀ α : ℝ, 0 ≤ α → α < 2 / 9 → IsJump α

/-- Upper sub-threshold jump regime `2/9 ≤ α < 4/9`. -/
def H3 : Prop :=
  ∀ α : ℝ, 2 / 9 ≤ α → α < 4 / 9 → IsJump α

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2605_13567.main := by
  intro h1 h2 h3
  refine ⟨h1, fun α h0 hlt => ?_⟩
  rcases lt_or_ge α (2 / 9) with hlo | hhi
  · exact h2 α h0 hlo
  · exact h3 α hhi hlt

end OMA.R_arxiv_2605_13567_R2
