import OMAStatements.S_arxiv_2405_01166
import Mathlib

/-!
# Unit-Third-Path vs General-Theta Split of e-Positivity (arxiv-2405.01166)

Splits `e`-positivity of theta graphs `theta a b c` (`a ≥ b ≥ c ≥ 1`, `b ≥ 2`) into
the boundary family `c = 1` (`theta a b 1`) and the general interior family `2 ≤ c`.
-/

namespace OMA.R_arxiv_2405_01166_R2

open OMA.S_arxiv_2405_01166

/-- Boundary family `c = 1` (`theta a b 1` with `2 ≤ b ≤ a`). -/
def H1 : Prop :=
  ∀ a b : ℕ, b ≤ a → 2 ≤ b → EPositive (theta a b 1)

/-- General family `2 ≤ c ≤ b ≤ a`. -/
def H2 : Prop :=
  ∀ a b c : ℕ, b ≤ a → c ≤ b → 2 ≤ c → EPositive (theta a b c)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2405_01166.main := by
  intro h1 h2 a b c hba hcb hb hc
  by_cases hc1 : c = 1
  · subst hc1
    exact h1 a b hba hb
  · exact h2 a b c hba hcb (by omega)

end OMA.R_arxiv_2405_01166_R2
