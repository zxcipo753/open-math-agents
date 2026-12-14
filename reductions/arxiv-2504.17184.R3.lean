import OMAStatements.S_arxiv_2504_17184
import Mathlib

/-!
# Three-Dimensional vs Higher-Dimensional Split of Stiff Configuration Nonexistence (arxiv-2504.17184)

Splits nonexistence of stiff `m`-configurations (`m ≥ 6`) in `ℝ^d` (`d ≥ 3`) into
dimension `d = 3` and higher dimensions `4 ≤ d`.
-/

namespace OMA.R_arxiv_2504_17184_R3

open OMA.S_arxiv_2504_17184

/-- Three-dimensional case `d = 3` (`m ≥ 6`). -/
def H1 : Prop :=
  ∀ m : ℕ, 6 ≤ m → ¬ ∃ X : Finset (EuclideanSpace ℝ (Fin 3)), IsStiff 3 m X

/-- Higher-dimensional cases `4 ≤ d` (`m ≥ 6`). -/
def H2 : Prop :=
  ∀ d m : ℕ, 4 ≤ d → 6 ≤ m → ¬ ∃ X : Finset (EuclideanSpace ℝ (Fin d)), IsStiff d m X

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2504_17184.main := by
  intro h1 h2 d m hd hm
  by_cases hd3 : d = 3
  · subst hd3; exact h1 m hm
  · exact h2 d m (by omega) hm

end OMA.R_arxiv_2504_17184_R3
