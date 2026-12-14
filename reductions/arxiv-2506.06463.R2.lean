import OMAStatements.S_arxiv_2506_06463
import Mathlib

/-!
# Dimension-2 vs Higher-Dimension Split of Exceptional Count Asymptotics (arxiv-2506.06463)

Splits the two-sided `Θ(scale n T)` bound on `exceptionalCount n T` for `n ≥ 2` into
the base case `n = 2` and higher dimensions `3 ≤ n`.
-/

namespace OMA.R_arxiv_2506_06463_R2

open OMA.S_arxiv_2506_06463

/-- Base dimension `n = 2`. -/
def H1 : Prop :=
  ∃ c C T₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < T₀ ∧
    ∀ T : ℝ, T₀ ≤ T →
      c * scale 2 T ≤ (exceptionalCount 2 T : ℝ) ∧
      (exceptionalCount 2 T : ℝ) ≤ C * scale 2 T

/-- Higher dimensions `3 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∃ c C T₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        c * scale n T ≤ (exceptionalCount n T : ℝ) ∧
        (exceptionalCount n T : ℝ) ≤ C * scale n T

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2506_06463.main := by
  intro h1 h2 n hn
  by_cases hn2 : n = 2
  · subst hn2; exact h1
  · exact h2 n (by omega)

end OMA.R_arxiv_2506_06463_R2
