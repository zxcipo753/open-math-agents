import OMAStatements.S_arxiv_2106_08674
import Mathlib

/-!
# Two-Sided Asymptotic Bound Decomposition for Slab Critical Probability (arxiv-2106.08674)

Splits convergence `criticalProbability (slab n) → 4 - 2√3` into the asymptotic lower
bound (`H1`) and asymptotic upper bound (`H2`), assembling convergence via `Metric.tendsto_atTop`.
-/

namespace OMA.R_arxiv_2106_08674_R2

open Filter OMA.S_arxiv_2106_08674
open scoped Topology

/-- Asymptotic lower bound: eventually `4 - 2√3 - ε < criticalProbability (slab n)`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    4 - 2 * Real.sqrt 3 - ε < criticalProbability (slab n)

/-- Asymptotic upper bound: eventually `criticalProbability (slab n) < 4 - 2√3 + ε`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    criticalProbability (slab n) < 4 - 2 * Real.sqrt 3 + ε

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2106_08674.main := by
  intro h1 h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hboth := (h1 ε hε).and (h2 ε hε)
  rw [Filter.eventually_atTop] at hboth
  rcases hboth with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨hlo, hhi⟩
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

end OMA.R_arxiv_2106_08674_R2
