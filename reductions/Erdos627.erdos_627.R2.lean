import FormalConjectures.ErdosProblems.«627»

/-!
# Boundedness and Limsup-Liminf Collapse Split of Erdos Problem 627

Separates Erdos's two-sided boundedness (`IsBoundedUnder (· ≤ ·)` and `IsBoundedUnder (· ≥ ·)`)
of the normalized chromatic-clique ratio from equality of its limsup and liminf
(`limsup ≤ liminf`), deducing convergence via `tendsto_of_le_liminf_of_limsup_le`.
-/

namespace OMA.R_Erdos627_erdos_627_R2

open Filter Erdos627
open scoped Topology

/-- Two-sided eventual boundedness of `maxChromaticCliqueRatio n / (n / (log_2 n)^2)`. -/
def H1 : Prop :=
  atTop.IsBoundedUnder (· ≤ ·)
    (fun n : ℕ ↦ maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 n ^ 2)) ∧
  atTop.IsBoundedUnder (· ≥ ·)
    (fun n : ℕ ↦ maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 n ^ 2))

/-- Upper-to-lower limit collapse `limsup ≤ liminf`. -/
def H2 : Prop :=
  limsup (fun n : ℕ ↦ maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 n ^ 2)) atTop ≤
  liminf (fun n : ℕ ↦ maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 n ^ 2)) atTop

theorem main : H1 → H2 → type_of% @Erdos627.erdos_627 := by
  intro h1 h2
  refine ⟨liminf (fun n : ℕ ↦ maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 n ^ 2)) atTop, ?_⟩
  exact tendsto_of_le_liminf_of_limsup_le le_rfl h2 h1.1 h1.2

end OMA.R_Erdos627_erdos_627_R2
