import FormalConjectures.ErdosProblems.«1013»

/-!
# Asymptotic Lower- and Upper-Ratio Split for Erdős Problem 1013(ii) (`R4`)

Splits `Erdos1013.erdos_1013.parts.ii` (`Tendsto (fun k => (h3 (k + 1) : ℝ) / h3 k) atTop (nhds 1)`)
into:
- `H1`: asymptotic lower ratio bound (`∀ ε > 0, ∀ᶠ k, 1 - ε < (h3 (k + 1) : ℝ) / h3 k`),
- `H2`: asymptotic upper ratio bound (`∀ ε > 0, ∀ᶠ k, (h3 (k + 1) : ℝ) / h3 k < 1 + ε`).

Recombines `H1` and `H2` cleanly via `Metric.tendsto_atTop`.
-/

namespace OMA.R_Erdos1013_erdos_1013_parts_ii_R4

open Filter Erdos1013

/-- Asymptotic lower bound on consecutive ratios `h3 (k + 1) / h3 k`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, 1 - ε < (h3 (k + 1) : ℝ) / (h3 k : ℝ)

/-- Asymptotic upper bound on consecutive ratios `h3 (k + 1) / h3 k`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, (h3 (k + 1) : ℝ) / (h3 k : ℝ) < 1 + ε

theorem main : H1 → H2 → type_of% @Erdos1013.erdos_1013.parts.ii := by
  intro h1 h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Filter.eventually_atTop.mp (h1 ε hε) with ⟨K1, hK1⟩
  rcases Filter.eventually_atTop.mp (h2 ε hε) with ⟨K2, hK2⟩
  refine ⟨max K1 K2, fun k hk => ?_⟩
  have hlo := hK1 k (le_trans (le_max_left _ _) hk)
  have hhi := hK2 k (le_trans (le_max_right _ _) hk)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.R_Erdos1013_erdos_1013_parts_ii_R4
