import FormalConjectures.ErdosProblems.«165»

/-!
# Asymptotic Lower- and Upper-Bound Split for `R(3, k) ~ k^2 / (2 log k)` (`Erdos165`, `R3`)

Splits `Erdos165.erdos_165.variants.conjecture` into:
- `H1`: asymptotic lower bound (`∀ ε > 0, ∀ᶠ k, (1 / 2 - ε) * k^2 / log k ≤ R(3, k)`),
- `H2`: asymptotic upper bound (`∀ ε > 0, ∀ᶠ k, R(3, k) ≤ (1 / 2 + ε) * k^2 / log k`).

Recombines both bounds into `Asymptotics.IsEquivalent atTop` via
`Asymptotics.isEquivalent_iff_tendsto_one`.
-/

namespace OMA.R_Erdos165_erdos_165_variants_conjecture_R3

open Filter Erdos165

/-- Asymptotic lower bound `(1 / 2 - ε) k^2 / log k ≤ R(3, k)`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    (1 / 2 - ε) * (k : ℝ) ^ 2 / Real.log (k : ℝ) ≤ (SimpleGraph.classicalRamsey 3 k : ℝ)

/-- Asymptotic upper bound `R(3, k) ≤ (1 / 2 + ε) k^2 / log k`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    (SimpleGraph.classicalRamsey 3 k : ℝ) ≤ (1 / 2 + ε) * (k : ℝ) ^ 2 / Real.log (k : ℝ)

theorem main : H1 → H2 → type_of% @Erdos165.erdos_165.variants.conjecture := by
  intro h1 h2
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · rw [Metric.tendsto_atTop]
    intro δ hδ
    have hε : 0 < δ / 4 := by positivity
    rcases Filter.eventually_atTop.mp (h1 (δ / 4) hε) with ⟨K1, hK1⟩
    rcases Filter.eventually_atTop.mp (h2 (δ / 4) hε) with ⟨K2, hK2⟩
    refine ⟨max (max K1 K2) 3, fun k hk => ?_⟩
    have hk1 : K1 ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)
    have hk2 : K2 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)
    have hk3 : 3 ≤ k := le_trans (le_max_right _ _) hk
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have hlog : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    have hden : 0 < (k : ℝ) ^ 2 / (2 * Real.log (k : ℝ)) := by positivity
    have hlo := hK1 k hk1
    have hhi := hK2 k hk2
    have hlo' : (1 - δ / 2) * ((k : ℝ) ^ 2 / (2 * Real.log (k : ℝ))) ≤
        (SimpleGraph.classicalRamsey 3 k : ℝ) := by
      have heq : (1 - δ / 2) * ((k : ℝ) ^ 2 / (2 * Real.log (k : ℝ))) =
          (1 / 2 - δ / 4) * (k : ℝ) ^ 2 / Real.log (k : ℝ) := by ring
      rwa [heq]
    have hhi' : (SimpleGraph.classicalRamsey 3 k : ℝ) ≤
        (1 + δ / 2) * ((k : ℝ) ^ 2 / (2 * Real.log (k : ℝ))) := by
      have heq : (1 + δ / 2) * ((k : ℝ) ^ 2 / (2 * Real.log (k : ℝ))) =
          (1 / 2 + δ / 4) * (k : ℝ) ^ 2 / Real.log (k : ℝ) := by ring
      rwa [heq]
    simp only [Pi.div_apply]
    rw [Real.dist_eq, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hden]
      nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hden]
      nlinarith
  · filter_upwards [Filter.eventually_ge_atTop 3] with k hk
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    positivity

end OMA.R_Erdos165_erdos_165_variants_conjecture_R3
