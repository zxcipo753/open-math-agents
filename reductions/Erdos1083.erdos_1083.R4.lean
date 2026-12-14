import FormalConjectures.ErdosProblems.«1083»

/-!
# Reduction for Erdős Problem 1083

We unconditionally record the exponent bounds `0 < 2 / d ≤ 2 / 3` for all `d ≥ 3`
and split the high-dimensional distinct distances conjecture cleanly at `d = 3`:
* `H1`: the 3-dimensional distinct distances problem (`d = 3`),
* `H2`: dimensions `d ≥ 4`.
-/

namespace OMA.R_Erdos1083_erdos_1083_R4

open Filter
open scoped EuclideanGeometry

private lemma exp_bounds {d : ℕ} (hd : 3 ≤ d) :
    (0 : ℝ) < (2 : ℝ) / (d : ℝ) ∧ (2 : ℝ) / (d : ℝ) ≤ 2 / 3 := by
  have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  constructor
  · positivity
  · exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd_r

def H1 : Prop :=
  ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
    ∀ᶠ n : ℕ in atTop,
      (minimalDistinctDistances (ℝ^3) n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / ((3 : ℕ) : ℝ) - o n)

def H2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
    ∀ᶠ n : ℕ in atTop,
      (minimalDistinctDistances (ℝ^d) n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n)

theorem main : H1 → H2 → type_of% @Erdos1083.erdos_1083 := by
  intro h1 h2 d hd
  have _ := exp_bounds hd
  by_cases hd3 : d = 3
  · subst hd3
    exact h1
  · exact h2 d (by omega)

end OMA.R_Erdos1083_erdos_1083_R4
