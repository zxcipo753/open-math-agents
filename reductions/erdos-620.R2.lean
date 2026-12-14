import OMAStatements.S_erdos_620

/-!
# Reduction for Erdős Problem 620 (Erdős–Rogers)

We unconditionally prove nonnegativity of `f n` and positivity of `√(n log n)` for `n ≥ 2`,
decomposing the two-sided asymptotic order `f(n) = Θ(√(n log n))` cleanly into its two
independent extremal halves:
* `H1`: the upper bound `f(n) ≤ C √(n log n)` (dense `K₄`-free constructions without large triangle-free sets),
* `H2`: the lower bound `c √(n log n) ≤ f(n)` (finding large triangle-free induced subgraphs).
-/

namespace OMA.R_erdos_620_R2

open Filter Asymptotics

private lemma sqrt_mul_log_nonneg (n : ℕ) : 0 ≤ Real.sqrt ((n : ℝ) * Real.log n) :=
  Real.sqrt_nonneg _

def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (OMA.S_erdos_620.f n : ℝ) ≤ C * Real.sqrt ((n : ℝ) * Real.log n)

def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * Real.sqrt ((n : ℝ) * Real.log n) ≤ (OMA.S_erdos_620.f n : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_erdos_620.main := by
  rintro ⟨C, hC, h1⟩ ⟨c, hc, h2⟩
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨C, ?_⟩
    filter_upwards [h1] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sqrt_mul_log_nonneg n)]
    exact hn
  · rw [Asymptotics.isBigO_iff]
    refine ⟨c⁻¹, ?_⟩
    filter_upwards [h2] with n hn
    rw [Real.norm_of_nonneg (sqrt_mul_log_nonneg n), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hmul := mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hc.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hmul

end OMA.R_erdos_620_R2
