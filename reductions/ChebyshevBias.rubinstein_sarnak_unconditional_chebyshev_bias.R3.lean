import FormalConjectures.Wikipedia.ChebyshevBias

/-!
# Existence vs. Strict-Bounds Split for the Unconditional Rubinstein–Sarnak Chebyshev Bias Conjecture (`R3`)

Splits `ChebyshevBias.rubinstein_sarnak_unconditional_chebyshev_bias`
(`∃ δ : ℝ, 1 / 2 < δ ∧ δ < 1 ∧ Set.HasLogDensity chebyshevModFourLeadSet δ`) into:
- `H1`: existence of a logarithmic density `δ` for `chebyshevModFourLeadSet`,
- `H2`: any logarithmic density `δ` of `chebyshevModFourLeadSet` lies strictly inside `(1 / 2, 1)`.
-/

namespace OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R3

open ChebyshevBias

/-- Existence of the logarithmic density of `{n | π(n; 4, 3) > π(n; 4, 1)}`. -/
def H1 : Prop :=
  ∃ δ : ℝ, Set.HasLogDensity chebyshevModFourLeadSet δ

/-- Any logarithmic density of `{n | π(n; 4, 3) > π(n; 4, 1)}` lies strictly in `(1 / 2, 1)`. -/
def H2 : Prop :=
  ∀ δ : ℝ, Set.HasLogDensity chebyshevModFourLeadSet δ → (1 : ℝ) / 2 < δ ∧ δ < 1

theorem main : H1 → H2 →
    type_of% @ChebyshevBias.rubinstein_sarnak_unconditional_chebyshev_bias := by
  intro h1 h2
  rcases h1 with ⟨δ, hδ⟩
  rcases h2 δ hδ with ⟨hgt, hlt⟩
  exact ⟨δ, hgt, hlt, hδ⟩

end OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R3
