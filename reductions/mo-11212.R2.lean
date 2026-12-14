import OMAStatements.S_mo_11212

/-!
# Reduce mo-11212 by separating the equal-modulus argument bound and the explicit unequal-modulus example

Splits the conjunction into the equal-modulus lower bound when `u = v` or `u = -v` (`H1`), the
generic equal-modulus lower bound when `u ≠ v` and `u ≠ -v` (`H2`), and the explicit exponential
decay bound for `Complex.I * (1/2)^n + 1` (`H3`).
-/

namespace OMA.R_mo_11212_R2

/-- Equal-modulus argument lower bound in the collinear regime `u = v ∨ u = -v`. -/
def H1 : Prop :=
  ∀ (a u v : ℂ), IsAlgebraic ℚ a → IsAlgebraic ℚ u → IsAlgebraic ℚ v →
    ‖u‖ = ‖v‖ → (u = v ∨ u = -v) →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      let θ := Complex.arg (a * u ^ n + v ^ n)
      θ ≠ 0 → Real.exp (-ε * (n : ℝ)) < |θ|

/-- Equal-modulus argument lower bound in the non-collinear regime `u ≠ v ∧ u ≠ -v`. -/
def H2 : Prop :=
  ∀ (a u v : ℂ), IsAlgebraic ℚ a → IsAlgebraic ℚ u → IsAlgebraic ℚ v →
    ‖u‖ = ‖v‖ → u ≠ v → u ≠ -v →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      let θ := Complex.arg (a * u ^ n + v ^ n)
      θ ≠ 0 → Real.exp (-ε * (n : ℝ)) < |θ|

/-- Explicit exponential-decay upper bound on `arg(i / 2^n + 1)`. -/
def H3 : Prop :=
  ∀ n : ℕ,
    let θ := Complex.arg (Complex.I * (1 / 2 : ℂ) ^ n + 1)
    0 < θ ∧ θ ≤ (1 / 2 : ℝ) ^ n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_11212.main := by
  intro h1 h2 h3
  refine ⟨fun a u v ha hu hv hnorm ε hε => ?_, h3⟩
  by_cases hcol : u = v ∨ u = -v
  · exact h1 a u v ha hu hv hnorm hcol ε hε
  · push Not at hcol
    exact h2 a u v ha hu hv hnorm hcol.1 hcol.2 ε hε

end OMA.R_mo_11212_R2
