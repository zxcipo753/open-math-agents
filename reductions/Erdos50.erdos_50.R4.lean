import FormalConjectures.ErdosProblems.«50»

/-!
# Reduction R4 of Erdős Problem 50 Separating Boundary Points `{0, 1}` from Interior `HasDerivAt` on `(0, 1)`

Proves unconditionally that at every interior point `x ∈ Set.Ioo (0 : ℝ) 1`, the interval
`Set.Icc (0 : ℝ) 1` is a neighborhood of `x`, so `HasDerivWithinAt f y (Set.Icc 0 1) x`
strengthens to the full two-sided derivative `HasDerivAt f y x`. Splits `Erdos50.erdos_50` into:
- `H1`: non-existence of a positive one-sided derivative at the endpoints `x = 0` or `x = 1`,
- `H2`: non-existence of a positive two-sided derivative `HasDerivAt f y x` at any `x ∈ (0, 1)`.
-/

open Set Erdos50

namespace OMA.R_Erdos50_erdos_50_R4

/-- No positive one-sided derivative of the Schoenberg distribution `f` at the boundary `{0, 1}`. -/
def H1 : Prop :=
  ∀ (f : ℝ → ℝ), IsDistributionOfPhiRatio f →
    ¬ ∃ x : ℝ, (x = 0 ∨ x = 1) ∧ ∃ y > (0 : ℝ), HasDerivWithinAt f y (Icc (0 : ℝ) 1) x

/-- No positive two-sided derivative of the Schoenberg distribution `f` on the open interval `(0, 1)`. -/
def H2 : Prop :=
  ∀ (f : ℝ → ℝ), IsDistributionOfPhiRatio f →
    ¬ ∃ x ∈ Ioo (0 : ℝ) 1, ∃ y > (0 : ℝ), HasDerivAt f y x

theorem main : H1 → H2 → type_of% @Erdos50.erdos_50 := by
  intro h1 h2 f hf ⟨x, ⟨hx0, hx1⟩, y, hy, hderiv⟩
  rcases eq_or_lt_of_le hx0 with rfl | hgt0
  · exact h1 f hf ⟨0, Or.inl rfl, y, hy, hderiv⟩
  · rcases eq_or_lt_of_le hx1 with rfl | hlt1
    · exact h1 f hf ⟨1, Or.inr rfl, y, hy, hderiv⟩
    · have hnhds : Icc (0 : ℝ) 1 ∈ nhds x := Icc_mem_nhds hgt0 hlt1
      exact h2 f hf ⟨x, ⟨hgt0, hlt1⟩, y, hy, hderiv.hasDerivAt hnhds⟩

end OMA.R_Erdos50_erdos_50_R4
