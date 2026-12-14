import FormalConjectures.Wikipedia.Transcendental

/-!
# Constant-Polynomial Discharge and Linear-vs-Higher-Degree Split of Transcendence of sin(e)

Unconditionally proves that no nonzero constant polynomial over `ℚ` annihilates `Real.sin (Real.exp 1)`,
reduces degree-1 annihilation directly to `Irrational (Real.sin (Real.exp 1))`, and separates
higher-degree algebraic relations (`2 ≤ P.natDegree`).
-/

namespace OMA.R_Transcendental_sin_exp_transcendental_R2

open Polynomial

/-- Irrationality of `sin(e)` (excludes degree-1 rational polynomials). -/
def H1 : Prop :=
  Irrational (Real.sin (Real.exp 1))

/-- No polynomial over `ℚ` of degree at least 2 annihilates `sin(e)`. -/
def H2 : Prop :=
  ∀ P : Polynomial ℚ, 2 ≤ P.natDegree → Polynomial.aeval (Real.sin (Real.exp 1)) P ≠ 0

theorem main : H1 → H2 → type_of% @Transcendental.sin_exp_transcendental := by
  intro h1 h2 halg
  rcases halg with ⟨P, hPne, hProot⟩
  by_cases hd0 : P.natDegree = 0
  · have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc0 : P.coeff 0 ≠ 0 := by
      intro h0
      apply hPne
      rw [hC, h0, map_zero]
    rw [hC, Polynomial.aeval_C] at hProot
    have hcast : ((P.coeff 0 : ℚ) : ℝ) = 0 := by simpa using hProot
    exact hc0 (Rat.cast_eq_zero.mp hcast)
  · by_cases hd1 : P.natDegree = 1
    · have hPeq : P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) :=
        Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
      have hc1 : P.coeff 1 ≠ 0 := by
        have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
        simpa [Polynomial.leadingCoeff, hd1] using hlc
      rw [hPeq, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X] at hProot
      have heq : ((-(P.coeff 0) / P.coeff 1 : ℚ) : ℝ) = Real.sin (Real.exp 1) := by
        have hc1r : ((P.coeff 1 : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc1
        push_cast
        have hlin : ((P.coeff 1 : ℚ) : ℝ) * Real.sin (Real.exp 1) + ((P.coeff 0 : ℚ) : ℝ) = 0 := by
          simpa using hProot
        field_simp [hc1r]
        linarith
      exact h1 ⟨-(P.coeff 0) / P.coeff 1, heq⟩
    · exact h2 P (by omega) hProot

end OMA.R_Transcendental_sin_exp_transcendental_R2
