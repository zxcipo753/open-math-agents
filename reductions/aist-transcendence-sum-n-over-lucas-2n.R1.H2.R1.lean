import OMAReductions.R_aist_transcendence_sum_n_over_lucas_2n_R1

/-!
# Monic Constant-Term Normalization and Quadratic vs. Degree-`≥ 3` Split for `aist-transcendence-sum-n-over-lucas-2n.R1.H2`

Unconditionally proves that every irreducible polynomial `P` of degree `≥ 2` over the quadratic
number field `K = ℚ(√5)` rescales via `Q = C (P.leadingCoeff)⁻¹ * P` to a monic irreducible
polynomial `Q` of the same degree with nonzero constant term `Q.coeff 0 ≠ 0` (since `Q.coeff 0 = 0`
implies `X ∣ Q`, contradicting irreducibility at degree `≥ 2`) and the same vanishing at the
alternating Lambert series `S`.

Reduces `aist-transcendence-sum-n-over-lucas-2n.R1.H2` cleanly into:
- `H1`: monic irreducible quadratics over `ℚ(√5)` (`Q.natDegree = 2`, `Q.coeff 0 ≠ 0`);
- `H2`: monic irreducible polynomials of degree `≥ 3` over `ℚ(√5)` (`3 ≤ Q.natDegree`, `Q.coeff 0 ≠ 0`).
-/

namespace OMA.R_aist_transcendence_sum_n_over_lucas_2n_R1_H2_R1

private lemma coeff_zero_ne_zero_of_irreducible_two_le {F : Type*} [Field F]
    {Q : Polynomial F} (hIrr : Irreducible Q) (hdeg : 2 ≤ Q.natDegree) :
    Q.coeff 0 ≠ 0 := by
  intro h0
  have hXdvd : Polynomial.X ∣ Q := by
    rw [Polynomial.X_dvd_iff]
    exact h0
  obtain ⟨R, hQR⟩ := hXdvd
  rcases hIrr.isUnit_or_isUnit hQR with hXunit | hRunit
  · exact Polynomial.not_isUnit_X hXunit
  · have hRdeg : R.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hRunit
    have hRne : R ≠ 0 := hRunit.ne_zero
    have hQdeg : Q.natDegree = 1 := by
      rw [hQR, Polynomial.natDegree_mul Polynomial.X_ne_zero hRne, Polynomial.natDegree_X, hRdeg]
    omega

/-- Monic irreducible quadratic polynomials over `ℚ(√5)` with nonzero constant term. -/
def H1 : Prop :=
  ∀ Q : Polynomial (IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ)),
    Q.Monic → Irreducible Q → Q.natDegree = 2 → Q.coeff 0 ≠ 0 →
      Polynomial.aeval
        (∑' k : ℕ, (-1 : ℝ) ^ k * ((3 - Real.sqrt 5) / 2) ^ (2 * k + 1) /
          (1 - ((3 - Real.sqrt 5) / 2) ^ (2 * k + 1)) ^ 2) Q ≠ 0

/-- Monic irreducible polynomials of degree `≥ 3` over `ℚ(√5)` with nonzero constant term. -/
def H2 : Prop :=
  ∀ Q : Polynomial (IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ)),
    Q.Monic → Irreducible Q → 3 ≤ Q.natDegree → Q.coeff 0 ≠ 0 →
      Polynomial.aeval
        (∑' k : ℕ, (-1 : ℝ) ^ k * ((3 - Real.sqrt 5) / 2) ^ (2 * k + 1) /
          (1 - ((3 - Real.sqrt 5) / 2) ^ (2 * k + 1)) ^ 2) Q ≠ 0

theorem main : H1 → H2 → OMA.R_aist_transcendence_sum_n_over_lucas_2n_R1.H2 := by
  intro h1 h2 P hIrr hdeg hEval
  let K := IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ)
  have hPne : P ≠ 0 := hIrr.ne_zero
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
  let c : K := P.leadingCoeff⁻¹
  have hc : c ≠ 0 := inv_ne_zero hlc
  let Q : Polynomial K := Polynomial.C c * P
  have hQmonic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ hlc
  have hCunit : IsUnit (Polynomial.C c) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  have hQIrr : Irreducible Q := (associated_unit_mul_left P (Polynomial.C c) hCunit).symm.irreducible hIrr
  have hQdeg : Q.natDegree = P.natDegree := by
    rw [Polynomial.natDegree_C_mul hc]
  have hQ0 : Q.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_irreducible_two_le hQIrr (by omega)
  have hQeval : Polynomial.aeval
      (∑' k : ℕ, (-1 : ℝ) ^ k * ((3 - Real.sqrt 5) / 2) ^ (2 * k + 1) /
        (1 - ((3 - Real.sqrt 5) / 2) ^ (2 * k + 1)) ^ 2) Q = 0 := by
    dsimp only [Q]
    rw [map_mul, hEval, mul_zero]
  by_cases hdeg2 : Q.natDegree = 2
  · exact h1 Q hQmonic hQIrr hdeg2 hQ0 hQeval
  · exact h2 Q hQmonic hQIrr (by omega) hQ0 hQeval

end OMA.R_aist_transcendence_sum_n_over_lucas_2n_R1_H2_R1
