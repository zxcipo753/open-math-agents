import OMAReductions.R_Transcendental_transcendental_gompertzConstant_R1

/-!
# Minimal-Polynomial Normalization and Irrationality vs. Higher-Degree Split for `Transcendental.transcendental_gompertzConstant.R1.H3`

Unconditionally proves that if the positive Gompertz integral
`I = ∫ u in Set.Ioi 0, Real.exp (-u) / (u + 1)` were algebraic over `ℚ`, its minimal polynomial
`P = minpoly ℚ I` would be monic, irreducible, of degree `≥ 1`, and either:
- degree `1` (`I ∈ ℚ`, i.e., `¬ Irrational I`), or
- degree `≥ 2` with nonzero constant term `P.coeff 0 ≠ 0` (since `P.coeff 0 = 0` implies `X ∣ P`,
  contradicting irreducibility at degree `≥ 2`).

Splits `Transcendental.transcendental_gompertzConstant.R1.H3` cleanly into:
- `H1`: irrationality of `∫ u in Set.Ioi 0, Real.exp (-u) / (u + 1)`;
- `H2`: absence of any monic irreducible rational polynomial of degree `≥ 2` with nonzero
  constant term vanishing at `∫ u in Set.Ioi 0, Real.exp (-u) / (u + 1)`.
-/

namespace OMA.R_Transcendental_transcendental_gompertzConstant_R1_H3_R1

private lemma coeff_zero_ne_zero_of_irreducible_two_le {P : Polynomial ℚ}
    (hIrr : Irreducible P) (hdeg : 2 ≤ P.natDegree) : P.coeff 0 ≠ 0 := by
  intro h0
  obtain ⟨R, hPR⟩ := Polynomial.X_dvd_iff.mpr h0
  rcases hIrr.isUnit_or_isUnit hPR with hX | hR
  · exact Polynomial.not_isUnit_X hX
  · have hRdeg : R.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hR
    have hPdeg : P.natDegree = 1 := by
      rw [hPR, Polynomial.natDegree_mul Polynomial.X_ne_zero hR.ne_zero, Polynomial.natDegree_X, hRdeg]
    omega

/-- Irrationality of the positive Gompertz integral (degree-1 minimal polynomial case). -/
def H1 : Prop :=
  Irrational (∫ (u : ℝ) in Set.Ioi 0, Real.exp (-u) / (u + 1))

/-- Absence of monic irreducible rational polynomials of degree `≥ 2` with nonzero constant term
vanishing at the positive Gompertz integral. -/
def H2 : Prop :=
  ∀ P : Polynomial ℚ, P.Monic → Irreducible P → 2 ≤ P.natDegree → P.coeff 0 ≠ 0 →
    Polynomial.aeval (∫ (u : ℝ) in Set.Ioi 0, Real.exp (-u) / (u + 1)) P ≠ 0

theorem main : H1 → H2 → OMA.R_Transcendental_transcendental_gompertzConstant_R1.H3 := by
  intro hirr hdeg2 halg
  let I : ℝ := ∫ (u : ℝ) in Set.Ioi 0, Real.exp (-u) / (u + 1)
  have hInt : IsIntegral ℚ I := halg.isIntegral
  have hMonic : (minpoly ℚ I).Monic := minpoly.monic hInt
  have hIrr : Irreducible (minpoly ℚ I) := minpoly.irreducible hInt
  have hEval : Polynomial.aeval I (minpoly ℚ I) = 0 := minpoly.aeval ℚ I
  have hPos : 0 < (minpoly ℚ I).natDegree := minpoly.natDegree_pos hInt
  by_cases h2 : 2 ≤ (minpoly ℚ I).natDegree
  · exact hdeg2 (minpoly ℚ I) hMonic hIrr h2
      (coeff_zero_ne_zero_of_irreducible_two_le hIrr h2) hEval
  · have hdeg1 : (minpoly ℚ I).natDegree = 1 := by omega
    have hP : minpoly ℚ I = Polynomial.X + Polynomial.C ((minpoly ℚ I).coeff 0) := by
      have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg1)
      have hlc : (minpoly ℚ I).coeff 1 = 1 := by
        have h := hMonic.leadingCoeff
        rwa [Polynomial.leadingCoeff, hdeg1] at h
      simpa [hlc] using hlin
    rw [hP, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hEval
    have hIeq : ((-((minpoly ℚ I).coeff 0) : ℚ) : ℝ) = I := by
      simp only [Rat.cast_neg]
      have hrat : (algebraMap ℚ ℝ) ((minpoly ℚ I).coeff 0) = (((minpoly ℚ I).coeff 0 : ℚ) : ℝ) := rfl
      rw [hrat] at hEval
      linarith
    exact hirr ⟨-((minpoly ℚ I).coeff 0), hIeq⟩

end OMA.R_Transcendental_transcendental_gompertzConstant_R1_H3_R1
