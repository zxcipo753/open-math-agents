import OMAReductions.R_Transcendental_transcendental_catalanConstant_R1

/-!
# Transcendence-Tower Variable Elimination (`degreeOf 0 = 0` vs. `1 ≤ degreeOf 0`) for `Transcendental.transcendental_catalanConstant.R1.H1`

Unconditionally proves that any nonzero bivariate polynomial `P : MvPolynomial (Fin 2) ℚ` with
`P.degreeOf 0 = 0` specializing to `0` at `(catalanConstant, π)` projects via
`q = MvPolynomial.aeval ![0, Polynomial.X] P` to a nonzero univariate polynomial `q : Polynomial ℚ`
with `Polynomial.aeval Real.pi q = 0` (preserving the exact coefficients on every `d ∈ P.support`).

Splits `Transcendental.transcendental_catalanConstant.R1.H1`
(`AlgebraicIndependent ℚ ![catalanConstant, Real.pi]`) cleanly into the transcendence tower:
- `H1`: Lindemann's theorem `Transcendental ℚ Real.pi` (base field `ℚ(π)`);
- `H2`: transcendence of `catalanConstant` over `ℚ(π)` — every nonzero bivariate polynomial
  `P : MvPolynomial (Fin 2) ℚ` with `1 ≤ P.degreeOf 0` does not vanish at `![catalanConstant, π]`.
-/

namespace OMA.R_Transcendental_transcendental_catalanConstant_R1_H1_R2

private lemma eval_proj_of_deg0_zero (P : MvPolynomial (Fin 2) ℚ)
    (hdeg0 : P.degreeOf 0 = 0) :
    Polynomial.aeval Real.pi (MvPolynomial.aeval (![0, (Polynomial.X : Polynomial ℚ)]) P) =
      MvPolynomial.aeval ![catalanConstant, Real.pi] P := by
  have hsupp : ∀ d ∈ P.support, d 0 = 0 := by
    intro d hd
    have hle : d 0 ≤ P.degreeOf 0 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 0) hd
    omega
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : d 0 = 0 := hsupp d hd
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, hd0, pow_zero, one_mul,
    Polynomial.algebraMap_eq, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]

private lemma proj_ne_zero_of_deg0_zero {P : MvPolynomial (Fin 2) ℚ}
    (hPne : P ≠ 0) (hdeg0 : P.degreeOf 0 = 0) :
    MvPolynomial.aeval (![0, (Polynomial.X : Polynomial ℚ)]) P ≠ 0 := by
  have hsupp_ne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hPne
  obtain ⟨d, hd⟩ := hsupp_ne
  have hsupp : ∀ e ∈ P.support, e 0 = 0 := by
    intro e he
    have hle : e 0 ≤ P.degreeOf 0 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 0) he
    omega
  have hd0 : d 0 = 0 := hsupp d hd
  intro hq0
  have hcoeff : (MvPolynomial.aeval (![0, (Polynomial.X : Polynomial ℚ)]) P).coeff (d 1) = P.coeff d := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single d]
    · rw [MvPolynomial.aeval_monomial]
      simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, hd0, pow_zero, one_mul,
        Polynomial.algebraMap_eq, Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
    · intro e he hne
      have he0 : e 0 = 0 := hsupp e he
      have he1 : e 1 ≠ d 1 := by
        intro h1
        apply hne
        ext i
        fin_cases i
        · exact he0.trans hd0.symm
        · exact h1
      rw [MvPolynomial.aeval_monomial]
      simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, he0, pow_zero, one_mul,
        Polynomial.algebraMap_eq, Polynomial.coeff_C_mul_X_pow, if_neg he1.symm]
    · intro hnd
      exact absurd hd hnd
  rw [hq0, Polynomial.coeff_zero] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hd) hcoeff.symm

/-- Transcendence of `π` over `ℚ` (univariate `X 1`-only base of the transcendence tower). -/
def H1 : Prop := Transcendental ℚ Real.pi

/-- Transcendence of Catalan's constant over `ℚ(π)`: no nonzero bivariate rational polynomial
depending genuinely on `X 0` (`1 ≤ P.degreeOf 0`) vanishes at `(catalanConstant, π)`. -/
def H2 : Prop :=
  ∀ P : MvPolynomial (Fin 2) ℚ, P ≠ 0 → 1 ≤ P.degreeOf 0 →
    MvPolynomial.aeval ![catalanConstant, Real.pi] P ≠ 0

theorem main : H1 → H2 → OMA.R_Transcendental_transcendental_catalanConstant_R1.H1 := by
  intro hpi hcat
  rw [OMA.R_Transcendental_transcendental_catalanConstant_R1.H1, algebraicIndependent_iff]
  intro P hPeval
  by_contra hPne
  by_cases hdeg0 : 1 ≤ P.degreeOf 0
  · exact hcat P hPne hdeg0 hPeval
  · have hdeg0_eq : P.degreeOf 0 = 0 := by omega
    have hqne : MvPolynomial.aeval (![0, (Polynomial.X : Polynomial ℚ)]) P ≠ 0 :=
      proj_ne_zero_of_deg0_zero hPne hdeg0_eq
    have hqeval : Polynomial.aeval Real.pi (MvPolynomial.aeval (![0, (Polynomial.X : Polynomial ℚ)]) P) = 0 := by
      rw [eval_proj_of_deg0_zero P hdeg0_eq]
      exact hPeval
    exact hpi ⟨MvPolynomial.aeval (![0, (Polynomial.X : Polynomial ℚ)]) P, hqne, hqeval⟩

end OMA.R_Transcendental_transcendental_catalanConstant_R1_H1_R2
