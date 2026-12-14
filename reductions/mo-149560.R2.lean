import OMAStatements.S_mo_149560

/-!
# Reduce mo-149560 by splitting seed polynomials by degree (constant, linear, and degree ≥ 2)

Splits the eventual periodicity of the greedy irreducible polynomial sequence into constant
nonzero seeds `deg P = 0` (`H1`), linear seeds `deg P = 1` (`H2`), and higher-degree seeds
`deg P ≥ 2` (`H3`).
-/

namespace OMA.R_mo_149560_R2

open OMA.S_mo_149560 Polynomial

/-- Greedy irreducible sequence is eventually periodic for nonzero constant seed polynomials. -/
def H1 : Prop :=
  ∀ P : ℤ[X], P.coeff 0 ≠ 0 → P.natDegree = 0 →
    ∃ a : ℕ → ℕ,
      (∀ j, 0 < a j ∧ Irreducible (partialPolynomial P a (j + 1)) ∧
        ∀ b : ℕ, 0 < b → b < a j →
          ¬ Irreducible (partialPolynomial P a j + C (b : ℚ) * X ^ (P.natDegree + j + 1))) ∧
      ∃ N p : ℕ, 0 < p ∧ ∀ j ≥ N, a (j + p) = a j

/-- Greedy irreducible sequence is eventually periodic for linear seed polynomials with nonzero constant term. -/
def H2 : Prop :=
  ∀ P : ℤ[X], P.coeff 0 ≠ 0 → P.natDegree = 1 →
    ∃ a : ℕ → ℕ,
      (∀ j, 0 < a j ∧ Irreducible (partialPolynomial P a (j + 1)) ∧
        ∀ b : ℕ, 0 < b → b < a j →
          ¬ Irreducible (partialPolynomial P a j + C (b : ℚ) * X ^ (P.natDegree + j + 1))) ∧
      ∃ N p : ℕ, 0 < p ∧ ∀ j ≥ N, a (j + p) = a j

/-- Greedy irreducible sequence is eventually periodic for seed polynomials of degree `≥ 2`. -/
def H3 : Prop :=
  ∀ P : ℤ[X], P.coeff 0 ≠ 0 → 2 ≤ P.natDegree →
    ∃ a : ℕ → ℕ,
      (∀ j, 0 < a j ∧ Irreducible (partialPolynomial P a (j + 1)) ∧
        ∀ b : ℕ, 0 < b → b < a j →
          ¬ Irreducible (partialPolynomial P a j + C (b : ℚ) * X ^ (P.natDegree + j + 1))) ∧
      ∃ N p : ℕ, 0 < p ∧ ∀ j ≥ N, a (j + p) = a j

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_149560.main := by
  intro h1 h2 h3 P h0
  by_cases hd0 : P.natDegree = 0
  · exact h1 P h0 hd0
  · by_cases hd1 : P.natDegree = 1
    · exact h2 P h0 hd1
    · exact h3 P h0 (by omega)

end OMA.R_mo_149560_R2
