import FormalConjectures.GreensOpenProblems.«47»

/-!
# Reduce Green–Harper's inverse sieve conjecture by discharging finite sets unconditionally and splitting by quadratic-image overlap

Proves unconditionally that every finite set `A : Set ℕ` satisfies the quadratic-containment branch
(witnessed explicitly by `P = X²` of degree `2`, whose complement inside `A` is a subset of the
finite set `A`), reducing the conjecture strictly to infinite sets `A` split into quadratic-avoiding
sets (`H1`, meeting every quadratic value set finitely often, yielding `≪ √X / (log X)^100`) and
quadratic-capturing sets (`H2`, meeting some quadratic value set infinitely often).
-/

namespace OMA.R_Green47_green_47_variants_finite_exceptions_R6

open Filter Green47

private theorem degree_X_sq : ((Polynomial.X : Polynomial ℚ) ^ 2).degree = 2 := by
  rw [Polynomial.degree_X_pow]
  rfl

private theorem finite_exceptions_of_finite {A : Set ℕ} (hfin : A.Finite) :
    ∃ P : Polynomial ℚ, P.degree = 2 ∧ {a ∈ A | ¬ ∃ z : ℤ, (a : ℚ) = P.eval (z : ℚ)}.Finite :=
  ⟨Polynomial.X ^ 2, degree_X_sq, hfin.subset fun _ ha => ha.1⟩

/-- Quadratic-avoiding infinite sets: every infinite set `A` with small mod-`p` projections that
meets every quadratic polynomial value set `{P(z) | z ∈ ℤ}` finitely often has counting function
`≪ √X / (log X)^100`. -/
def H1 : Prop :=
  ∀ A : Set ℕ, A.Infinite →
    (∀ᶠ p in atTop, Nat.Prime p → Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2) →
    (∀ P : Polynomial ℚ, P.degree = 2 → {a ∈ A | ∃ z : ℤ, (a : ℚ) = P.eval (z : ℚ)}.Finite) →
    ((fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) ≪
      (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100))

/-- Quadratic-capturing infinite sets: every infinite set `A` with small mod-`p` projections that
meets some quadratic value set `{P(z) | z ∈ ℤ}` infinitely often is either sparse
(`≪ √X / (log X)^100`) or contained in some quadratic value set up to finitely many exceptions. -/
def H2 : Prop :=
  ∀ A : Set ℕ, A.Infinite →
    (∀ᶠ p in atTop, Nat.Prime p → Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2) →
    (∃ P : Polynomial ℚ, P.degree = 2 ∧ {a ∈ A | ∃ z : ℤ, (a : ℚ) = P.eval (z : ℚ)}.Infinite) →
    ((fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) ≪
      (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100)) ∨
    (∃ P : Polynomial ℚ, P.degree = 2 ∧ {a ∈ A | ¬ ∃ z : ℤ, (a : ℚ) = P.eval (z : ℚ)}.Finite)

theorem main : H1 → H2 → type_of% @Green47.green_47.variants.finite_exceptions := by
  intro h1 h2 A hproj
  by_cases hfin : A.Finite
  · exact Or.inr (finite_exceptions_of_finite hfin)
  · have hinf : A.Infinite := hfin
    by_cases hcap : ∃ P : Polynomial ℚ, P.degree = 2 ∧
        {a ∈ A | ∃ z : ℤ, (a : ℚ) = P.eval (z : ℚ)}.Infinite
    · exact h2 A hinf hproj hcap
    · push Not at hcap
      exact Or.inl (h1 A hinf hproj hcap)

end OMA.R_Green47_green_47_variants_finite_exceptions_R6
