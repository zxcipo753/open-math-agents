import OMAStatements.S_arxiv_2501_17383
import Mathlib

/-!
# Principal, Complete-Intersection, and Overdetermined Split (arxiv-2501.17383)

Separates the weakly reverse lexicographic initial-ideal conjecture for generic homogeneous
polynomials over an infinite field into three algebraic regimes: principal ideals (`s = 1`),
complete intersections (`2 ≤ s ≤ n`), and overdetermined systems (`n < s`).
-/

namespace OMA.R_arxiv_2501_17383_R3

open OMA.S_arxiv_2501_17383

/-- Principal-ideal regime `s = 1`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (n : ℕ), 0 < n →
    ∀ d : Fin 1 → ℕ,
      ∃ P : MvPolynomial (Parameter n 1 d) K, P ≠ 0 ∧
        ∀ (a : Parameter n 1 d → K) (f : Fin 1 → MvPolynomial (Fin n) K),
          MvPolynomial.eval a P ≠ 0 →
          (∀ i, (f i).IsHomogeneous (d i)) →
          (∀ z : Parameter n 1 d, (f z.1).coeff z.2.val = a z) →
          WeaklyReverseLexicographic (initialExponents (Ideal.span (Set.range f)))

/-- Complete-intersection regime `2 ≤ s ≤ n`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (n s : ℕ), 2 ≤ s → s ≤ n →
    ∀ d : Fin s → ℕ,
      ∃ P : MvPolynomial (Parameter n s d) K, P ≠ 0 ∧
        ∀ (a : Parameter n s d → K) (f : Fin s → MvPolynomial (Fin n) K),
          MvPolynomial.eval a P ≠ 0 →
          (∀ i, (f i).IsHomogeneous (d i)) →
          (∀ z : Parameter n s d, (f z.1).coeff z.2.val = a z) →
          WeaklyReverseLexicographic (initialExponents (Ideal.span (Set.range f)))

/-- Overdetermined regime `0 < n < s`. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (n s : ℕ), 0 < n → n < s →
    ∀ d : Fin s → ℕ,
      ∃ P : MvPolynomial (Parameter n s d) K, P ≠ 0 ∧
        ∀ (a : Parameter n s d → K) (f : Fin s → MvPolynomial (Fin n) K),
          MvPolynomial.eval a P ≠ 0 →
          (∀ i, (f i).IsHomogeneous (d i)) →
          (∀ z : Parameter n s d, (f z.1).coeff z.2.val = a z) →
          WeaklyReverseLexicographic (initialExponents (Ideal.span (Set.range f)))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2501_17383.main := by
  intro h1 h2 h3 K _ _ n s hn hs d
  by_cases hs1 : s = 1
  · subst hs1
    exact h1 K n hn d
  · by_cases hsn : s ≤ n
    · exact h2 K n s (by omega) hsn d
    · exact h3 K n s hn (by omega) d

end OMA.R_arxiv_2501_17383_R3
