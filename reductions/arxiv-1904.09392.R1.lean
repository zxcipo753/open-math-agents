import OMAStatements.S_arxiv_1904_09392

/-!
# Reduction for arXiv:1904.09392

We unconditionally prove that every real algebraic number `θ` of degree at least `3` is
nonzero, and split the conjecture on the minimal polynomial degree:
* `H1`: real cubic algebraic numbers (`(minpoly ℚ θ).natDegree = 3`),
* `H2`: real algebraic numbers of degree `≥ 4`.
-/

namespace OMA.R_arxiv_1904_09392_R1

private lemma ne_zero_of_deg_ge_three {θ : ℝ} (hdeg : 3 ≤ (minpoly ℚ θ).natDegree) : θ ≠ 0 := by
  intro h0
  subst h0
  have h1 : (minpoly ℚ (0 : ℝ)).natDegree = 1 := by
    rw [minpoly.zero]
    exact Polynomial.natDegree_X
  omega

def H1 : Prop :=
  ∀ θ : ℝ, θ ≠ 0 → IsAlgebraic ℚ θ → (minpoly ℚ θ).natDegree = 3 →
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
      C / (q : ℝ) < |(p : ℝ) - (q : ℝ) * θ|

def H2 : Prop :=
  ∀ θ : ℝ, θ ≠ 0 → IsAlgebraic ℚ θ → 4 ≤ (minpoly ℚ θ).natDegree →
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
      C / (q : ℝ) < |(p : ℝ) - (q : ℝ) * θ|

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1904_09392.main := by
  intro h1 h2 θ halg hdeg
  have hne := ne_zero_of_deg_ge_three hdeg
  by_cases h3 : (minpoly ℚ θ).natDegree = 3
  · exact h1 θ hne halg h3
  · exact h2 θ hne halg (by omega)

end OMA.R_arxiv_1904_09392_R1
