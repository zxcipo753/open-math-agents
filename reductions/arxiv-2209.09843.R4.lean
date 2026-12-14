import OMAStatements.S_arxiv_2209_09843

/-!
# Reduction for arXiv:2209.09843 (Ghidelli's Unfair 0-1 Polynomials Conjecture)

We unconditionally discharge the degree-zero factor cases `P.natDegree = 0` or `Q.natDegree = 0`
(since a monic degree-zero polynomial equals `1`, which is `ZeroOne`). For non-constant
factors `1 ≤ P.natDegree` and `1 ≤ Q.natDegree`, we split at the linear-factor boundary:
* `H1`: at least one factor is linear (`P.natDegree = 1 ∨ Q.natDegree = 1`),
* `H2`: both factors have degree at least `2`.
-/

namespace OMA.R_arxiv_2209_09843_R4

open Polynomial

private lemma zeroOne_one : OMA.S_arxiv_2209_09843.ZeroOne (1 : ℝ[X]) := by
  intro i
  by_cases hi : i = 0
  · subst hi; right; simp
  · left; simp [Polynomial.coeff_one, hi]

def H1 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → 1 ≤ P.natDegree → 1 ≤ Q.natDegree →
    (P.natDegree = 1 ∨ Q.natDegree = 1) →
    (∀ i, 0 ≤ P.coeff i) → (∀ i, 0 ≤ Q.coeff i) →
    OMA.S_arxiv_2209_09843.ZeroOne (P * Q) →
    OMA.S_arxiv_2209_09843.ZeroOne P ∧ OMA.S_arxiv_2209_09843.ZeroOne Q

def H2 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → 2 ≤ P.natDegree → 2 ≤ Q.natDegree →
    (∀ i, 0 ≤ P.coeff i) → (∀ i, 0 ≤ Q.coeff i) →
    OMA.S_arxiv_2209_09843.ZeroOne (P * Q) →
    OMA.S_arxiv_2209_09843.ZeroOne P ∧ OMA.S_arxiv_2209_09843.ZeroOne Q

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2209_09843.main := by
  intro h1 h2 P Q hPm hQm hPnn hQnn hPQ
  by_cases hP0 : P.natDegree = 0
  · have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPm hP0
    subst hP1
    exact ⟨zeroOne_one, by simpa using hPQ⟩
  · by_cases hQ0 : Q.natDegree = 0
    · have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQm hQ0
      subst hQ1
      exact ⟨by simpa using hPQ, zeroOne_one⟩
    · have hP1 : 1 ≤ P.natDegree := by omega
      have hQ1 : 1 ≤ Q.natDegree := by omega
      by_cases hlin : P.natDegree = 1 ∨ Q.natDegree = 1
      · exact h1 P Q hPm hQm hP1 hQ1 hlin hPnn hQnn hPQ
      · exact h2 P Q hPm hQm (by omega) (by omega) hPnn hQnn hPQ

end OMA.R_arxiv_2209_09843_R4
