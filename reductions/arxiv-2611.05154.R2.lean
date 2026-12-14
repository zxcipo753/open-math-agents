import OMAStatements.S_arxiv_2611_05154
import Mathlib

/-!
# Necessity and Three-Region Sufficiency Split for Spherical Maximal Operators (arxiv-2611.05154)

Decomposes the sharp `L^p` boundedness characterization of fractional spherical maximal
operators into necessity (`H1`) and sufficiency across the three distinct interpolation
exponent regimes: `1 < p < 2` (`H2`), `2 ≤ p ≤ criticalExponent n` (`H3`), and
`criticalExponent n < p` (`H4`).
-/

namespace OMA.R_arxiv_2611_05154_R2

open OMA.S_arxiv_2611_05154

/-- Necessity of the sharp exponent region for `StrongBounded n α p`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (α p : ℝ), 2 ≤ n → 1 ≤ p →
    (∀ j : ℕ, α + (n : ℝ) / 2 ≠ -(j : ℝ)) →
    StrongBounded n α p →
      1 < p ∧
        ((p < 2 ∧ 1 - (n : ℝ) + (n : ℝ) / p < α) ∨
         (2 ≤ p ∧ p ≤ criticalExponent n ∧ 1 / p - ((n : ℝ) - 1) / 2 < α) ∨
         (criticalExponent n < p ∧ -((n : ℝ) - 1) / p ≤ α))

/-- Sufficiency in the low-exponent regime `1 < p < 2`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (α p : ℝ), 2 ≤ n → 1 < p → p < 2 →
    (∀ j : ℕ, α + (n : ℝ) / 2 ≠ -(j : ℝ)) →
    1 - (n : ℝ) + (n : ℝ) / p < α → StrongBounded n α p

/-- Sufficiency in the intermediate regime `2 ≤ p ≤ criticalExponent n`. -/
def H3 : Prop :=
  ∀ (n : ℕ) (α p : ℝ), 2 ≤ n → 2 ≤ p → p ≤ criticalExponent n →
    (∀ j : ℕ, α + (n : ℝ) / 2 ≠ -(j : ℝ)) →
    1 / p - ((n : ℝ) - 1) / 2 < α → StrongBounded n α p

/-- Sufficiency in the high-exponent regime `criticalExponent n < p` (with `1 < p`). -/
def H4 : Prop :=
  ∀ (n : ℕ) (α p : ℝ), 2 ≤ n → 1 < p → criticalExponent n < p →
    (∀ j : ℕ, α + (n : ℝ) / 2 ≠ -(j : ℝ)) →
    -((n : ℝ) - 1) / p ≤ α → StrongBounded n α p

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2611_05154.main := by
  intro h1 h2 h3 h4 n α p hn hp hnp
  constructor
  · exact h1 n α p hn hp hnp
  · rintro ⟨hp1, ⟨hp2, hα⟩ | ⟨hp2, hpc, hα⟩ | ⟨hpc, hα⟩⟩
    · exact h2 n α p hn hp1 hp2 hnp hα
    · exact h3 n α p hn hp2 hpc hnp hα
    · exact h4 n α p hn hp1 hpc hnp hα

end OMA.R_arxiv_2611_05154_R2
