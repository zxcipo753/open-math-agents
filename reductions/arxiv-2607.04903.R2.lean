import OMAStatements.S_arxiv_2607_04903
import Mathlib

/-!
# Torus-Dimension Split for Bohr-Neighborhood Pythagorean Triples (arxiv-2607.04903)

Separates the existence of Pythagorean triples in multiplicative Bohr neighborhoods of the
`d`-torus into the one-dimensional circle case (`d = 1`) and higher-dimensional tori (`2 ≤ d`).
-/

namespace OMA.R_arxiv_2607_04903_R2

open OMA.S_arxiv_2607_04903

/-- One-dimensional multiplicative Bohr neighborhoods (`d = 1`). -/
def H1 : Prop :=
  ∀ (f : Fin 1 → ℕ+ →* Circle) (U : Set Circle),
    IsOpen U → 1 ∈ U →
    ∃ x y z : ℕ+,
      (x : ℕ) ^ 2 + (y : ℕ) ^ 2 = (z : ℕ) ^ 2 ∧
      ∀ i, f i x ∈ U ∧ f i y ∈ U ∧ f i z ∈ U

/-- Higher-dimensional multiplicative Bohr neighborhoods (`2 ≤ d`). -/
def H2 : Prop :=
  ∀ (d : ℕ) (f : Fin d → ℕ+ →* Circle) (U : Set Circle),
    2 ≤ d → IsOpen U → 1 ∈ U →
    ∃ x y z : ℕ+,
      (x : ℕ) ^ 2 + (y : ℕ) ^ 2 = (z : ℕ) ^ 2 ∧
      ∀ i, f i x ∈ U ∧ f i y ∈ U ∧ f i z ∈ U

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2607_04903.main := by
  intro h1 h2 d f U hd hU h1U
  by_cases hd1 : d = 1
  · subst hd1
    exact h1 f U hU h1U
  · exact h2 d f U (by omega) hU h1U

end OMA.R_arxiv_2607_04903_R2
