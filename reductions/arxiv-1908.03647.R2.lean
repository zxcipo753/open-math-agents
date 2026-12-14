import OMAStatements.S_arxiv_1908_03647
import Mathlib

/-!
# Low-Dimension (n ≤ 4) vs Higher-Dimension (n ≥ 5) Split of Perfect-Mirsky (arxiv-1908.03647)

Splits the boundary characterization of the doubly-stochastic eigenvalue region into
low dimensions `1 ≤ n ≤ 4` and open higher dimensions `n ≥ 5`.
-/

namespace OMA.R_arxiv_1908_03647_R2

open OMA.S_arxiv_1908_03647

/-- Low dimensions `1 ≤ n ≤ 4`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 4 → ∀ z ∈ frontier (eigenvalueRegion n),
    ∃ (P Q : Equiv.Perm (Fin n)) (t : ℝ), t ∈ Set.Icc 0 1 ∧
      z ∈ complexSpectrum (t • P.permMatrix ℝ + (1 - t) • Q.permMatrix ℝ)

/-- Higher dimensions `5 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ z ∈ frontier (eigenvalueRegion n),
    ∃ (P Q : Equiv.Perm (Fin n)) (t : ℝ), t ∈ Set.Icc 0 1 ∧
      z ∈ complexSpectrum (t • P.permMatrix ℝ + (1 - t) • Q.permMatrix ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1908_03647.main := by
  intro h1 h2 n hn z hz
  rcases le_or_gt n 4 with hle | hgt
  · exact h1 n hn hle z hz
  · exact h2 n hgt z hz

end OMA.R_arxiv_1908_03647_R2
