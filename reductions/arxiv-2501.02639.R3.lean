import OMAStatements.S_arxiv_2501_02639

namespace OMA.R_arxiv_2501_02639_R3

open Polynomial OMA.S_arxiv_2501_02639

/-- Flatness of the Hessenberg sheet family in the single-eigenvalue case (k = 1). -/
def H1 : Prop :=
  ∀ (n : ℕ) (c : Fin 1 → ℂ) (μ : Fin 1 → ℕ → ℕ), IsJordanData n 1 c μ →
    ∀ (h : Fin n → Fin n), IsHessenberg h →
    Module.Flat ℂ[X]
      (MvPolynomial (Fin n × Fin n) ℂ[X] ⧸ saturation (hessIdeal (sheetLine n μ c) h))

/-- Flatness of the Hessenberg sheet family when k != 1. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (c : Fin k → ℂ) (μ : Fin k → ℕ → ℕ), k ≠ 1 → IsJordanData n k c μ →
    ∀ (h : Fin n → Fin n), IsHessenberg h →
    Module.Flat ℂ[X]
      (MvPolynomial (Fin n × Fin n) ℂ[X] ⧸ saturation (hessIdeal (sheetLine n μ c) h))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2501_02639.main := by
  intro h1 h2 n k c μ hJ h hh
  by_cases hk : k = 1
  · subst hk
    exact h1 n c μ hJ h hh
  · exact h2 n k c μ hk hJ h hh

end OMA.R_arxiv_2501_02639_R3
