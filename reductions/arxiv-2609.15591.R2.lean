import OMAStatements.S_arxiv_2609_15591

namespace OMA.R_arxiv_2609_15591_R2

open OMA.S_arxiv_2609_15591

def H1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → d % 2 = 0 → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], IsRamanujan G d →
    ∃ σ : V → V → ℝ, IsSigning G σ ∧
      ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G σ)) μ →
        |μ| ≤ 2 * Real.sqrt ((d : ℝ) - 1)

def H2 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → d % 2 = 1 → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], IsRamanujan G d →
    ∃ σ : V → V → ℝ, IsSigning G σ ∧
      ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G σ)) μ →
        |μ| ≤ 2 * Real.sqrt ((d : ℝ) - 1)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_15591.main := by
  intro hev hodd d hd V _ _ G _ hram
  by_cases hp : d % 2 = 0
  · exact hev d hd hp V G hram
  · exact hodd d hd (by omega) V G hram

end OMA.R_arxiv_2609_15591_R2
