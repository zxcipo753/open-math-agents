import OMAStatements.S_arxiv_1804_09847

namespace OMA.R_arxiv_1804_09847_R2

open OMA.S_arxiv_1804_09847
open Polynomial
open scoped Classical

def H1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Fintype.card K % 4 = 1 →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ D₀ : K[X], IsInH n D₀ ∧ (∀ D : K[X], IsInH n D → L1 D ≤ L1 D₀) ∧
        |L1 D₀ - Real.exp Real.eulerMascheroniConstant * logPlusLogLog K n| ≤ C

def H2 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Fintype.card K % 4 = 1 →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ D₀ : K[X], IsInH n D₀ ∧ (∀ D : K[X], IsInH n D → L1 D₀ ≤ L1 D) ∧
        ∃ c : ℝ, |c| ≤ C ∧
          L1 D₀ = zetaA2 K * Real.exp (-Real.eulerMascheroniConstant) *
            (logPlusLogLog K n + c)⁻¹

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1804_09847.main := by
  intro hhi hlo K _ _ hK
  rcases hhi K hK with ⟨C₁, N₁, h1⟩
  rcases hlo K hK with ⟨C₂, N₂, h2⟩
  refine ⟨max C₁ C₂, max N₁ N₂, fun n hn => ?_⟩
  rcases h1 n (le_trans (le_max_left N₁ N₂) hn) with ⟨D₁, hD₁, hmax, hbd₁⟩
  rcases h2 n (le_trans (le_max_right N₁ N₂) hn) with ⟨D₂, hD₂, hmin, c, hc, heq⟩
  exact ⟨⟨D₁, hD₁, hmax, le_trans hbd₁ (le_max_left C₁ C₂)⟩,
    ⟨D₂, hD₂, hmin, c, le_trans hc (le_max_right C₁ C₂), heq⟩⟩

end OMA.R_arxiv_1804_09847_R2
