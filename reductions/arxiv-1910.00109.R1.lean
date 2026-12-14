import OMAStatements.S_arxiv_1910_00109
import Mathlib

namespace OMA.R_arxiv_1910_00109_R1

open OMA.S_arxiv_1910_00109

/-- Left-endpoint band confinement: for the standard-form interval decomposition of the
polynomial Ulam sequence `U`, there exist `period > 0`, `upper`, and `lower` such that the
left endpoints eventually lie in the prescribed bands for every `ε > 0`. -/
def H1 : Prop :=
  ∀ (U : Set LinearForm) (left right : ℕ → LinearForm), isUlam U →
    standardForm U left right →
    ∃ period upper lower : ℝ, 0 < period ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, inBands period upper lower ε (left i)

/-- Right-endpoint band confinement: any positive period and band cutoffs confining the left
endpoints of the standard-form intervals of `U` also eventually confine the right endpoints. -/
def H2 : Prop :=
  ∀ (U : Set LinearForm) (left right : ℕ → LinearForm), isUlam U →
    standardForm U left right →
    ∀ period upper lower : ℝ, 0 < period →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, inBands period upper lower ε (left i)) →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, inBands period upper lower ε (right i)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1910_00109.main := by
  intro h1 h2 U left right hU hstd
  rcases h1 U left right hU hstd with ⟨period, upper, lower, hper, hL⟩
  have hR := h2 U left right hU hstd period upper lower hper hL
  refine ⟨period, upper, lower, hper, fun ε hε => ?_⟩
  rcases hL ε hε with ⟨N₁, hN₁⟩
  rcases hR ε hε with ⟨N₂, hN₂⟩
  exact ⟨max N₁ N₂, fun i hi =>
    ⟨hN₁ i (le_trans (le_max_left N₁ N₂) hi), hN₂ i (le_trans (le_max_right N₁ N₂) hi)⟩⟩

end OMA.R_arxiv_1910_00109_R1
