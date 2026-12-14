import OMAStatements.S_arxiv_2604_01061
import Mathlib

/-!
# Dimensional Split for Hyperplane-Arrangement Chamber Isoperimetry (arxiv-2604.01061)

Separates the chamber-boundary isoperimetric inequality for general-position hyperplane
arrangements in `ℝ^d` into 1D line partitions (`d = 1`), planar line arrangements (`d = 2`),
and higher-dimensional hyperplane arrangements (`3 ≤ d`).
-/

namespace OMA.R_arxiv_2604_01061_R4

open OMA.S_arxiv_2604_01061

/-- One-dimensional point arrangements (`d = 1`). -/
def H1 : Prop :=
  ∀ (n : ℕ) (normal : Fin n → Fin 1 → ℝ) (offset : Fin n → ℝ),
    GeneralPosition normal offset →
    ∀ selected : Finset (Fin n → Bool), selected ⊆ chambers normal offset →
      2 * selected.card ≤ (chambers normal offset).card →
      ∀ k : ℝ, 0 ≤ k →
        (selected.card : ℝ) = binomialSum k 2 →
        binomialSum k 1 ≤ (boundaryCard (chambers normal offset) selected : ℝ)

/-- Planar line arrangements (`d = 2`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ),
    GeneralPosition normal offset →
    ∀ selected : Finset (Fin n → Bool), selected ⊆ chambers normal offset →
      2 * selected.card ≤ (chambers normal offset).card →
      ∀ k : ℝ, 1 ≤ k →
        (selected.card : ℝ) = binomialSum k 3 →
        binomialSum k 2 ≤ (boundaryCard (chambers normal offset) selected : ℝ)

/-- Higher-dimensional hyperplane arrangements (`3 ≤ d`). -/
def H3 : Prop :=
  ∀ (d n : ℕ), 3 ≤ d →
    ∀ (normal : Fin n → Fin d → ℝ) (offset : Fin n → ℝ),
      GeneralPosition normal offset →
      ∀ selected : Finset (Fin n → Bool), selected ⊆ chambers normal offset →
        2 * selected.card ≤ (chambers normal offset).card →
        ∀ k : ℝ, (d : ℝ) - 1 ≤ k →
          (selected.card : ℝ) = binomialSum k (d + 1) →
          binomialSum k d ≤ (boundaryCard (chambers normal offset) selected : ℝ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2604_01061.main := by
  intro h1 h2 h3 d n hd normal offset hgp sel hsub hhalf k hk hcard
  by_cases hd1 : d = 1
  · subst hd1
    exact h1 n normal offset hgp sel hsub hhalf k (by norm_num at hk; exact hk) hcard
  · by_cases hd2 : d = 2
    · subst hd2
      exact h2 n normal offset hgp sel hsub hhalf k (by norm_num at hk; exact hk) hcard
    · exact h3 d n (by omega) normal offset hgp sel hsub hhalf k hk hcard

end OMA.R_arxiv_2604_01061_R4
