import OMAStatements.S_arxiv_1812_05930
import Mathlib

/-!
# Decoupling Integrality Gap and Polynomial-Time Approximation (arxiv-1812.05930)

Separates the linear-programming integrality gap bound (with additive constant `C₁`)
from the polynomial-time approximation guarantee (with additive constant `C₂`),
unifying them under the common additive constant `C = max C₁ C₂`.
-/

namespace OMA.R_arxiv_1812_05930_R2

open OMA.S_arxiv_1812_05930

/-- Linear-programming integrality gap bound with additive constant `C₁ ≥ 0`. -/
def H1 : Prop :=
  ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (x : Sym2 (Fin n) → ℝ),
      feasible G x →
      ∃ M, inducedMatching G M ∧
        (∑ e ∈ edges G, x e) ≤ ((5 / 8 : ℝ) * degreeBound G + C₁) * M.card

/-- Polynomial-time approximation algorithm with additive constant `C₂ ≥ 0`. -/
def H2 : Prop :=
  ∃ (C₂ : ℝ) (algorithm : List Bool → List Bool), 0 ≤ C₂ ∧
    Nonempty (Turing.TM2ComputableInPolyTime id id algorithm) ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ∃ M, inducedMatching G M ∧ algorithm (graphBits G) = matchingBits M ∧
        ∀ N, inducedMatching G N →
          (N.card : ℝ) ≤ ((5 / 8 : ℝ) * degreeBound G + C₂) * M.card

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1812_05930.main := by
  intro h1 h2
  rcases h1 with ⟨C₁, hC1, hlp⟩
  rcases h2 with ⟨C₂, alg, hC2, hpoly, halg⟩
  refine ⟨max C₁ C₂, alg, le_trans hC1 (le_max_left _ _), hpoly, ?_⟩
  intro n G
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases hlp n G x hx with ⟨M, hM, hbd⟩
    refine ⟨M, hM, le_trans hbd ?_⟩
    have hMnn : (0 : ℝ) ≤ (M.card : ℝ) := Nat.cast_nonneg _
    gcongr
    exact le_max_left C₁ C₂
  · rcases halg n G with ⟨M, hM, hbit, hbd⟩
    refine ⟨M, hM, hbit, fun N hN => le_trans (hbd N hN) ?_⟩
    have hMnn : (0 : ℝ) ≤ (M.card : ℝ) := Nat.cast_nonneg _
    gcongr
    exact le_max_right C₁ C₂

end OMA.R_arxiv_1812_05930_R2
