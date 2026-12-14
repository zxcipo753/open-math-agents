import FormalConjectures.OpenQuantumProblems.«23»
import Mathlib

/-!
# Welch-Bound Upper-Overlap and Rigidity Reduction for Dimension-58 SIC-POVMs (OpenQuantumProblem23.hasSICPOVM_58)

Reduces the existence of a dimension-58 SIC-POVM to two independent geometric statements:
existence of `58^2` normalized vectors in `ℂ^58` whose pairwise squared overlaps are
bounded above by the Welch threshold `(58 + 1)⁻¹` (`H1`), and Welch-bound equality
rigidity forcing every pairwise squared overlap to be bounded below by `(58 + 1)⁻¹` (`H2`).
-/

namespace OMA.R_OpenQuantumProblem23_hasSICPOVM_58_R3

open OpenQuantumProblem23

/-- Existence of `58^2` normalized vectors in `ℂ^58` with pairwise squared overlap at most `(58 + 1)⁻¹`. -/
def H1 : Prop :=
  ∃ Φ : Fin (58 ^ 2) → StateVector 58,
    (∀ i, IsNormalized (Φ i)) ∧
    Pairwise (fun i j => overlapSq (Φ i) (Φ j) ≤ sicOverlapSq 58)

/-- Welch-bound rigidity: any `58^2` unit vectors with all pairwise squared overlaps `≤ (58 + 1)⁻¹` satisfy the matching lower bound. -/
def H2 : Prop :=
  ∀ Φ : Fin (58 ^ 2) → StateVector 58,
    (∀ i, IsNormalized (Φ i)) →
    Pairwise (fun i j => overlapSq (Φ i) (Φ j) ≤ sicOverlapSq 58) →
    Pairwise (fun i j => sicOverlapSq 58 ≤ overlapSq (Φ i) (Φ j))

theorem main : H1 → H2 → type_of% @OpenQuantumProblem23.hasSICPOVM_58 := by
  intro h1 h2
  rcases h1 with ⟨Φ, hnorm, hle⟩
  have hge := h2 Φ hnorm hle
  exact ⟨Φ, hnorm, fun i j hij => le_antisymm (hle hij) (hge hij)⟩

end OMA.R_OpenQuantumProblem23_hasSICPOVM_58_R3
