import FormalConjectures.OpenQuantumProblems.«23»
import Mathlib

/-!
# Welch-Bound Upper-Overlap and Rigidity Reduction for Dimension-72 SIC-POVMs (OpenQuantumProblem23.hasSICPOVM_72)

Reduces the existence of a dimension-72 SIC-POVM to two independent geometric statements:
existence of `72^2` normalized vectors in `ℂ^72` whose pairwise squared overlaps are
bounded above by the Welch threshold `(72 + 1)⁻¹` (`H1`), and Welch-bound equality
rigidity forcing every pairwise squared overlap to be bounded below by `(72 + 1)⁻¹` (`H2`).
-/

namespace OMA.R_OpenQuantumProblem23_hasSICPOVM_72_R2

open OpenQuantumProblem23

/-- Existence of `72^2` normalized vectors in `ℂ^72` with pairwise squared overlap at most `(72 + 1)⁻¹`. -/
def H1 : Prop :=
  ∃ Φ : Fin (72 ^ 2) → StateVector 72,
    (∀ i, IsNormalized (Φ i)) ∧
    Pairwise (fun i j => overlapSq (Φ i) (Φ j) ≤ sicOverlapSq 72)

/-- Welch-bound rigidity: any `72^2` unit vectors with all pairwise squared overlaps `≤ (72 + 1)⁻¹` satisfy the matching lower bound. -/
def H2 : Prop :=
  ∀ Φ : Fin (72 ^ 2) → StateVector 72,
    (∀ i, IsNormalized (Φ i)) →
    Pairwise (fun i j => overlapSq (Φ i) (Φ j) ≤ sicOverlapSq 72) →
    Pairwise (fun i j => sicOverlapSq 72 ≤ overlapSq (Φ i) (Φ j))

theorem main : H1 → H2 → type_of% @OpenQuantumProblem23.hasSICPOVM_72 := by
  intro h1 h2
  rcases h1 with ⟨Φ, hnorm, hle⟩
  have hge := h2 Φ hnorm hle
  exact ⟨Φ, hnorm, fun i j hij => le_antisymm (hle hij) (hge hij)⟩

end OMA.R_OpenQuantumProblem23_hasSICPOVM_72_R2
