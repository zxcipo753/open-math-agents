import OMAStatements.S_arxiv_2607_05997

/-!
Reduction R2 for `arxiv-2607.05997`.

Decouples the cyclicity threshold equivalence in Dirichlet-type spaces into:
* `H1`: necessity (`IsCyclic α P → α ≤ (2n - (m - 1)) / 2`);
* `H2`: sufficiency (`α ≤ (2n - (m - 1)) / 2 → IsCyclic α P`).
-/

namespace OMA.R_arxiv_2607_05997_R2

open OMA.S_arxiv_2607_05997
open scoped BigOperators ContDiff

/-- Forward direction: cyclicity of `P` in `D_α` forces `α ≤ (2n - (m - 1)) / 2`. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (α : ℝ) (P : Polynomial n), 2 ≤ m → m ≤ n →
    (∀ x : RealCoordinates n, ‖x‖ < 1 → evaluate P x ≠ 0) →
    let boundaryZeros : Set (RealCoordinates n) := {x | ‖x‖ = 1 ∧ evaluate P x = 0}
    ContainsPatch boundaryZeros (m - 1) →
    (∀ d : ℕ, m - 1 < d → ¬ ContainsPatch boundaryZeros d) →
    IsCyclic α P → α ≤ (2 * (n : ℝ) - ((m - 1 : ℕ) : ℝ)) / 2

/-- Reverse direction: `α ≤ (2n - (m - 1)) / 2` implies cyclicity of `P` in `D_α`. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (α : ℝ) (P : Polynomial n), 2 ≤ m → m ≤ n →
    (∀ x : RealCoordinates n, ‖x‖ < 1 → evaluate P x ≠ 0) →
    let boundaryZeros : Set (RealCoordinates n) := {x | ‖x‖ = 1 ∧ evaluate P x = 0}
    ContainsPatch boundaryZeros (m - 1) →
    (∀ d : ℕ, m - 1 < d → ¬ ContainsPatch boundaryZeros d) →
    α ≤ (2 * (n : ℝ) - ((m - 1 : ℕ) : ℝ)) / 2 → IsCyclic α P

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2607_05997.main := by
  intro h1 h2 n m α P hm hmn hnz
  dsimp only
  intro hcp hmax
  exact ⟨h1 n m α P hm hmn hnz hcp hmax, h2 n m α P hm hmn hnz hcp hmax⟩

end OMA.R_arxiv_2607_05997_R2
