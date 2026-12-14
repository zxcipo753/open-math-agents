import OMAStatements.S_arxiv_2611_08406
import Mathlib

namespace OMA.R_arxiv_2611_08406_R1

open Manifold OMA.S_arxiv_2611_08406
open scoped Manifold ContDiff BigOperators

/-- Existence of an exotic smooth structure on `ℂP^n` in every even complex dimension `n ≥ 4`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → Even n →
    ∃ (M : Type) (top : TopologicalSpace M),
      letI : TopologicalSpace M := top
      ∃ charts : ChartedSpace (Model n) M,
        letI : ChartedSpace (Model n) M := charts
        IsManifold (𝓡 (2 * n)) ∞ M ∧ Nonempty (M ≃ₜ ↥(projectiveProjections n)) ∧
          ¬ HasStandardSmoothType n M

/-- Existence of an exotic smooth structure on `ℂP^n` in every odd complex dimension `n ≥ 5`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → Odd n →
    ∃ (M : Type) (top : TopologicalSpace M),
      letI : TopologicalSpace M := top
      ∃ charts : ChartedSpace (Model n) M,
        letI : ChartedSpace (Model n) M := charts
        IsManifold (𝓡 (2 * n)) ∞ M ∧ Nonempty (M ≃ₜ ↥(projectiveProjections n)) ∧
          ¬ HasStandardSmoothType n M

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_08406.main := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hn he
  · exact h2 n hn ho

end OMA.R_arxiv_2611_08406_R1
