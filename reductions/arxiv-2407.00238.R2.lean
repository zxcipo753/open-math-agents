import OMAStatements.S_arxiv_2407_00238
import Mathlib

/-!
# Family and Chirality Decomposition for Pretzel-Link Braid Indices (arxiv-2407.00238)

Separates the braid-index formulas for the larger and exceptional pretzel families and their
mirrors into four independent statements, simplifying `1 + (a ++ [2, 1]).sum` to `a.sum + 4`.
-/

namespace OMA.R_arxiv_2407_00238_R2

open OMA.S_arxiv_2407_00238

/-- Braid index `2 + a.sum` for the larger pretzel family. -/
def H1 : Prop :=
  ∀ (m : ℕ) (a : List ℕ), 1 < m → (∀ k ∈ a, 1 < k) → (∃ k ∈ a, k ≤ m) →
    AllBraidIndex (largerFamily m a) (2 + a.sum)

/-- Braid index `2 + a.sum` for the mirror of the larger pretzel family. -/
def H2 : Prop :=
  ∀ (m : ℕ) (a : List ℕ), 1 < m → (∀ k ∈ a, 1 < k) → (∃ k ∈ a, k ≤ m) →
    AllBraidIndex (mirrorStrips (largerFamily m a)) (2 + a.sum)

/-- Braid index `a.sum + 4` for the exceptional pretzel family. -/
def H3 : Prop :=
  ∀ a : List ℕ, (∀ k ∈ a, 2 ≤ k) →
    AllBraidIndex (exceptionalFamily a) (a.sum + 4)

/-- Braid index `a.sum + 4` for the mirror of the exceptional pretzel family. -/
def H4 : Prop :=
  ∀ a : List ℕ, (∀ k ∈ a, 2 ≤ k) →
    AllBraidIndex (mirrorStrips (exceptionalFamily a)) (a.sum + 4)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2407_00238.main := by
  intro h1 h2 h3 h4
  refine ⟨fun m a hm ha hex => ⟨h1 m a hm ha hex, h2 m a hm ha hex⟩, fun a ha => ?_⟩
  have hsum : 1 + (a ++ [2, 1]).sum = a.sum + 4 := by
    simp only [List.sum_append, List.sum_cons, List.sum_nil]
    omega
  rw [hsum]
  exact ⟨h3 a ha, h4 a ha⟩

end OMA.R_arxiv_2407_00238_R2
