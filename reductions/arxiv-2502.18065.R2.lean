import OMAStatements.S_arxiv_2502_18065
import Mathlib

/-!
# Forward and Converse Split of Flip-Width vs Merge-Width Equivalence (arxiv-2502.18065)

Splits the equivalence between bounded flip-width and bounded merge-width for graph classes
into its forward implication (`→`) and converse implication (`←`).
-/

namespace OMA.R_arxiv_2502_18065_R2

open OMA.S_arxiv_2502_18065

/-- Bounded flip-width implies bounded merge-width. -/
def H1 : Prop :=
  ∀ C : (n : ℕ) → SimpleGraph (Fin (n + 1)) → Prop,
    (∀ r : ℕ, ∃ k : ℕ, ∀ n G, C n G → HasFlipWidth G r k) →
      (∀ r : ℕ, ∃ k : ℕ, ∀ n G, C n G → HasMergeWidth G r k)

/-- Bounded merge-width implies bounded flip-width. -/
def H2 : Prop :=
  ∀ C : (n : ℕ) → SimpleGraph (Fin (n + 1)) → Prop,
    (∀ r : ℕ, ∃ k : ℕ, ∀ n G, C n G → HasMergeWidth G r k) →
      (∀ r : ℕ, ∃ k : ℕ, ∀ n G, C n G → HasFlipWidth G r k)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2502_18065.main := by
  intro h1 h2 C
  exact ⟨h1 C, h2 C⟩

end OMA.R_arxiv_2502_18065_R2
