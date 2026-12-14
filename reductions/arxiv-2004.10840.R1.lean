import OMAStatements.S_arxiv_2004_10840
import Mathlib

/-!
# Countable vs Uncountable Unbounded-Family Split of arxiv-2004.10840

Splits the construction of a non-SP-meager union of SP-meager sets indexed by an unbounded
family `U ⊆ ℕ → ℕ` into countable families `U.Countable` and uncountable families `¬ U.Countable`.
-/

namespace OMA.R_arxiv_2004_10840_R1

open Filter OMA.S_arxiv_2004_10840

/-- Countable unbounded families `U`. -/
def H1 : Prop :=
  ∀ U : Set (ℕ → ℕ), U.Countable →
    (¬ ∃ g : ℕ → ℕ, ∀ f ∈ U, ∀ᶠ n in atTop, f n ≤ g n) →
    ∃ A : U → Set (ℕ → Bool), (∀ f, IsSPMeager (A f)) ∧
      ¬ IsSPMeager (⋃ f, A f)

/-- Uncountable unbounded families `U`. -/
def H2 : Prop :=
  ∀ U : Set (ℕ → ℕ), ¬ U.Countable →
    (¬ ∃ g : ℕ → ℕ, ∀ f ∈ U, ∀ᶠ n in atTop, f n ≤ g n) →
    ∃ A : U → Set (ℕ → Bool), (∀ f, IsSPMeager (A f)) ∧
      ¬ IsSPMeager (⋃ f, A f)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2004_10840.main := by
  intro h1 h2 U hunb
  by_cases hc : U.Countable
  · exact h1 U hc hunb
  · exact h2 U hc hunb

end OMA.R_arxiv_2004_10840_R1
