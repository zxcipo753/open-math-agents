import OMAStatements.S_arxiv_1909_04872

namespace OMA.R_arxiv_1909_04872_R2

open OMA.S_arxiv_1909_04872
open MeasureTheory Set
open scoped ENNReal ContDiff InnerProductSpace

def H1 : Prop :=
  ∀ (Ω : Set (Space 2)), IsC2Domain Ω →
    ∀ (γ : ℝ), γ ∈ Ioo (0 : ℝ) 1 → ∀ f : Space 2 → ℝ → ℝ,
    ReactionHypotheses Ω f → sInf (admissible Ω f γ) ∉ admissible Ω f γ

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (Ω : Set (Space n)), IsC2Domain Ω →
    ∀ (γ : ℝ), γ ∈ Ioo (0 : ℝ) 1 → ∀ f : Space n → ℝ → ℝ,
    ReactionHypotheses Ω f → sInf (admissible Ω f γ) ∉ admissible Ω f γ

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1909_04872.main := by
  intro hn2 hn3 n hn Ω hΩ γ hγ f hf
  by_cases h2 : n = 2
  · subst h2
    exact hn2 Ω hΩ γ hγ f hf
  · exact hn3 n (by omega) Ω hΩ γ hγ f hf

end OMA.R_arxiv_1909_04872_R2
