import OMAStatements.S_arxiv_2502_16202

namespace OMA.R_arxiv_2502_16202_R1

open OMA.S_arxiv_2502_16202

/-- Thin-set model conjecture for length-one cubic polynomials. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], (∃ z : K, z ^ 2 = (-3 : K)) →
    ∀ (f : Polynomial K), OfClass f .lengthOne → ∀ n : ℕ, 2 ≤ n →
      ∃ T : Set K, IsThin T ∧ ∀ t : K, t ∉ T → FollowsModel f .lengthOne n t

/-- Thin-set model conjecture for length-two cubic polynomials. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], (∃ z : K, z ^ 2 = (-3 : K)) →
    ∀ (f : Polynomial K), OfClass f .lengthTwo → ∀ n : ℕ, 2 ≤ n →
      ∃ T : Set K, IsThin T ∧ ∀ t : K, t ∉ T → FollowsModel f .lengthTwo n t

/-- Thin-set model conjecture for co-critical cubic polynomials. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], (∃ z : K, z ^ 2 = (-3 : K)) →
    ∀ (f : Polynomial K), OfClass f .coCritical → ∀ n : ℕ, 2 ≤ n →
      ∃ T : Set K, IsThin T ∧ ∀ t : K, t ∉ T → FollowsModel f .coCritical n t

/-- Thin-set model conjecture for length-three cubic polynomials. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], (∃ z : K, z ^ 2 = (-3 : K)) →
    ∀ (f : Polynomial K), OfClass f .lengthThree → ∀ n : ℕ, 2 ≤ n →
      ∃ T : Set K, IsThin T ∧ ∀ t : K, t ∉ T → FollowsModel f .lengthThree n t

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2502_16202.main := by
  intro h1 h2 h3 h4 K _ _ h3' f c hfc n hn
  cases c with
  | lengthOne => exact h1 K h3' f hfc n hn
  | lengthTwo => exact h2 K h3' f hfc n hn
  | coCritical => exact h3 K h3' f hfc n hn
  | lengthThree => exact h4 K h3' f hfc n hn

end OMA.R_arxiv_2502_16202_R1
