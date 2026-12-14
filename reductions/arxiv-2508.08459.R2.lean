import OMAStatements.S_arxiv_2508_08459

namespace OMA.R_arxiv_2508_08459_R2

open Filter OMA.S_arxiv_2508_08459
open scoped Topology

/-- Ergodic limit for the empty cylinder (k = 0). -/
def H1 : Prop :=
  ∀ p : Bool → Bool → ℝ,
    (∀ a b, 0 ≤ p a b ∧ p a b ≤ 1) →
    (∀ b, 0 < p false b ∧ p true b < 1) →
    ∀ (pattern : Config 0), ∃ limit : ℝ,
      ∀ initial : ℕ → Bool, ∃ probability : ℝ → ℝ,
        (∀ t : ℝ, 0 ≤ t →
          Tendsto (cylinderProbability p pattern initial t) atTop (𝓝 (probability t))) ∧
        Tendsto probability atTop (𝓝 limit)

/-- Ergodic limit for nonempty cylinder patterns (k >= 1). -/
def H2 : Prop :=
  ∀ p : Bool → Bool → ℝ,
    (∀ a b, 0 ≤ p a b ∧ p a b ≤ 1) →
    (∀ b, 0 < p false b ∧ p true b < 1) →
    ∀ (k : ℕ) (pattern : Config k), 1 ≤ k → ∃ limit : ℝ,
      ∀ initial : ℕ → Bool, ∃ probability : ℝ → ℝ,
        (∀ t : ℝ, 0 ≤ t →
          Tendsto (cylinderProbability p pattern initial t) atTop (𝓝 (probability t))) ∧
        Tendsto probability atTop (𝓝 limit)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2508_08459.main := by
  intro h1 h2 p hp1 hp2 k pattern
  by_cases hk : k = 0
  · subst hk
    exact h1 p hp1 hp2 pattern
  · exact h2 p hp1 hp2 k pattern (by omega)

end OMA.R_arxiv_2508_08459_R2
