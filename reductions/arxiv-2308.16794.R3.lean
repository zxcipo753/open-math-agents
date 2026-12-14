import OMAStatements.S_arxiv_2308_16794

namespace OMA.R_arxiv_2308_16794_R3

open Filter OMA.S_arxiv_2308_16794
open scoped Topology

/-- Exact value of the sharp stability infimum for the fractional Sobolev inequality. -/
def H1 : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 / 2 →
    sInf {q : ℝ | ∃ f : ℝ → ℝ, Admissible s f ∧ q = quotient s f} = 4 * s / (3 + 2 * s)

/-- Minimizing sequences of normalized functions converge to the bubble manifold. -/
def H2 : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 / 2 →
    ∀ f : ℕ → ℝ → ℝ,
      (∀ n, Admissible s (f n) ∧ energy s (f n) = 1) →
      Tendsto (fun n => quotient s (f n)) atTop (𝓝 (4 * s / (3 + 2 * s))) →
      Tendsto (fun n => distanceSquared s (f n)) atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2308_16794.main := by
  intro h1 h2 s hs0 hs1
  exact ⟨h1 s hs0 hs1, h2 s hs0 hs1⟩

end OMA.R_arxiv_2308_16794_R3
