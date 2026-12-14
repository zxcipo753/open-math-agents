import OMAStatements.S_arxiv_2307_04741

namespace OMA.R_arxiv_2307_04741_R2

open Filter OMA.S_arxiv_2307_04741
open scoped Topology

/-- Cohen-Lenstra convergence for the first random complex model at odd primes. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ 2 → ∀ (G : Type) [AddCommGroup G] [Finite G],
    (∃ j : ℕ, Nat.card G = p ^ j) →
    Tendsto (fun n => classProbability false n p G) atTop (𝓝 (cohenLenstraWeight p G))

/-- Cohen-Lenstra convergence for the second random complex model at all primes. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (G : Type) [AddCommGroup G] [Finite G],
    (∃ j : ℕ, Nat.card G = p ^ j) →
    Tendsto (fun n => classProbability true n p G) atTop (𝓝 (cohenLenstraWeight p G))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2307_04741.main := by
  intro h1 h2 p hp G _ _ hG
  exact ⟨fun hp2 => h1 p hp hp2 G hG, h2 p hp G hG⟩

end OMA.R_arxiv_2307_04741_R2
