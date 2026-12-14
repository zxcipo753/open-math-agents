import OMAStatements.S_arxiv_2307_04741

namespace OMA.R_arxiv_2307_04741_R1

open OMA.S_arxiv_2307_04741
open Filter
open scoped BigOperators Topology

def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ 2 → ∀ (G : Type) [AddCommGroup G] [Finite G],
    (∃ j : ℕ, Nat.card G = p ^ j) →
    Tendsto (fun n => classProbability false n p G)
      atTop (𝓝 (cohenLenstraWeight p G))

def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (G : Type) [AddCommGroup G] [Finite G],
    (∃ j : ℕ, Nat.card G = p ^ j) →
    Tendsto (fun n => classProbability true n p G)
      atTop (𝓝 (cohenLenstraWeight p G))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2307_04741.main := by
  intro hfalse htrue p hp G _ _ hG
  exact ⟨fun hp2 => hfalse p hp hp2 G hG, htrue p hp G hG⟩

end OMA.R_arxiv_2307_04741_R1
