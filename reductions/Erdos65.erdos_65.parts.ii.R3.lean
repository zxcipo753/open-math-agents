import FormalConjectures.ErdosProblems.«65»

/-!
# Bipartite vs. Non-Bipartite Host-Graph Split for Erdős Problem 65(ii) (`R3`)

Splits `Erdos65.erdos_65.parts.ii` according to whether the host graph `G` is bipartite
(`G.IsBipartite`, `H1`) or non-bipartite (`¬ G.IsBipartite`, `H2`).
-/

namespace OMA.R_Erdos65_erdos_65_parts_ii_R3

open SimpleGraph

/-- Bipartite host-graph regime of Erdős Problem 65(ii). -/
def H1 : Prop :=
  ∀ (k : ℝ), 0 < k →
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
      G.IsBipartite → 0 < n → Fintype.card V = n → (G.edgeSet.ncard : ℝ) = k * n →
      ∀ (A B : Type) [Fintype A] [Fintype B],
        Fintype.card (A ⊕ B) = n →
        ((completeBipartiteGraph A B).edgeSet.ncard : ℝ) = k * n →
        (∑ᶠ a ∈ (completeBipartiteGraph A B).cycleLengths, (1 : ℝ) / a) ≤
          (∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a)

/-- Non-bipartite host-graph regime of Erdős Problem 65(ii). -/
def H2 : Prop :=
  ∀ (k : ℝ), 0 < k →
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
      ¬ G.IsBipartite → 0 < n → Fintype.card V = n → (G.edgeSet.ncard : ℝ) = k * n →
      ∀ (A B : Type) [Fintype A] [Fintype B],
        Fintype.card (A ⊕ B) = n →
        ((completeBipartiteGraph A B).edgeSet.ncard : ℝ) = k * n →
        (∑ᶠ a ∈ (completeBipartiteGraph A B).cycleLengths, (1 : ℝ) / a) ≤
          (∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a)

theorem main : H1 → H2 → type_of% @Erdos65.erdos_65.parts.ii := by
  intro h1 h2 k hk n V _ G hn hcard hedge A B _ _ hAB hABe
  by_cases hbip : G.IsBipartite
  · exact h1 k hk n V G hbip hn hcard hedge A B hAB hABe
  · exact h2 k hk n V G hbip hn hcard hedge A B hAB hABe

end OMA.R_Erdos65_erdos_65_parts_ii_R3
