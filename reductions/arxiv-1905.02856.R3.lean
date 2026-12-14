import OMAStatements.S_arxiv_1905_02856

/-!
Reduction R2 for `arxiv-1905.02856`.

Splits the MaxCut surplus bound for `H`-free `d`-degenerate graphs by order parity of `H`:
* `H1`: forbidden subgraphs `H` of even order;
* `H2`: forbidden subgraphs `H` of odd order.
-/

namespace OMA.R_arxiv_1905_02856_R3

open OMA.S_arxiv_1905_02856

/-- MaxCut surplus bound when the forbidden subgraph `H` has even order. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Even (Fintype.card W) →
    ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ),
        1 ≤ d → 1 ≤ G.edgeSet.ncard → IsDegenerate G d → ¬ ContainsSubgraph G H →
        ∃ side : V → Bool,
          (1 / 2 + c / Real.sqrt (d : ℝ)) * (G.edgeSet.ncard : ℝ) ≤
            (cutSize G side : ℝ)

/-- MaxCut surplus bound when the forbidden subgraph `H` has odd order. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Odd (Fintype.card W) →
    ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ),
        1 ≤ d → 1 ≤ G.edgeSet.ncard → IsDegenerate G d → ¬ ContainsSubgraph G H →
        ∃ side : V → Bool,
          (1 / 2 + c / Real.sqrt (d : ℝ)) * (G.edgeSet.ncard : ℝ) ≤
            (cutSize G side : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1905_02856.main := by
  intro h1 h2 W _ H
  rcases Nat.even_or_odd (Fintype.card W) with hev | hodd
  · exact h1 W H hev
  · exact h2 W H hodd

end OMA.R_arxiv_1905_02856_R3
