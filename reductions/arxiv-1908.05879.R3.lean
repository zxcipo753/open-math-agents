import OMAStatements.S_arxiv_1908_05879

/-!
# Reduction for arXiv:1908.05879

We decouple the tree multiset-dimension conjecture into its two independent statements:
* `H1`: universal upper bound `md(T) + diam(T) ≤ |V| + 1` for every finite tree with finite multiset dimension,
* `H2`: existence of a finite tree attaining equality `|V| + 1 ≤ W.card + diam(T)`.
-/

namespace OMA.R_arxiv_1908_05879_R3

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsTree →
    (∃ W : Finset V, OMA.S_arxiv_1908_05879.IsMResolving G W) →
    ∃ W : Finset V, OMA.S_arxiv_1908_05879.IsMResolving G W ∧ W.card + G.diam ≤ Fintype.card V + 1

def H2 : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTree ∧
    (∃ W : Finset (Fin n), OMA.S_arxiv_1908_05879.IsMResolving G W) ∧
    ∀ W : Finset (Fin n), OMA.S_arxiv_1908_05879.IsMResolving G W → n + 1 ≤ W.card + G.diam

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1908_05879.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_1908_05879_R3
