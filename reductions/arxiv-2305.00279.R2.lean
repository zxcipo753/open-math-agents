import OMAStatements.S_arxiv_2305_00279

/-!
# Reduction for arXiv:2305.00279

We decouple the recursive structural characterization of integral Cayley graphs into:
* `H1`: every integral Cayley graph has finite generalized-join depth,
* `H2`: every graph of finite generalized-join depth is an integral Cayley graph.
-/

namespace OMA.R_arxiv_2305_00279_R2

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ G : OMA.S_arxiv_2305_00279.Graph n,
    OMA.S_arxiv_2305_00279.IntegralCayley G →
    ∃ depth : ℕ, OMA.S_arxiv_2305_00279.GeneralizedAtMost depth Set.univ G

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ G : OMA.S_arxiv_2305_00279.Graph n,
    (∃ depth : ℕ, OMA.S_arxiv_2305_00279.GeneralizedAtMost depth Set.univ G) →
    OMA.S_arxiv_2305_00279.IntegralCayley G

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2305_00279.main := by
  intro h1 h2 n hn G
  exact ⟨h1 n hn G, h2 n hn G⟩

end OMA.R_arxiv_2305_00279_R2
