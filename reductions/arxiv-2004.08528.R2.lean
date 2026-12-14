import OMAStatements.S_arxiv_2004_08528

/-!
# Reduction for arXiv:2004.08528

We split maximal 3-degenerate planar graph subdivisions by degree threshold `d`:
* `H1`: small thresholds `1 ≤ d ≤ 3` (where `H` is a subgraph of `K_4`),
* `H2`: general thresholds `4 ≤ d`.
-/

namespace OMA.R_arxiv_2004_08528_R2

def H1 : Prop :=
  ∀ (d : ℕ), 1 ≤ d → d ≤ 3 → ∀ H : SimpleGraph (Fin (d + 1)),
    OMA.S_arxiv_2004_08528.IsPlanar H → OMA.S_arxiv_2004_08528.IsThreeDegenerate H →
    (∀ H' : SimpleGraph (Fin (d + 1)), H ≤ H' → OMA.S_arxiv_2004_08528.IsThreeDegenerate H' → H' = H) →
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      (∀ v : V, d ≤ (G.neighborSet v).ncard) → OMA.S_arxiv_2004_08528.ContainsSubdivision G H

def H2 : Prop :=
  ∀ (d : ℕ), 4 ≤ d → ∀ H : SimpleGraph (Fin (d + 1)),
    OMA.S_arxiv_2004_08528.IsPlanar H → OMA.S_arxiv_2004_08528.IsThreeDegenerate H →
    (∀ H' : SimpleGraph (Fin (d + 1)), H ≤ H' → OMA.S_arxiv_2004_08528.IsThreeDegenerate H' → H' = H) →
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      (∀ v : V, d ≤ (G.neighborSet v).ncard) → OMA.S_arxiv_2004_08528.ContainsSubdivision G H

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2004_08528.main := by
  intro h1 h2 d hd H hpl hdeg hmax V _ _ G hmin
  by_cases hd3 : d ≤ 3
  · exact h1 d hd hd3 H hpl hdeg hmax V G hmin
  · exact h2 d (by omega) H hpl hdeg hmax V G hmin

end OMA.R_arxiv_2004_08528_R2
