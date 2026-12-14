import OMAStatements.S_arxiv_2105_04673

/-!
# Reduction for arXiv:2105.04673

We split binary avoidability of nonempty doubled squarefree patterns `p` by length parity:
* `H1`: even-length doubled squarefree patterns,
* `H2`: odd-length doubled squarefree patterns.
-/

namespace OMA.R_arxiv_2105_04673_R3

def H1 : Prop :=
  ∀ p : List ℕ, p ≠ [] → Even p.length →
    OMA.S_arxiv_2105_04673.IsDoubled p → OMA.S_arxiv_2105_04673.SquareFree p →
    ∃ w : ℕ → Fin 2, OMA.S_arxiv_2105_04673.Avoids w p

def H2 : Prop :=
  ∀ p : List ℕ, p ≠ [] → Odd p.length →
    OMA.S_arxiv_2105_04673.IsDoubled p → OMA.S_arxiv_2105_04673.SquareFree p →
    ∃ w : ℕ → Fin 2, OMA.S_arxiv_2105_04673.Avoids w p

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2105_04673.main := by
  intro h1 h2 p hne hd hsf
  rcases Nat.even_or_odd p.length with hev | hodd
  · exact h1 p hne hev hd hsf
  · exact h2 p hne hodd hd hsf

end OMA.R_arxiv_2105_04673_R3
