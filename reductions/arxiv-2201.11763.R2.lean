import OMAStatements.S_arxiv_2201_11763

/-!
# Reduction for arXiv:2201.11763

We split the directed-tree chromatic quasisymmetric reconstruction conjecture by order `n`:
* `H1`: small trees `n ≤ 2`,
* `H2`: trees with `3 ≤ n` vertices.
-/

namespace OMA.R_arxiv_2201_11763_R2

def H1 : Prop :=
  ∀ (n m : ℕ), n ≤ 2 → ∀ (D : Fin n → Fin n → Prop) (E : Fin m → Fin m → Prop),
    OMA.S_arxiv_2201_11763.IsDirTree D → OMA.S_arxiv_2201_11763.IsDirTree E →
    (∀ N : ℕ, OMA.S_arxiv_2201_11763.chromQuasi D N = OMA.S_arxiv_2201_11763.chromQuasi E N) →
    ∃ e : Fin n ≃ Fin m, ∀ u v, D u v ↔ E (e u) (e v)

def H2 : Prop :=
  ∀ (n m : ℕ), 3 ≤ n → ∀ (D : Fin n → Fin n → Prop) (E : Fin m → Fin m → Prop),
    OMA.S_arxiv_2201_11763.IsDirTree D → OMA.S_arxiv_2201_11763.IsDirTree E →
    (∀ N : ℕ, OMA.S_arxiv_2201_11763.chromQuasi D N = OMA.S_arxiv_2201_11763.chromQuasi E N) →
    ∃ e : Fin n ≃ Fin m, ∀ u v, D u v ↔ E (e u) (e v)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2201_11763.main := by
  intro h1 h2 n m D E hD hE hq
  by_cases hn : n ≤ 2
  · exact h1 n m hn D E hD hE hq
  · exact h2 n m (by omega) D E hD hE hq

end OMA.R_arxiv_2201_11763_R2
