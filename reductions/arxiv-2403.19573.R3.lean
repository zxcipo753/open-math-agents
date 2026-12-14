import OMAStatements.S_arxiv_2403_19573

namespace OMA.R_arxiv_2403_19573_R3

open SimpleGraph OMA.S_arxiv_2403_19573

/-- Trees of the same order with identical principal coefficients are isomorphic. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)),
    G.IsTree → H.IsTree →
    (∀ d : ℕ, principalCoeff G d = principalCoeff H d) →
    Nonempty (G ≃g H)

/-- Trees of different orders cannot have identical principal coefficients. -/
def H2 : Prop :=
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
    m ≠ n → G.IsTree → H.IsTree →
    ¬ (∀ d : ℕ, principalCoeff G d = principalCoeff H d)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2403_19573.main := by
  intro h1 h2 m n G H hG hH hcoeff
  by_cases hmn : m = n
  · subst hmn
    exact h1 m G H hG hH hcoeff
  · exact False.elim (h2 m n G H hmn hG hH hcoeff)

end OMA.R_arxiv_2403_19573_R3
