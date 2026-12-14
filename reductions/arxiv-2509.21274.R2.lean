import OMAStatements.S_arxiv_2509_21274

namespace OMA.R_arxiv_2509_21274_R2

open OMA.S_arxiv_2509_21274

/-- Crossing-number vs arc-index inequality for zero Turaev-genus prime non-split links. -/
def H1 : Prop :=
  ∀ (n : ℕ) (P : PolygonalLink n), P.embedded →
    NonSplit P.carrier → Prime P.carrier → twiceTuraevGenus P.carrier = 0 →
    (crossingNumber P.carrier : ℤ) + 2 - (arcIndex P.carrier : ℤ) ≥ 0

/-- Crossing-number vs arc-index inequality for nonzero Turaev-genus prime non-split links. -/
def H2 : Prop :=
  ∀ (n : ℕ) (P : PolygonalLink n), P.embedded →
    NonSplit P.carrier → Prime P.carrier → twiceTuraevGenus P.carrier ≠ 0 →
    (crossingNumber P.carrier : ℤ) + 2 - (arcIndex P.carrier : ℤ) ≥
      twiceTuraevGenus P.carrier

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2509_21274.main := by
  intro h1 h2 n P hemb hns hpr
  by_cases hg : twiceTuraevGenus P.carrier = 0
  · rw [hg]
    exact h1 n P hemb hns hpr hg
  · exact h2 n P hemb hns hpr hg

end OMA.R_arxiv_2509_21274_R2
