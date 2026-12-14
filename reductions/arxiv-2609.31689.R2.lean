import OMAStatements.S_arxiv_2609_31689

/-!
Reduction R2 for `arxiv-2609.31689`.

Splits non-existence of minimum spherical 4-designs of size `d(d+3)/2 + 2` for `d ≥ 4` by
dimension parity:
* `H1`: even dimensions `d ≥ 4`;
* `H2`: odd dimensions `d ≥ 5`.
-/

namespace OMA.R_arxiv_2609_31689_R2

open OMA.S_arxiv_2609_31689

/-- Non-existence of size `d(d+3)/2 + 2` spherical 4-designs in even dimensions `d ≥ 4`. -/
def H1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → Even d → ¬ ∃ X : Finset (Fin d → ℝ),
    X.card = d * (d + 3) / 2 + 2 ∧ IsSphericalFourDesign X

/-- Non-existence of size `d(d+3)/2 + 2` spherical 4-designs in odd dimensions `d ≥ 5`. -/
def H2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → Odd d → ¬ ∃ X : Finset (Fin d → ℝ),
    X.card = d * (d + 3) / 2 + 2 ∧ IsSphericalFourDesign X

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_31689.main := by
  intro h1 h2 d hd
  rcases Nat.even_or_odd d with hev | hodd
  · exact h1 d hd hev
  · exact h2 d hd hodd

end OMA.R_arxiv_2609_31689_R2
