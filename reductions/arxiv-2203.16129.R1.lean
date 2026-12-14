import OMAStatements.S_arxiv_2203_16129

/-!
Reduction R1 for `arxiv-2203.16129`.

Splits Hamada's `p`-rank lower bound for projective planes of prime-power order `p^h` into:
* `H1`: binary characteristic `p = 2`;
* `H2`: odd prime characteristics `p > 2`.
-/

namespace OMA.R_arxiv_2203_16129_R1

open OMA.S_arxiv_2203_16129

/-- Incidence `2`-rank lower bound for projective planes of order `2^h`. -/
def H1 : Prop :=
  ∀ h : ℕ, 0 < h →
    ∀ incident : PlaneIndex (2 ^ h) → PlaneIndex (2 ^ h) → Prop,
      IsProjectivePlane (2 ^ h) incident →
      (Nat.choose (2 + 1) 2) ^ h + 1 ≤ incidenceRank 2 (2 ^ h) incident

/-- Incidence `p`-rank lower bound for projective planes of odd prime-power order `p^h`. -/
def H2 : Prop :=
  ∀ p h : ℕ, p.Prime → 2 < p → 0 < h →
    ∀ incident : PlaneIndex (p ^ h) → PlaneIndex (p ^ h) → Prop,
      IsProjectivePlane (p ^ h) incident →
      (Nat.choose (p + 1) 2) ^ h + 1 ≤ incidenceRank p (p ^ h) incident

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2203_16129.main := by
  intro h1 h2 p h hp hh inc hplane
  have hp2 : 2 ≤ p := hp.two_le
  by_cases hpeq : p = 2
  · subst hpeq
    exact h1 h hh inc hplane
  · exact h2 p h hp (by omega) hh inc hplane

end OMA.R_arxiv_2203_16129_R1
