import OMAStatements.S_arxiv_2110_09029

/-!
Reduction R1 for `arxiv-2110.09029`.

Splits the Fitting-height bound for fixed-point-free automorphisms satisfying an ordered identity
`f ≠ 0` by parity of `f.natDegree`:
* `H1`: nonzero integer polynomials of even degree;
* `H2`: nonzero integer polynomials of odd degree.
-/

namespace OMA.R_arxiv_2110_09029_R1

open OMA.S_arxiv_2110_09029

/-- Fitting-height bound for even-degree nonzero integer polynomials `f`. -/
def H1 : Prop :=
  ∀ f : Polynomial ℤ, f ≠ 0 → Even f.natDegree → ∃ k : ℕ, 0 < k ∧
    ∀ (G : Type) [Group G] [Finite G] (α : MulAut G),
      (∀ g : G, α g = g → g = 1) → Nat.Coprime (Nat.card G) k →
      IsOrderedIdentity α f → FittingHeightLE G (irr f)

/-- Fitting-height bound for odd-degree nonzero integer polynomials `f`. -/
def H2 : Prop :=
  ∀ f : Polynomial ℤ, f ≠ 0 → Odd f.natDegree → ∃ k : ℕ, 0 < k ∧
    ∀ (G : Type) [Group G] [Finite G] (α : MulAut G),
      (∀ g : G, α g = g → g = 1) → Nat.Coprime (Nat.card G) k →
      IsOrderedIdentity α f → FittingHeightLE G (irr f)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2110_09029.main := by
  intro h1 h2 f hf
  rcases Nat.even_or_odd f.natDegree with hev | hodd
  · exact h1 f hf hev
  · exact h2 f hf hodd

end OMA.R_arxiv_2110_09029_R1
