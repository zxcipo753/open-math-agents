import OMAStatements.S_arxiv_1804_06328

/-!
Reduction R2 for `arxiv-1804.06328`.

Splits the primitive formal-duality classification in `ZMod N` by parity of `N`:
* `H1`: even cyclic group orders `N`;
* `H2`: odd cyclic group orders `N`.
-/

namespace OMA.R_arxiv_1804_06328_R2

open OMA.S_arxiv_1804_06328

/-- Classification of primitive formal dual pairs in `ZMod N` for even `N`. -/
def H1 : Prop :=
  ∀ (N : ℕ) [NeZero N], Even N → ∀ (S T : Finset (ZMod N)),
    IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
      N = 1 ∨ (N = 4 ∧ S.card = 2 ∧ T.card = 2)

/-- Classification of primitive formal dual pairs in `ZMod N` for odd `N`. -/
def H2 : Prop :=
  ∀ (N : ℕ) [NeZero N], Odd N → ∀ (S T : Finset (ZMod N)),
    IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
      N = 1 ∨ (N = 4 ∧ S.card = 2 ∧ T.card = 2)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1804_06328.main := by
  intro h1 h2 N _ S T hfd hS hT
  rcases Nat.even_or_odd N with hev | hodd
  · exact h1 N hev S T hfd hS hT
  · exact h2 N hodd S T hfd hS hT

end OMA.R_arxiv_1804_06328_R2
