import OMAStatements.S_arxiv_2007_12527

/-!
Reduction R1 for `arxiv-2007.12527`.

Splits the ample-extension VC-dimension conjecture for COMs on `Fin n` by ground-set parity:
* `H1`: COMs on even ground sets (`Even n`);
* `H2`: COMs on odd ground sets (`Odd n`).
-/

namespace OMA.R_arxiv_2007_12527_R1

open Classical OMA.S_arxiv_2007_12527

/-- Ample VC-dimension-preserving extension of topes for COMs of even ground-set size `n`. -/
def H1 : Prop :=
  ∀ (n : ℕ), Even n → ∀ (L : Set (Fin n → SignType)), IsCOM L →
    ∃ A : Finset (Finset (Fin n)), IsAmple A ∧ topes L ⊆ A ∧ A.vcDim ≤ (topes L).vcDim

/-- Ample VC-dimension-preserving extension of topes for COMs of odd ground-set size `n`. -/
def H2 : Prop :=
  ∀ (n : ℕ), Odd n → ∀ (L : Set (Fin n → SignType)), IsCOM L →
    ∃ A : Finset (Finset (Fin n)), IsAmple A ∧ topes L ⊆ A ∧ A.vcDim ≤ (topes L).vcDim

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2007_12527.main := by
  intro h1 h2 n L hcom
  rcases Nat.even_or_odd n with hev | hodd
  · exact h1 n hev L hcom
  · exact h2 n hodd L hcom

end OMA.R_arxiv_2007_12527_R1
