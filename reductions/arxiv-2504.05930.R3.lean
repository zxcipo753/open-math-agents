import OMAStatements.S_arxiv_2504_05930
import Mathlib

/-!
# Classification Necessity and Sufficiency Split of Full-Dimensional Thick TE Interlacing (arxiv-2504.05930)

Splits the classification `IsFullDimThickTEInterlace A ↔ IsEquivalent M₄ A ∨ IsEquivalent M₆ A`
into proving that only `M₄` and `M₆` occur (`→`) and verifying both models (`←`).
-/

namespace OMA.R_arxiv_2504_05930_R3

open OMA.S_arxiv_2504_05930

/-- Necessity (`→`): every full-dimensional thick TE interlacing matrix is equivalent to `M₄` or `M₆`. -/
def H1 : Prop :=
  ∀ (ℓ : ℕ) (A : Matrix (Fin ℓ) (Fin ℓ) ℤ),
    IsFullDimThickTEInterlace A → (IsEquivalent M₄ A ∨ IsEquivalent M₆ A)

/-- Sufficiency (`←`): every matrix equivalent to `M₄` or `M₆` is full-dimensional thick TE interlacing. -/
def H2 : Prop :=
  ∀ (ℓ : ℕ) (A : Matrix (Fin ℓ) (Fin ℓ) ℤ),
    (IsEquivalent M₄ A ∨ IsEquivalent M₆ A) → IsFullDimThickTEInterlace A

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2504_05930.main := by
  intro h1 h2 ℓ A
  exact ⟨h1 ℓ A, h2 ℓ A⟩

end OMA.R_arxiv_2504_05930_R3
