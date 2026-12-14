import OMAStatements.S_arxiv_2106_06262

/-!
Reduction R1 for `arxiv-2106.06262`.

Separates the odd-width and even-width identities:
* `H1`: `oddWidthIdentity` for `ℓ ≥ 2`;
* `H2`: `evenWidthIdentity` for `ℓ ≥ 1`.
-/

namespace OMA.R_arxiv_2106_06262_R2

open OMA.S_arxiv_2106_06262

/-- Odd-width identity for `ℓ ≥ 2` and positive sum. -/
def H1 : Prop :=
  ∀ (ℓ : ℕ) (k : Fin (ℓ + 1) → ℕ), 2 ≤ ℓ → 0 < ∑ i, k i → oddWidthIdentity k

/-- Even-width identity for `ℓ ≥ 1` and positive sum. -/
def H2 : Prop :=
  ∀ (ℓ : ℕ) (k : Fin (ℓ + 1) → ℕ), 1 ≤ ℓ → 0 < ∑ i, k i → evenWidthIdentity k

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2106_06262.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2106_06262_R2
