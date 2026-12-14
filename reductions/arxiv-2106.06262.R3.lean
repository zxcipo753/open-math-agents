import OMAStatements.S_arxiv_2106_06262

/-!
# Reduction for arXiv:2106.06262

We decouple the Rogers–Ramanujan partition-array identity conjecture into its two cases:
* `H1`: odd-width identities (`2 ≤ ℓ`),
* `H2`: even-width identities (`1 ≤ ℓ`).
-/

namespace OMA.R_arxiv_2106_06262_R3

def H1 : Prop :=
  ∀ (ℓ : ℕ) (k : Fin (ℓ + 1) → ℕ), 2 ≤ ℓ → 0 < ∑ i, k i →
    OMA.S_arxiv_2106_06262.oddWidthIdentity k

def H2 : Prop :=
  ∀ (ℓ : ℕ) (k : Fin (ℓ + 1) → ℕ), 1 ≤ ℓ → 0 < ∑ i, k i →
    OMA.S_arxiv_2106_06262.evenWidthIdentity k

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2106_06262.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2106_06262_R3
