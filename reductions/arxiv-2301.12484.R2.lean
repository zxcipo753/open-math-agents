import OMAStatements.S_arxiv_2301_12484

/-!
Reduction R1 for `arxiv-2301.12484`.

Splits the periodic generating-section factor identity (`ℓ ≥ 2`) into:
* `H1`: base case `ℓ = 2`;
* `H2`: higher parameters `ℓ ≥ 3`.
-/

namespace OMA.R_arxiv_2301_12484_R2

open OMA.S_arxiv_2301_12484

/-- Periodic factor identity for `ℓ = 2`. -/
def H1 : Prop :=
  ∀ (k : Fin 3 → ℕ), 0 < ∑ i, k i →
    ∃ b : ℕ → ℤ, Function.Periodic b (2 * 2 + 2 * ∑ i, k i) ∧
      ∀ N : ℕ,
        (generatingSection k N * factors N (fun d => (b d).toNat)).coeff N =
          (factors N (fun d => (-(b d)).toNat)).coeff N

/-- Periodic factor identity for `ℓ ≥ 3`. -/
def H2 : Prop :=
  ∀ (ℓ : ℕ) (k : Fin (ℓ + 1) → ℕ), 3 ≤ ℓ → 0 < ∑ i, k i →
    ∃ b : ℕ → ℤ, Function.Periodic b (2 * ℓ + 2 * ∑ i, k i) ∧
      ∀ N : ℕ,
        (generatingSection k N * factors N (fun d => (b d).toNat)).coeff N =
          (factors N (fun d => (-(b d)).toNat)).coeff N

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2301_12484.main := by
  intro h1 h2 ℓ k hℓ hsum
  by_cases h2l : ℓ = 2
  · subst h2l
    exact h1 k hsum
  · exact h2 ℓ k (by omega) hsum

end OMA.R_arxiv_2301_12484_R2
