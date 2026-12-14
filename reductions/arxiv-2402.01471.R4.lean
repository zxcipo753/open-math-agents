import OMAStatements.S_arxiv_2402_01471
import Mathlib

/-!
# Dense-Diameter vs Sparse-Diameter Split of Restricted Sumset Lower Bound (arxiv-2402.01471)

Separates the two Freiman-type restricted sumset regimes for normalized sets `A ⊆ [0, l]`
with `|A| > 7` and `gcd A = 1`: the dense regime `l + 5 ≤ 2 * |A|` (`|A +^ A| ≥ l + |A| - 2`)
and the sparse regime `2 * |A| ≤ l + 4` (`|A +^ A| ≥ 3 * |A| - 7`).
-/

namespace OMA.R_arxiv_2402_01471_R4

open OMA.S_arxiv_2402_01471

/-- Dense regime `l + 5 ≤ 2 * A.card`: `l + A.card - 2 ≤ (restrictedSumset A).card`. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A →
    (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
    l + 5 ≤ 2 * A.card → l + A.card - 2 ≤ (restrictedSumset A).card

/-- Sparse regime `2 * A.card ≤ l + 4`: `3 * A.card - 7 ≤ (restrictedSumset A).card`. -/
def H2 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A →
    (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
    2 * A.card ≤ l + 4 → 3 * A.card - 7 ≤ (restrictedSumset A).card

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2402_01471.main := by
  intro h1 h2 A l hcard h0 hl hle hgcd
  exact ⟨h1 A l hcard h0 hl hle hgcd, h2 A l hcard h0 hl hle hgcd⟩

end OMA.R_arxiv_2402_01471_R4
