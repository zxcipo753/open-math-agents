import OMAReductions.R_Green2_green_2_R1

/-!
# One-Signed vs. Two-Signed Decomposition for Green's Problem 2 (`R1.H2`)

Splits the integer binary-logarithm core `Green2.green_2.R1.H2` cleanly by the sign structure of
the finite subset `A ⊆ ℤ` (`A.card = n`):
- `H1`: one-signed subsets (`(∀ a ∈ A, 0 ≤ a) ∨ (∀ a ∈ A, a ≤ 0)`);
- `H2`: two-signed subsets (`(∃ a ∈ A, 0 < a) ∧ (∃ b ∈ A, b < 0)`).
-/

namespace OMA.R_Green2_green_2_R1_H2_R1

open Filter

/-- One-signed finite integer subsets (`A ⊆ ℤ≥0` or `A ⊆ ℤ≤0`). -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℤ, A.card = n →
    ((∀ a ∈ A, 0 ≤ a) ∨ (∀ a ∈ A, a ≤ 0)) →
    (7 * (Nat.log 2 n + 1)) ^ 100 ≤ 10 ^ 100 * Green2.maxRestrictedSumAvoidingSubsetSize A

/-- Two-signed finite integer subsets (containing both a strictly positive and a strictly negative element). -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℤ, A.card = n →
    ((∃ a ∈ A, 0 < a) ∧ (∃ b ∈ A, b < 0)) →
    (7 * (Nat.log 2 n + 1)) ^ 100 ≤ 10 ^ 100 * Green2.maxRestrictedSumAvoidingSubsetSize A

theorem main : H1 → H2 → OMA.R_Green2_green_2_R1.H2 := by
  intro h1 h2
  filter_upwards [h1, h2] with n hn1 hn2 A hcard
  by_cases hone : (∀ a ∈ A, 0 ≤ a) ∨ (∀ a ∈ A, a ≤ 0)
  · exact hn1 A hcard hone
  · rw [not_or] at hone
    obtain ⟨hneg, hpos⟩ := hone
    push Not at hneg hpos
    exact hn2 A hcard ⟨hpos, hneg⟩

end OMA.R_Green2_green_2_R1_H2_R1
