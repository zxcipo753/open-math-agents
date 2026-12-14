import OMAReductions.R_Erdos931_erdos_931_R1_H2_R1

/-!
# Equal-Length vs. Strictly Unequal-Length Block Split for `Erdos931.erdos_931.R1.H2.R1.H1`

Splits the bounded-start conjecture for separated consecutive integer blocks with identical prime
support (`3 ≤ k₂ ≤ k₁`) cleanly into:
- `H1`: equal-length blocks (`k₁ = k₂`, `3 ≤ k`);
- `H2`: strictly unequal-length blocks (`3 ≤ k₂ < k₁`).
-/

namespace OMA.R_Erdos931_erdos_931_R1_H2_R1_H1_R2

open Finset

/-- Equal-length separated consecutive blocks (`k₁ = k₂ ≥ 3`) with identical prime support. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ B : ℕ,
    ∀ n₁ n₂ : ℕ, n₁ + k ≤ n₂ →
      (∏ i ∈ Icc 1 k, (n₁ + i)).primeFactors =
        (∏ j ∈ Icc 1 k, (n₂ + j)).primeFactors →
      4 ≤ (∏ j ∈ Icc 1 k, (n₂ + j)).primeFactors.card → n₁ ≤ B

/-- Strictly unequal-length separated consecutive blocks (`3 ≤ k₂ < k₁`) with identical prime
support. -/
def H2 : Prop :=
  ∀ k₁ k₂ : ℕ, 3 ≤ k₂ → k₂ < k₁ → ∃ B : ℕ,
    ∀ n₁ n₂ : ℕ, n₁ + k₁ ≤ n₂ →
      (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors =
        (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors →
      4 ≤ (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors.card → n₁ ≤ B

theorem main : H1 → H2 → OMA.R_Erdos931_erdos_931_R1_H2_R1.H1 := by
  intro heq hlt k₁ k₂ hk₂ hle
  rcases eq_or_lt_of_le hle with rfl | hstrict
  · exact heq k₂ hk₂
  · exact hlt k₁ k₂ hk₂ hstrict

end OMA.R_Erdos931_erdos_931_R1_H2_R1_H1_R2
