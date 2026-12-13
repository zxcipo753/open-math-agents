import OMAReductions.R_Green86_green_86_R1_H2_R1

/-!
# Exponent Monotonicity (`k₁ ≤ k₂`), Dyadic Scale Reduction (`k = 2^m`), and `k = 2` vs. `k ≥ 3` Split for `Green86.green_86.R1.H2.R1.H2`

Unconditionally proves that for any `m, a : ℕ` and `k₁ ≤ k₂`:
- if `m = 0`, `0 ^ k₁ = 0 ≤ a` (for `1 ≤ k₁`);
- if `1 ≤ m`, `m ^ k₁ ≤ m ^ k₂`, so `m ^ k₂ ≤ a` implies `m ^ k₁ ≤ a`.

Consequently every `k ≥ 3` follows from the dyadic exponent `2 ^ k` (`2 ≤ k`), splitting
`Green86.green_86.R1.H2.R1.H2` cleanly into:
- `H1`: the square-root threshold `k = 2` (`numInInterval A θ t ^ 2 ≤ A.card`);
- `H2`: dyadic exponents `k = 2 ^ m` (`2 ≤ m`, i.e., `4, 8, 16, ...`).
-/

namespace OMA.R_Green86_green_86_R1_H2_R1_H2_R1

open Green86

private lemma pow_mono_of_pos {m a k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂)
    (h : m ^ k₂ ≤ a) : m ^ k₁ ≤ a := by
  by_cases hm : m = 0
  · subst hm
    rw [zero_pow (by omega)]
    exact Nat.zero_le a
  · exact le_trans (Nat.pow_le_pow_right (by omega) hle) h

/-- Square-root threshold `k = 2`: `numInInterval A θ t ^ 2 ≤ A.card`. -/
def H1 : Prop :=
  ∃ n₀ : ℕ, ∀ A : Finset ℤ, n₀ ≤ A.card →
    ∃ θ : ℝ, ∀ t : ℝ, numInInterval A θ t ^ 2 ≤ A.card

/-- Dyadic exponent hierarchy `k = 2 ^ m` (`2 ≤ m`). -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ n₀ : ℕ, ∀ A : Finset ℤ, n₀ ≤ A.card →
    ∃ θ : ℝ, ∀ t : ℝ, numInInterval A θ t ^ (2 ^ m) ≤ A.card

theorem main : H1 → H2 → OMA.R_Green86_green_86_R1_H2_R1.H2 := by
  intro h2 hdyad k hk
  by_cases hk2 : k = 2
  · subst hk2
    exact h2
  · obtain ⟨n₀, hn₀⟩ := hdyad k hk
    refine ⟨n₀, fun A hA => ?_⟩
    obtain ⟨θ, hθ⟩ := hn₀ A hA
    have hle : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
    exact ⟨θ, fun t => pow_mono_of_pos (by omega) hle (hθ t)⟩

end OMA.R_Green86_green_86_R1_H2_R1_H2_R1
