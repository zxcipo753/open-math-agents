import OMAReductions.R_Erdos359_erdos_359_parts_ii_R1_H2_R1

/-!
# Diagonal Discharge (`j = k`), Pure-`ℕ` Exponent Monotonicity (`r₁ ≤ r₂`), and `r = 1` vs. Dyadic `2^m` Split for `Erdos359.erdos_359.parts.ii.R1.H2.R1.H2`

Unconditionally proves:
1. **Diagonal discharge (`j = k`)**: for any `1 ≤ k`, `(A k)^(4*r) * k^(4*r) ≤ (A k)^(4*r) * k^(4*r + 1)`
   holds identically (`k^(4*r) ≤ k^(4*r+1)`), restricting the inequality to strictly ordered `k < j`.
2. **Pure-`ℕ` monotonicity in `r`**: whenever `1 ≤ r₁ ≤ r₂` and `1 ≤ k`, raising
   `(A k)^(4*r₂) * j^(4*r₂) ≤ (A j)^(4*r₂) * k^(4*r₂ + 1)` to `r₁` and comparing
   `4*r₁*r₂ + r₁ ≤ 4*r₁*r₂ + r₂` gives `(A k)^(4*r₁) * j^(4*r₁) ≤ (A j)^(4*r₁) * k^(4*r₁ + 1)`
   via `le_of_pow_le_pow_left₀`.

Splits `Erdos359.erdos_359.parts.ii.R1.H2.R1.H2` cleanly into:
- `H1`: base exponent `r = 1` (`1 ≤ K`, `k < j ≤ 16 * k ^ 2`);
- `H2`: dyadic exponents `r = 2 ^ m` (`1 ≤ m`, `1 ≤ K`, `k < j ≤ 16 * k ^ 2`).
-/

namespace OMA.R_Erdos359_erdos_359_parts_ii_R1_H2_R1_H2_R2

private lemma drop_mono {a b k j r₁ r₂ : ℕ} (hk : 1 ≤ k) (hr1 : 1 ≤ r₁) (hle : r₁ ≤ r₂)
    (h : a ^ (4 * r₂) * j ^ (4 * r₂) ≤ b ^ (4 * r₂) * k ^ (4 * r₂ + 1)) :
    a ^ (4 * r₁) * j ^ (4 * r₁) ≤ b ^ (4 * r₁) * k ^ (4 * r₁ + 1) := by
  have h1 : (a ^ (4 * r₁) * j ^ (4 * r₁)) ^ r₂ = (a ^ (4 * r₂) * j ^ (4 * r₂)) ^ r₁ := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 1 <;> (congr 1; ring)
  have h2 : (a ^ (4 * r₂) * j ^ (4 * r₂)) ^ r₁ ≤ (b ^ (4 * r₂) * k ^ (4 * r₂ + 1)) ^ r₁ :=
    Nat.pow_le_pow_left h r₁
  have h3 : (b ^ (4 * r₂) * k ^ (4 * r₂ + 1)) ^ r₁ ≤ (b ^ (4 * r₁) * k ^ (4 * r₁ + 1)) ^ r₂ := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    have hb : b ^ (4 * r₂ * r₁) = b ^ (4 * r₁ * r₂) := by congr 1; ring
    rw [hb]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by nlinarith))
  have hpow : (a ^ (4 * r₁) * j ^ (4 * r₁)) ^ r₂ ≤ (b ^ (4 * r₁) * k ^ (4 * r₁ + 1)) ^ r₂ := by
    rw [h1]
    exact le_trans h2 h3
  exact le_of_pow_le_pow_left₀ (by omega) (Nat.zero_le _) hpow

/-- Base exponent `r = 1` on strictly ordered pairs `k < j ≤ 16 * k ^ 2` (`1 ≤ K`). -/
def H1 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, ∀ j : ℕ, k < j → j ≤ 16 * k ^ 2 →
      (A k) ^ 4 * j ^ 4 ≤ (A j) ^ 4 * k ^ 5

/-- Dyadic exponents `r = 2 ^ m` (`1 ≤ m`) on strictly ordered pairs `k < j ≤ 16 * k ^ 2` (`1 ≤ K`). -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 → ∀ m : ℕ, 1 ≤ m →
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, ∀ j : ℕ, k < j → j ≤ 16 * k ^ 2 →
      (A k) ^ (4 * 2 ^ m) * j ^ (4 * 2 ^ m) ≤ (A j) ^ (4 * 2 ^ m) * k ^ (4 * 2 ^ m + 1)

theorem main : H1 → H2 → OMA.R_Erdos359_erdos_359_parts_ii_R1_H2_R1.H2 := by
  intro h1 hdyad A hA r hr
  by_cases hr1 : r = 1
  · subst hr1
    obtain ⟨K, hK1, hK⟩ := h1 A hA
    refine ⟨K, fun k hk j hkj hjle => ?_⟩
    rcases eq_or_lt_of_le hkj with rfl | hlt
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    · exact hK k hk j hlt hjle
  · obtain ⟨K, hK1, hK⟩ := hdyad A hA r (by omega)
    have hle : r ≤ 2 ^ r := Nat.le_of_lt Nat.lt_two_pow_self
    refine ⟨K, fun k hk j hkj hjle => ?_⟩
    rcases eq_or_lt_of_le hkj with rfl | hlt
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    · exact drop_mono (by omega) hr hle (hK k hk j hlt hjle)

end OMA.R_Erdos359_erdos_359_parts_ii_R1_H2_R1_H2_R2
