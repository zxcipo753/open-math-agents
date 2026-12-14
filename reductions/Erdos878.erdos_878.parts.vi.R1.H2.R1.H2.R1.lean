import OMAReductions.R_Erdos878_erdos_878_parts_vi_R1_H2_R1

/-!
# Constant Monotonicity and Exponent-Parity Split (`Even k` vs. `Odd k`) for `Erdos878.erdos_878.parts.vi.R1.H2.R1.H2`

Using monotonicity of the integer right-hand side `C * 2 ^ k * Nat.log 2 (Nat.log 2 (Nat.log 2 k))`
in `C` (`max C₁ C₂`), splits `Erdos878.erdos_878.parts.vi.R1.H2.R1.H2` cleanly by the parity of `k`:
- `H1`: even exponents `Even k`;
- `H2`: odd exponents `Odd k`.
-/

namespace OMA.R_Erdos878_erdos_878_parts_vi_R1_H2_R1_H2_R1

open Filter

/-- Upper bound on `Erdos878.H (2 ^ k)` for even exponents `Even k`. -/
def H1 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, Even k →
    Erdos878.H (2 ^ k) ≤ ((C * 2 ^ k * Nat.log 2 (Nat.log 2 (Nat.log 2 k)) : ℕ) : ℝ)

/-- Upper bound on `Erdos878.H (2 ^ k)` for odd exponents `Odd k`. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, Odd k →
    Erdos878.H (2 ^ k) ≤ ((C * 2 ^ k * Nat.log 2 (Nat.log 2 (Nat.log 2 k)) : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos878_erdos_878_parts_vi_R1_H2_R1.H2 := by
  rintro ⟨C₁, hC₁, h₁⟩ ⟨C₂, _, h₂⟩
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left C₁ C₂), ?_⟩
  filter_upwards [h₁, h₂] with k hk1 hk2
  rcases Nat.even_or_odd k with hev | hodd
  · refine (hk1 hev).trans ?_
    exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left C₁ C₂))
  · refine (hk2 hodd).trans ?_
    exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right C₁ C₂))

end OMA.R_Erdos878_erdos_878_parts_vi_R1_H2_R1_H2_R1
