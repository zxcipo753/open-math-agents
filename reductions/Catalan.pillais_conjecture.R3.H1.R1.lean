import OMAReductions.R_Catalan_pillais_conjecture_R3

/-!
# Dyadic Constant Reduction (`D = 2^k`) and Unit-Shift Split (`d = 1` vs. `2 ≤ d`) for `Catalan.pillais_conjecture.R3.H1`

Unconditionally proves that every threshold constant `D : ℕ` is dominated by the dyadic constant
`2 ^ D` (`D ≤ 2 ^ D`), so finiteness of the radical-exceptional set for `D` follows by set
inclusion from the dyadic level `2 ^ D`.

Splits `Catalan.pillais_conjecture.R3.H1` cleanly between the consecutive-integers shift `d = 1`
(where `u.Coprime 1` is automatic and `u * 1 * (u + 1) = u * (u + 1)`) and general shifts `2 ≤ d`:
- `H1`: consecutive integers `d = 1` at dyadic constants `2 ^ k`;
- `H2`: general shifts `2 ≤ d` at dyadic constants `2 ^ k`.
-/

namespace OMA.R_Catalan_pillais_conjecture_R3_H1_R1

open UniqueFactorizationMonoid

/-- Consecutive-integers specialization `d = 1` at dyadic constants `2 ^ k`. -/
def H1 : Prop :=
  ∀ k : ℕ,
    {u : ℕ | 0 < u ∧ radical (u * (u + 1)) ^ 6 ≤ (2 ^ k) ^ 6 * (u + 1) ^ 5}.Finite

/-- General shifts `2 ≤ d` at dyadic constants `2 ^ k`. -/
def H2 : Prop :=
  ∀ d k : ℕ, 2 ≤ d →
    {u : ℕ | 0 < u ∧ u.Coprime d ∧
      radical (u * d * (u + d)) ^ 6 ≤ (2 ^ k) ^ 6 * (u + d) ^ 5}.Finite

theorem main : H1 → H2 → OMA.R_Catalan_pillais_conjecture_R3.H1 := by
  intro h1 h2 d D hd
  have hD : D ≤ 2 ^ D := Nat.le_of_lt Nat.lt_two_pow_self
  have hD6 : D ^ 6 ≤ (2 ^ D) ^ 6 := Nat.pow_le_pow_left hD 6
  by_cases hd1 : d = 1
  · subst hd1
    refine (h1 D).subset ?_
    rintro u ⟨hu, _, hrad⟩
    refine ⟨hu, ?_⟩
    rw [mul_one] at hrad
    exact hrad.trans (Nat.mul_le_mul_right _ hD6)
  · refine (h2 d D (by omega)).subset ?_
    rintro u ⟨hu, hcop, hrad⟩
    exact ⟨hu, hcop, hrad.trans (Nat.mul_le_mul_right _ hD6)⟩

end OMA.R_Catalan_pillais_conjecture_R3_H1_R1
