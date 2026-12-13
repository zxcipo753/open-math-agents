import OMAReductions.R_oeis_a000043_R1

/-!
# Mersenne-Exponent Primality, Prime-to-Composite Decoupling, and Small-Case Discharges for OEIS A000043 (`R1.H2`)

Unconditionally establishes three structural reductions for `oeis-a000043.R1.H2`:
1. **Mersenne-exponent primality**: `(2 ^ k - 1).Prime → k.Prime` (any proper divisor `d ∣ k`
   yields a proper divisor `2 ^ d - 1 ∣ 2 ^ k - 1`). Hence for composite `k`, `(2 ^ k - 1).Prime`
   is impossible and drops out of the disjunction.
2. **Prime transfer**: since `(2 ^ k - 1) ∣ (2 ^ k - 1) * k ^ 2`, every prime case of the first
   conjunct follows automatically from the second conjunct via `Nat.ModEq.of_mul_right`.
3. **Small-case discharges**: `p ∈ {2, 3, 5, 7}` have prime Mersenne numbers `3, 7, 31, 127`
   (pushing the prime branch to `11 ≤ p`), and composite `k ∈ {4, 6}` fail the congruence
   directly (pushing the composite branch to `8 ≤ k`).

Decomposes `oeis-a000043.R1.H2` cleanly into:
- `H1`: composite `k ≥ 8` (`¬ k.Prime`) — the congruence mod `(2 ^ k - 1) * k ^ 2` forces `k`
  to be a Fermat number `2 ^ (2 ^ m) + 1`;
- `H2`: primes `p ≥ 11` — the congruence mod `2 ^ p - 1` forces `2 ^ p - 1` to be prime or `p`
  to be a Fermat prime.
-/

namespace OMA.R_oeis_a000043_R1_H2_R3

/-- Composite branch (`8 ≤ k`, `¬ k.Prime`): the congruence mod `(2 ^ k - 1) * k ^ 2` forces `k`
to be a Fermat number `2 ^ (2 ^ m) + 1`. -/
def H1 : Prop :=
  ∀ k : ℕ, 8 ≤ k → ¬ k.Prime →
    (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2] →
    ∃ m : ℕ, k = 2 ^ (2 ^ m) + 1

/-- Prime branch (`p.Prime`, `11 ≤ p`): the congruence mod `2 ^ p - 1` forces `2 ^ p - 1` to be
prime or `p = 2 ^ (2 ^ m) + 1`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p →
    (p - 1) ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1] →
    ((2 ^ p - 1).Prime ∨ ∃ m : ℕ, p = 2 ^ (2 ^ m) + 1)

theorem main : H1 → H2 → OMA.R_oeis_a000043_R1.H2 := by
  intro h1 h2
  have hprime : ∀ p : ℕ, p.Prime → (p - 1) ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1] →
      ((2 ^ p - 1).Prime ∨ ∃ m : ℕ, p = 2 ^ (2 ^ m) + 1) := by
    intro p hp hcong
    by_cases h11 : 11 ≤ p
    · exact h2 p hp h11 hcong
    · interval_cases p
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
      · exact Or.inl (by decide)
      · exact Or.inl (by decide)
      · exact absurd hp (by decide)
      · exact Or.inl (by decide)
      · exact absurd hp (by decide)
      · exact Or.inl (by decide)
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
  refine ⟨?_, hprime⟩
  intro k hk hcong
  by_cases hp : k.Prime
  · exact hprime k hp (Nat.ModEq.of_mul_right (k ^ 2) hcong)
  · by_cases h8 : 8 ≤ k
    · exact Or.inr (h1 k h8 hp hcong)
    · interval_cases k
      · exact absurd Nat.prime_two hp
      · exact absurd Nat.prime_three hp
      · exact absurd hcong (by decide)
      · exact absurd Nat.prime_five hp
      · exact absurd hcong (by decide)
      · exact absurd (by decide : Nat.Prime 7) hp

end OMA.R_oeis_a000043_R1_H2_R3
