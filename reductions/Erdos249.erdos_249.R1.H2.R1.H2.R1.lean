import OMAReductions.R_Erdos249_erdos_249_R1_H2_R1

/-!
# Interval Narrowing to `(41 / 32, 45 / 32]` at `M = 6` and Denominator Parity Split for `Erdos249.erdos_249.R1.H2.R1.H2`

Unconditionally computes `P(6) = ∑ n ∈ Finset.range 7, φ n * 2 ^ (6 - n) = 82`, discharging all
rationals with `32 * p ≤ 41 * q` (left branch at `M = 6`: `p * 64 ≤ 82 * q`) and all rationals
with `45 * q < 32 * p` (right branch at `M = 6`: `82 * q + 8 * q = 90 * q < 64 * p`).
This narrows the surviving open interval from `(1, 3 / 2)` by a factor of `4` to `(41 / 32, 45 / 32]`
and splits cleanly by denominator parity:
- `H1`: even denominators (`Even q`, forcing `Odd p` by coprimality);
- `H2`: odd denominators (`Odd q`).
-/

namespace OMA.R_Erdos249_erdos_249_R1_H2_R1_H2_R1

open scoped Nat

private lemma sum_six_eq :
    (∑ n ∈ Finset.range 7, φ n * 2 ^ (6 - n)) = 82 := by
  decide

/-- Even denominators (`4 ≤ q`, `Even q`) in the narrowed interval `(41 / 32, 45 / 32]`. -/
def H1 : Prop :=
  ∀ p q : ℕ, 4 ≤ q → Even q → Nat.Coprime p q → 41 * q < 32 * p → 32 * p ≤ 45 * q →
    ∃ M : ℕ,
      p * 2 ^ M ≤ q * (∑ n ∈ Finset.range (M + 1), φ n * 2 ^ (M - n)) ∨
      q * (∑ n ∈ Finset.range (M + 1), φ n * 2 ^ (M - n)) + q * (M + 2) < p * 2 ^ M

/-- Odd denominators (`3 ≤ q`, `Odd q`) in the narrowed interval `(41 / 32, 45 / 32]`. -/
def H2 : Prop :=
  ∀ p q : ℕ, 3 ≤ q → Odd q → Nat.Coprime p q → 41 * q < 32 * p → 32 * p ≤ 45 * q →
    ∃ M : ℕ,
      p * 2 ^ M ≤ q * (∑ n ∈ Finset.range (M + 1), φ n * 2 ^ (M - n)) ∨
      q * (∑ n ∈ Finset.range (M + 1), φ n * 2 ^ (M - n)) + q * (M + 2) < p * 2 ^ M

theorem main : H1 → H2 → OMA.R_Erdos249_erdos_249_R1_H2_R1.H2 := by
  intro hev hodd p q hq3 hcop hqp h2p
  by_cases hlo : 32 * p ≤ 41 * q
  · refine ⟨6, Or.inl ?_⟩
    rw [sum_six_eq]
    omega
  · by_cases hhi : 45 * q < 32 * p
    · refine ⟨6, Or.inr ?_⟩
      rw [sum_six_eq]
      omega
    · rcases Nat.even_or_odd q with he | ho
      · exact hev p q (by rcases he with ⟨k, rfl⟩; omega) he hcop (by omega) (by omega)
      · exact hodd p q hq3 ho hcop (by omega) (by omega)

end OMA.R_Erdos249_erdos_249_R1_H2_R1_H2_R1
