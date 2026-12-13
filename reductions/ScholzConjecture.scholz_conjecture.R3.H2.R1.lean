import OMAReductions.R_ScholzConjecture_scholz_conjecture_R3

/-!
# Vacuous Discharge of `1 ≤ n ≤ 10` and Parity Split (`Even n` vs. `Odd n`) for `ScholzConjecture.scholz_conjecture.R3.H2`

Unconditionally discharges every exponent `1 ≤ n ≤ 10` from the strictly sub-binary branch
`ScholzConjecture.scholz_conjecture.R3.H2`: using `ScholzConjecture.additionChainLength_first_values`,
for every `1 ≤ n ≤ 10` the exact addition-chain length equals the binary-chain upper bound
`Nat.log 2 n + (n.bits.count true - 1)`, so the strict inequality hypothesis is vacuous.

Splits the remaining strictly sub-binary regime (`11 ≤ n`) cleanly by parity of `n` into:
- `H1`: even strictly sub-binary exponents (`12 ≤ n`, `Even n`);
- `H2`: odd strictly sub-binary exponents (`11 ≤ n`, `Odd n`).
-/

namespace OMA.R_ScholzConjecture_scholz_conjecture_R3_H2_R1

/-- Even strictly sub-binary exponents (`12 ≤ n`, `Even n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 12 ≤ n → Even n →
    additionChainLength n < Nat.log 2 n + (n.bits.count true - 1) →
    additionChainLength (2 ^ n - 1) ≤ n - 1 + additionChainLength n

/-- Odd strictly sub-binary exponents (`11 ≤ n`, `Odd n`). -/
def H2 : Prop :=
  ∀ n : ℕ, 11 ≤ n → Odd n →
    additionChainLength n < Nat.log 2 n + (n.bits.count true - 1) →
    additionChainLength (2 ^ n - 1) ≤ n - 1 + additionChainLength n

theorem main : H1 → H2 → OMA.R_ScholzConjecture_scholz_conjecture_R3.H2 := by
  intro h1 h2 n hn hsub
  by_cases hle : n ≤ 10
  · have hv := ScholzConjecture.additionChainLength_first_values
    simp only [List.cons.injEq, and_true] at hv
    obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := hv
    interval_cases n
    · rw [v1] at hsub; exact absurd hsub (by decide)
    · rw [v2] at hsub; exact absurd hsub (by decide)
    · rw [v3] at hsub; exact absurd hsub (by decide)
    · rw [v4] at hsub; exact absurd hsub (by decide)
    · rw [v5] at hsub; exact absurd hsub (by decide)
    · rw [v6] at hsub; exact absurd hsub (by decide)
    · rw [v7] at hsub; exact absurd hsub (by decide)
    · rw [v8] at hsub; exact absurd hsub (by decide)
    · rw [v9] at hsub; exact absurd hsub (by decide)
    · rw [v10] at hsub; exact absurd hsub (by decide)
  · rcases Nat.even_or_odd n with hev | hodd
    · have h12 : 12 ≤ n := by
        obtain ⟨m, hm⟩ := hev
        omega
      exact h1 n h12 hev hsub
    · exact h2 n (by omega) hodd hsub

end OMA.R_ScholzConjecture_scholz_conjecture_R3_H2_R1
