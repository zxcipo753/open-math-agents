import OMAReductions.R_oeis_a000225_R1_H1_R1

/-!
# 2-Adic Valuation Split (`s = 0` Odd Exponents vs. `1 ≤ s` Even Exponents) for `oeis-a000225.R1.H1.R1.H2`

Splits the remaining `129 < 2^s * u` (`Odd u`, `1 < u`) prime-search step cleanly according to
whether the 2-adic valuation `s` is zero or positive:
- `H1`: odd exponents `s = 0` (`Odd u`, `129 < u`, with `2 ^ 0 = 1` simplified away);
- `H2`: even exponents `1 ≤ s` (`Odd u`, `1 < u`, `129 < 2 ^ s * u`).
-/

namespace OMA.R_oeis_a000225_R1_H1_R1_H2_R1

/-- Odd exponent branch (`s = 0`, `Odd u`, `129 < u`). -/
def H1 : Prop :=
  ∀ u : ℕ, Odd u → 129 < u →
    ∃ j d : ℕ, 0 < j ∧ 0 < d ∧ j + d < u ∧ (2 ^ u - 2 ^ j - 2 ^ (j + d) - 1).Prime

/-- Even exponent branch (`1 ≤ s`, `Odd u`, `1 < u`, `129 < 2 ^ s * u`). -/
def H2 : Prop :=
  ∀ s u : ℕ, 1 ≤ s → Odd u → 1 < u → 129 < 2 ^ s * u →
    ∃ j d : ℕ, 0 < j ∧ 0 < d ∧ j + 2 ^ s * d < 2 ^ s * u ∧
      (2 ^ (2 ^ s * u) - 2 ^ j - 2 ^ (j + 2 ^ s * d) - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a000225_R1_H1_R1.H2 := by
  intro h1 h2 s u hu hgt1 h129
  by_cases hs : s = 0
  · subst hs
    simp only [pow_zero, one_mul] at h129 ⊢
    exact h1 u hu h129
  · exact h2 s u (by omega) hu hgt1 h129

end OMA.R_oeis_a000225_R1_H1_R1_H2_R1
