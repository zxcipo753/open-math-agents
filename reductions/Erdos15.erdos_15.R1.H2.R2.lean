import OMAReductions.R_Erdos15_erdos_15_R1

/-!
# Dyadic Precision Reduction (`m = 2^k`) and Unit-Tolerance Split (`m = 1` vs. `2^k`) for `Erdos15.erdos_15.R1.H2`

Unconditionally proves that for every `m ≥ 2`, the dyadic denominator `2 ^ m` satisfies
`m ≤ 2 ^ m`, so `1 / (2 ^ m : ℚ) ≤ 1 / (m : ℚ)` and the rational paired-tail Cauchy bound at
precision `1 / m` follows from the dyadic precision `1 / 2 ^ m`.

Splits `Erdos15.erdos_15.R1.H2` cleanly into:
- `H1`: unit tail bound (`m = 1`, `|∑ ...| ≤ 1`);
- `H2`: dyadic tail bounds (`1 ≤ k`, `|∑ ...| ≤ 1 / 2 ^ k`).
-/

namespace OMA.R_Erdos15_erdos_15_R1_H2_R2

/-- Unit tail bound (`m = 1`) for the paired alternating prime series. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
    |∑ i ∈ Finset.Ico N M,
      (((2 * i + 2 : ℚ) / ((2 * i + 1).nth Nat.Prime : ℚ)) -
       ((2 * i + 1 : ℚ) / ((2 * i).nth Nat.Prime : ℚ)))| ≤ 1

/-- Dyadic tail bounds (`1 ≤ k`, precision `1 / 2 ^ k`) for the paired alternating prime series. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
    |∑ i ∈ Finset.Ico N M,
      (((2 * i + 2 : ℚ) / ((2 * i + 1).nth Nat.Prime : ℚ)) -
       ((2 * i + 1 : ℚ) / ((2 * i).nth Nat.Prime : ℚ)))| ≤ 1 / ((2 ^ k : ℕ) : ℚ)

theorem main : H1 → H2 → OMA.R_Erdos15_erdos_15_R1.H2 := by
  intro h1 h2 m hm
  by_cases hm1 : m = 1
  · subst hm1
    obtain ⟨N, hN⟩ := h1
    refine ⟨N, fun M hM => ?_⟩
    rw [Nat.cast_one, div_one]
    exact hN M hM
  · obtain ⟨N, hN⟩ := h2 m (by omega)
    refine ⟨N, fun M hM => (hN M hM).trans ?_⟩
    have hpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
    have hle : (m : ℚ) ≤ ((2 ^ m : ℕ) : ℚ) := by
      exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    exact one_div_le_one_div_of_le hpos hle

end OMA.R_Erdos15_erdos_15_R1_H2_R2
