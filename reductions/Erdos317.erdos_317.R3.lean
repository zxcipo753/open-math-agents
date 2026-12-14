import FormalConjectures.ErdosProblems.«317»

/-!
# Even/Odd Length Parity Split with Max-Constant Recombination for Erdős Problem 317 (`R3`)

Splits `Erdos317.erdos_317` (`∃ c > 0, ∀ n ≥ 1, ...`) into:
- `H1`: Even lengths `n = 2 * k` (`1 ≤ k`) with constant `c₁ > 0`.
- `H2`: Odd lengths `n = 2 * k + 1` with constant `c₂ > 0`.

Recombines unconditionally with `c = max c₁ c₂`.
-/

namespace OMA.R_Erdos317_erdos_317_R3

/-- Even-length (`n = 2 * k`, `1 ≤ k`) regime of Erdős Problem 317. -/
def H1 : Prop :=
  ∃ c₁ > (0 : ℝ), ∀ k ≥ 1, ∃ δ : Fin (2 * k) → ℚ,
    Set.range δ ⊆ {-1, 0, 1} ∧
    0 < |∑ i : Fin (2 * k), ((δ i : ℝ) / ((i : ℝ) + 1))| ∧
    |∑ i : Fin (2 * k), ((δ i : ℝ) / ((i : ℝ) + 1))| < c₁ / (2 : ℝ) ^ (2 * k)

/-- Odd-length (`n = 2 * k + 1`) regime of Erdős Problem 317. -/
def H2 : Prop :=
  ∃ c₂ > (0 : ℝ), ∀ k : ℕ, ∃ δ : Fin (2 * k + 1) → ℚ,
    Set.range δ ⊆ {-1, 0, 1} ∧
    0 < |∑ i : Fin (2 * k + 1), ((δ i : ℝ) / ((i : ℝ) + 1))| ∧
    |∑ i : Fin (2 * k + 1), ((δ i : ℝ) / ((i : ℝ) + 1))| < c₂ / (2 : ℝ) ^ (2 * k + 1)

theorem main : H1 → H2 → type_of% @Erdos317.erdos_317 := by
  rintro ⟨c₁, hc₁, h1⟩ ⟨c₂, hc₂, h2⟩
  refine ⟨max c₁ c₂, lt_of_lt_of_le hc₁ (le_max_left _ _), fun n hn => ?_⟩
  by_cases hev : n % 2 = 0
  · have hnk : 2 * (n / 2) = n := by omega
    have hk : 1 ≤ n / 2 := by omega
    rcases h1 (n / 2) hk with ⟨δ, hrange, hpos, hlt⟩
    rw [← hnk]
    refine ⟨δ, hrange, ?_, ?_⟩
    · exact hpos
    · exact lt_of_lt_of_le hlt (div_le_div_of_nonneg_right (le_max_left c₁ c₂) (by positivity))
  · have hnk : 2 * (n / 2) + 1 = n := by omega
    rcases h2 (n / 2) with ⟨δ, hrange, hpos, hlt⟩
    rw [← hnk]
    refine ⟨δ, hrange, ?_, ?_⟩
    · exact hpos
    · exact lt_of_lt_of_le hlt (div_le_div_of_nonneg_right (le_max_right c₁ c₂) (by positivity))

end OMA.R_Erdos317_erdos_317_R3
