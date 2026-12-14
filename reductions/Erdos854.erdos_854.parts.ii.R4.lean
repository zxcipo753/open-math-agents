import FormalConjectures.ErdosProblems.«854»

/-!
# Even/Odd Primorial-Index Parity Split for Erdős Problem 854 Part (ii) (`R4`)

Splits `Erdos854.erdos_854.parts.ii` across the parity of the primorial index `k`:
- `H1`: Even indices `k = 2 * m` with constant `c₁ > 0`.
- `H2`: Odd indices `k = 2 * m + 1` with constant `c₂ > 0`.

Recombines unconditionally with `c = min c₁ c₂`.
-/

namespace OMA.R_Erdos854_erdos_854_parts_ii_R4

open Filter Erdos854

/-- Even primorial indices (`k = 2 * m`) in Erdős Problem 854 Part (ii). -/
def H1 : Prop :=
  ∃ c₁ > (0 : ℝ), ∀ᶠ m : ℕ in atTop,
    c₁ * (maxGap (kthPrimorial (2 * m)) : ℝ) ≤ ((gapSet (kthPrimorial (2 * m))).card : ℝ)

/-- Odd primorial indices (`k = 2 * m + 1`) in Erdős Problem 854 Part (ii). -/
def H2 : Prop :=
  ∃ c₂ > (0 : ℝ), ∀ᶠ m : ℕ in atTop,
    c₂ * (maxGap (kthPrimorial (2 * m + 1)) : ℝ) ≤ ((gapSet (kthPrimorial (2 * m + 1))).card : ℝ)

theorem main : H1 → H2 → type_of% @Erdos854.erdos_854.parts.ii := by
  rintro ⟨c₁, hc₁, h1⟩ ⟨c₂, hc₂, h2⟩
  rcases Filter.eventually_atTop.mp h1 with ⟨M₁, hM₁⟩
  rcases Filter.eventually_atTop.mp h2 with ⟨M₂, hM₂⟩
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨2 * max M₁ M₂, fun k hk => ?_⟩
  by_cases hev : k % 2 = 0
  · have hkm : 2 * (k / 2) = k := by omega
    have hm : M₁ ≤ k / 2 := by omega
    have hres := hM₁ (k / 2) hm
    rw [hkm] at hres
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (Nat.cast_nonneg _)) hres
  · have hkm : 2 * (k / 2) + 1 = k := by omega
    have hm : M₂ ≤ k / 2 := by omega
    have hres := hM₂ (k / 2) hm
    rw [hkm] at hres
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (Nat.cast_nonneg _)) hres

end OMA.R_Erdos854_erdos_854_parts_ii_R4
