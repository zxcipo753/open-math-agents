import FormalConjectures.GreensOpenProblems.«16»

/-!
# Parity Split with Vanishing-Exponent Recombination for Zhao's Question (`Green16`, `R2`)

Splits `Green16.zhao_question` (`∃ h → 0, ∀ᶠ N, g N ≥ N ^ (1 / 3 - h N)`) into:
- `H1`: even integers `N = 2 * k`,
- `H2`: odd integers `N = 2 * k + 1`.

Recombines the two vanishing functions `h₁, h₂ → 0` into `h N := max (h₁ (N / 2)) (h₂ (N / 2)) → 0`
using `Tendsto.max` and monotonicity of `N ^ (1 / 3 - ·)` for `1 ≤ N`.
-/

namespace OMA.R_Green16_zhao_question_R2

open Filter Topology Green16

/-- Even-`N` regime of Zhao's question (`Green16.zhao_question`). -/
def H1 : Prop :=
  ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝 0) ∧
    ∀ᶠ k : ℕ in atTop, (g (2 * k) : ℝ) ≥ ((2 * k : ℕ) : ℝ) ^ (1 / 3 - h k)

/-- Odd-`N` regime of Zhao's question (`Green16.zhao_question`). -/
def H2 : Prop :=
  ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝 0) ∧
    ∀ᶠ k : ℕ in atTop, (g (2 * k + 1) : ℝ) ≥ ((2 * k + 1 : ℕ) : ℝ) ^ (1 / 3 - h k)

theorem main : H1 → H2 → type_of% @Green16.zhao_question := by
  rintro ⟨h1, hh1, hev1⟩ ⟨h2, hh2, hev2⟩
  let h : ℕ → ℝ := fun N => max (h1 (N / 2)) (h2 (N / 2))
  have hdiv : Tendsto (fun N : ℕ => N / 2) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨2 * b, fun n hn => by omega⟩
  have hh : Tendsto h atTop (𝓝 0) := by
    have ht1 : Tendsto (fun N : ℕ => h1 (N / 2)) atTop (𝓝 0) := hh1.comp hdiv
    have ht2 : Tendsto (fun N : ℕ => h2 (N / 2)) atTop (𝓝 0) := hh2.comp hdiv
    simpa [h, max_self] using ht1.max ht2
  rcases Filter.eventually_atTop.mp hev1 with ⟨K1, hK1⟩
  rcases Filter.eventually_atTop.mp hev2 with ⟨K2, hK2⟩
  refine ⟨h, hh, Filter.eventually_atTop.mpr ⟨2 * max K1 K2 + 2, fun N hN => ?_⟩⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  by_cases hev : N % 2 = 0
  · have hEq : 2 * (N / 2) = N := by omega
    have hb := hK1 (N / 2) (by omega)
    rw [hEq] at hb
    have hle : 1 / 3 - h N ≤ 1 / 3 - h1 (N / 2) := by
      have : h1 (N / 2) ≤ h N := le_max_left _ _
      linarith
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hN1 hle) hb
  · have hEq : 2 * (N / 2) + 1 = N := by omega
    have hb := hK2 (N / 2) (by omega)
    rw [hEq] at hb
    have hle : 1 / 3 - h N ≤ 1 / 3 - h2 (N / 2) := by
      have : h2 (N / 2) ≤ h N := le_max_right _ _
      linarith
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hN1 hle) hb

end OMA.R_Green16_zhao_question_R2
