import FormalConjectures.GreensOpenProblems.«37»

/-!
# Parity Decomposition of Progression Length `k` for Green's Problem 37 (`R2`)

Splits `Green37.green_37_lower_bound` into independent even (`k = 2 * j`, `j ≥ 1`, `H1`) and
odd (`k = 2 * j + 1`, `H2`) progression-length exponent sequences tending to `0`, and recombines
them unconditionally into a single vanishing sequence `c : ℕ → ℝ` covering all `k > 0`.
-/

namespace OMA.R_Green37_green_37_lower_bound_R2

open Filter Green37
open scoped Asymptotics

/-- Even progression lengths `k = 2 * j` (`1 ≤ j`) with vanishing exponent error `c₁ j → 0`. -/
def H1 : Prop :=
  ∃ c₁ : ℕ → ℝ, Tendsto c₁ atTop (nhds 0) ∧
    ∀ j, 1 ≤ j →
      (fun N : ℕ ↦ (N : ℝ) ^ (1 - c₁ j)) =O[atTop] fun N ↦ (m N (2 * j) : ℝ)

/-- Odd progression lengths `k = 2 * j + 1` with vanishing exponent error `c₂ j → 0`. -/
def H2 : Prop :=
  ∃ c₂ : ℕ → ℝ, Tendsto c₂ atTop (nhds 0) ∧
    ∀ j, (fun N : ℕ ↦ (N : ℝ) ^ (1 - c₂ j)) =O[atTop] fun N ↦ (m N (2 * j + 1) : ℝ)

theorem main : H1 → H2 → type_of% @Green37.green_37_lower_bound := by
  rintro ⟨c₁, hc₁, h1⟩ ⟨c₂, hc₂, h2⟩
  refine ⟨fun k => if k % 2 = 0 then c₁ (k / 2) else c₂ (k / 2), ?_, ?_⟩
  · rw [Metric.tendsto_atTop] at hc₁ hc₂ ⊢
    intro ε hε
    rcases hc₁ ε hε with ⟨N₁, hN₁⟩
    rcases hc₂ ε hε with ⟨N₂, hN₂⟩
    refine ⟨2 * max N₁ N₂, fun k hk => ?_⟩
    have hdiv1 : N₁ ≤ k / 2 := by omega
    have hdiv2 : N₂ ≤ k / 2 := by omega
    by_cases hev : k % 2 = 0
    · simpa [hev] using hN₁ (k / 2) hdiv1
    · simpa [hev] using hN₂ (k / 2) hdiv2
  · intro k hk
    by_cases hev : k % 2 = 0
    · have hj : 1 ≤ k / 2 := by omega
      have hkj : 2 * (k / 2) = k := by omega
      simp only [if_pos hev]
      simpa [hkj] using h1 (k / 2) hj
    · have hkj : 2 * (k / 2) + 1 = k := by omega
      simp only [if_neg hev]
      simpa [hkj] using h2 (k / 2)

end OMA.R_Green37_green_37_lower_bound_R2
