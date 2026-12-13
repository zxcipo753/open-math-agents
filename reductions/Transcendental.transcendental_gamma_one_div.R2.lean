import FormalConjectures.Wikipedia.Transcendental

/-!
# Chudnovsky Finite-Set Split (`n ∈ {2, 3, 4, 6}` vs. `n ∉ {2, 3, 4, 6}`) for `Transcendental.transcendental_gamma_one_div.R2`

Separates `Transcendental ℚ (1 / n : ℝ).Gamma` (`2 ≤ n`) into the classically resolved Chudnovsky
cases `n ∈ {2, 3, 4, 6}` (`H1`) and the remaining open denominators `n ∉ {2, 3, 4, 6}` (`H2`).
-/

namespace OMA.R_Transcendental_transcendental_gamma_one_div_R2

/-- Chudnovsky cases: `Γ(1/2)`, `Γ(1/3)`, `Γ(1/4)`, and `Γ(1/6)` are transcendental over `ℚ`. -/
def H1 : Prop :=
  Transcendental ℚ (1 / (2 : ℕ) : ℝ).Gamma ∧
  Transcendental ℚ (1 / (3 : ℕ) : ℝ).Gamma ∧
  Transcendental ℚ (1 / (4 : ℕ) : ℝ).Gamma ∧
  Transcendental ℚ (1 / (6 : ℕ) : ℝ).Gamma

/-- Open denominators (`n = 5` and `7 ≤ n`): `Γ(1/n)` is transcendental over `ℚ`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≠ 2 → n ≠ 3 → n ≠ 4 → n ≠ 6 →
    Transcendental ℚ (1 / n : ℝ).Gamma

theorem main : H1 → H2 → type_of% @Transcendental.transcendental_gamma_one_div := by
  rintro ⟨h2, h3, h4, h6⟩ hrest n hn
  by_cases hn2 : n = 2
  · subst hn2; exact h2
  · by_cases hn3 : n = 3
    · subst hn3; exact h3
    · by_cases hn4 : n = 4
      · subst hn4; exact h4
      · by_cases hn6 : n = 6
        · subst hn6; exact h6
        · exact hrest n hn hn2 hn3 hn4 hn6

end OMA.R_Transcendental_transcendental_gamma_one_div_R2
