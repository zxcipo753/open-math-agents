import OMAStatements.S_wp_hartmanis_stearns_conjecture

/-!
# Base Split (`b = 2` Binary vs. `3 ≤ b`) for the Hartmanis–Stearns Real-Time Computability Conjecture (`R1`)

Splits `wp-hartmanis-stearns-conjecture` into binary expansions (`b = 2`, `H1`) and higher bases
(`3 ≤ b`, `H2`).
-/

open OMA.S_wp_hartmanis_stearns_conjecture

namespace OMA.R_wp_hartmanis_stearns_conjecture_R2

/-- Binary (`b = 2`) Hartmanis–Stearns conjecture. -/
def H1 : Prop :=
  ∀ (x : ℝ) (w : ℕ → Fin 2), RealTimeComputable w →
    Int.fract x = ∑' n : ℕ, ((w n : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) →
    (∃ q : ℚ, (q : ℝ) = x) ∨ Transcendental ℚ x

/-- Higher-base (`3 ≤ b`) Hartmanis–Stearns conjecture. -/
def H2 : Prop :=
  ∀ (b : ℕ), 3 ≤ b → ∀ (x : ℝ) (w : ℕ → Fin b), RealTimeComputable w →
    Int.fract x = ∑' n : ℕ, ((w n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1) →
    (∃ q : ℚ, (q : ℝ) = x) ∨ Transcendental ℚ x

theorem main : H1 → H2 → type_of% @OMA.S_wp_hartmanis_stearns_conjecture.main := by
  intro h1 h2 b hb x w hrt hfrac
  by_cases hb2 : b = 2
  · subst hb2
    simpa only [Nat.cast_ofNat] using h1 x w hrt (by simpa only [Nat.cast_ofNat] using hfrac)
  · exact h2 b (by omega) x w hrt hfrac

end OMA.R_wp_hartmanis_stearns_conjecture_R2
