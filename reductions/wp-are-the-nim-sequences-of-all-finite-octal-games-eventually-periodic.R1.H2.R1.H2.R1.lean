import OMAReductions.R_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic_R1_H2_R1

/-!
# Code-Length Threshold Split (`L = 2` vs. `3 ≤ L`) for `wp-are-the-nim-sequences-of-all-finite-octal-games-eventually-periodic.R1.H2.R1.H2`

Splits the Guy-Smith periodicity window conjecture for multi-digit zero-splitting octal games
`4.d₁...d_L` (`2 ≤ L`) cleanly at the shortest open code length `L = 2`:
- `H1`: two-digit zero-splitting octal games `4.d₁d₂` (`L = 2`, `d 2 ≠ 0`);
- `H2`: longer zero-splitting octal games `4.d₁...d_L` (`3 ≤ L`, `d L ≠ 0`).
-/

namespace OMA.R_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic_R1_H2_R1_H2_R1

open OMA.S_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic

/-- Two-digit zero-splitting octal games (`L = 2`, `d 0 = 4`, `d 2 ≠ 0`). -/
def H1 : Prop :=
  ∀ d : ℕ → ℕ, IsOctal d → d 0 = 4 → d 2 ≠ 0 → (∀ k : ℕ, 2 < k → d k = 0) →
    ∃ p N₀ : ℕ, 1 ≤ p ∧ 1 ≤ N₀ ∧
      ∀ m : ℕ, N₀ ≤ m → m < 2 * N₀ + p + 2 → nimValue d (m + p) = nimValue d m

/-- Longer zero-splitting octal games (`3 ≤ L`, `d 0 = 4`, `d L ≠ 0`). -/
def H2 : Prop :=
  ∀ (L : ℕ) (d : ℕ → ℕ), 3 ≤ L → IsOctal d → d 0 = 4 → d L ≠ 0 → (∀ k : ℕ, L < k → d k = 0) →
    ∃ p N₀ : ℕ, 1 ≤ p ∧ 1 ≤ N₀ ∧
      ∀ m : ℕ, N₀ ≤ m → m < 2 * N₀ + p + L → nimValue d (m + p) = nimValue d m

theorem main :
    H1 → H2 →
      OMA.R_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic_R1_H2_R1.H2 := by
  intro h1 h2 L d hL hoct hd0 hdL hzero
  by_cases hL2 : L = 2
  · subst hL2
    exact h1 d hoct hd0 hdL hzero
  · exact h2 L d (by omega) hoct hd0 hdL hzero

end OMA.R_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic_R1_H2_R1_H2_R1
