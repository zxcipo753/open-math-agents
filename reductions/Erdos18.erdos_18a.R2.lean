import FormalConjectures.ErdosProblems.«18»

/-!
# Factorial-Subsequence Reduction (`m = n!`) for Erdős Problem 18a (`R2`)

Reduces `Erdos18.erdos_18a` to the factorial subsequence `m = n!`:
- `H1`: Existence of `C > 0` such that arbitrarily large `n` satisfy
  `practicalH (n!) < (log (log (n!))) ^ C`.
- `H2`: Every positive factorial `n!` (`1 ≤ n`) is a practical number (`Nat.IsPractical n.factorial`).

Uses `Nat.self_le_factorial` unconditionally to pass from arbitrarily large `n` to
`∃ᶠ m in Filter.atTop`.
-/

namespace OMA.R_Erdos18_erdos_18a_R2

open Filter Real Erdos18

/-- Arbitrarily large `n` satisfy the poly-`log log` bound at `m = n!`. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ n ≥ N,
    (practicalH n.factorial : ℝ) < (log (log (n.factorial : ℝ))) ^ C

/-- Every factorial `n!` (`1 ≤ n`) is a practical number. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Nat.IsPractical n.factorial

theorem main : H1 → H2 → type_of% @Erdos18.erdos_18a := by
  rintro ⟨C, hC, h1⟩ h2
  refine ⟨C, hC, ?_⟩
  rw [Filter.frequently_atTop]
  intro N
  rcases h1 (max N 1) with ⟨n, hn, hlt⟩
  have hNle : N ≤ n.factorial := le_trans (le_trans (le_max_left N 1) hn) (Nat.self_le_factorial n)
  have h1le : 1 ≤ n := le_trans (le_max_right N 1) hn
  exact ⟨n.factorial, hNle, h2 n h1le, hlt⟩

end OMA.R_Erdos18_erdos_18a_R2
