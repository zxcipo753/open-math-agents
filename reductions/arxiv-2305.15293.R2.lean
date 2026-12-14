import OMAStatements.S_arxiv_2305_15293
import Mathlib

/-!
# Rank-1 vs Higher-Rank Split of Conditional L-Function Zero-Density Support (arxiv-2305.15293)

Splits the GRH-conditional Fourier-support agreement conjecture for `n > 0` into the
base case `n = 1` and higher degrees `2 ≤ n`.
-/

namespace OMA.R_arxiv_2305_15293_R2

open Set OMA.S_arxiv_2305_15293

/-- Base case `n = 1`. -/
def H1 : Prop :=
  grh → ∀ α A : ℝ,
    1 / 2 ≤ α → α ≤ 3 / 4 → 0 ≤ A → cancellation 1 α A →
    ∀ φ : SchwartzMap ℝ ℝ, (∀ x, φ (-x) = φ x) →
    let σ := min (5 / 2) (2 + (6 - 8 * α) / (2 * (1 : ℝ) - 1 + 2 * A + 4 * α)) / 1
    tsupport (fourier φ) ⊆ Ioo (-σ) σ → agrees 1 φ

/-- Higher cases `2 ≤ n`. -/
def H2 : Prop :=
  grh → ∀ n : ℕ, 2 ≤ n → ∀ α A : ℝ,
    1 / 2 ≤ α → α ≤ 3 / 4 → 0 ≤ A → cancellation n α A →
    ∀ φ : SchwartzMap ℝ ℝ, (∀ x, φ (-x) = φ x) →
    let σ := min (5 / 2) (2 + (6 - 8 * α) / (2 * (n : ℝ) - 1 + 2 * A + 4 * α)) / n
    tsupport (fourier φ) ⊆ Ioo (-σ) σ → agrees n φ

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2305_15293.main := by
  intro h1 h2 hgrh n hn α A hα1 hα2 hA hcan φ hev _σ hsupp
  by_cases hn1 : n = 1
  · subst hn1
    dsimp only [_σ] at hsupp
    simpa only [Nat.cast_one] using h1 hgrh α A hα1 hα2 hA hcan φ hev (by simpa only [Nat.cast_one] using hsupp)
  · exact h2 hgrh n (by omega) α A hα1 hα2 hA hcan φ hev hsupp

end OMA.R_arxiv_2305_15293_R2
