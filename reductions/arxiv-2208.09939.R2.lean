import OMAStatements.S_arxiv_2208_09939
import Mathlib

/-!
# Low-Dimensional vs Higher-Dimensional Split for Cylindrical Balls (arxiv-2208.09939)

Separates the existence of a cylindrical ball around an isolated critical point of a
smooth function on an open subset of `ℝ^n` into low ambient dimensions (`n ≤ 2`) and
higher ambient dimensions (`3 ≤ n`).
-/

namespace OMA.R_arxiv_2208_09939_R2

open scoped ContDiff
open OMA.S_arxiv_2208_09939

/-- Low-dimensional isolated critical points (`n ≤ 2`). -/
def H1 : Prop :=
  ∀ (n : ℕ) (U : Set (Coordinates n)) (f : Coordinates n → ℝ) (x₀ : Coordinates n),
    n ≤ 2 → IsOpen U → x₀ ∈ U → ContDiffOn ℝ ∞ f U → fderiv ℝ f x₀ = 0 →
    (∀ x ∈ U, x ≠ x₀ → fderiv ℝ f x ≠ 0) →
    ∃ H : Set (Coordinates n), IsCylindricalBall U f x₀ H

/-- Higher-dimensional isolated critical points (`3 ≤ n`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (U : Set (Coordinates n)) (f : Coordinates n → ℝ) (x₀ : Coordinates n),
    3 ≤ n → IsOpen U → x₀ ∈ U → ContDiffOn ℝ ∞ f U → fderiv ℝ f x₀ = 0 →
    (∀ x ∈ U, x ≠ x₀ → fderiv ℝ f x ≠ 0) →
    ∃ H : Set (Coordinates n), IsCylindricalBall U f x₀ H

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2208_09939.main := by
  intro h1 h2 n U f x₀ hU hx₀ hf hcrit hiso
  by_cases hn : n ≤ 2
  · exact h1 n U f x₀ hn hU hx₀ hf hcrit hiso
  · exact h2 n U f x₀ (by omega) hU hx₀ hf hcrit hiso

end OMA.R_arxiv_2208_09939_R2
