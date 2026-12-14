import OMAStatements.S_arxiv_2009_04379
import Mathlib

/-!
# Summability and Exact-Value Evaluation Split of arxiv-2009.04379

Separates convergence (`Summable`) of the Ramanujan-type hypergeometric series from
evaluating its infinite sum to `5390 / Real.pi`.
-/

namespace OMA.R_arxiv_2009_04379_R2

open OMA.S_arxiv_2009_04379

/-- Convergence (`Summable`) of the series. -/
def H1 : Prop :=
  Summable (fun k : ℕ =>
    (4290 * (k : ℝ) + 367) / (3136 : ℝ) ^ k *
      ((Nat.choose (2 * k) k : ℝ) * (T k 14 1 : ℝ) * (T k 17 16 : ℝ)))

/-- Exact evaluation of the infinite sum to `5390 / π`. -/
def H2 : Prop :=
  (∑' k : ℕ,
    (4290 * (k : ℝ) + 367) / (3136 : ℝ) ^ k *
      ((Nat.choose (2 * k) k : ℝ) * (T k 14 1 : ℝ) * (T k 17 16 : ℝ))) =
    5390 / Real.pi

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2009_04379.main := by
  intro h1 h2
  exact h2 ▸ h1.hasSum

end OMA.R_arxiv_2009_04379_R2
