import OMAStatements.S_arxiv_2212_13719
import Mathlib

/-!
# Base Case k = 1 Simplification and Parity Split of Good-Triples Density (arxiv-2212.13719)

Evaluates the `k = 1` limit `1 - 1 / ((1 + 1)^2 / 4) = 0` directly in `main` and splits
higher `k ≥ 2` into even `k` and odd `k ≥ 3`.
-/

namespace OMA.R_arxiv_2212_13719_R2

open Filter OMA.S_arxiv_2212_13719
open scoped Topology

/-- Base case `k = 1`: `maxGoodTriples n 1 / C(n, 3) → 0`. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => (maxGoodTriples n 1 : ℝ) / (n.choose 3 : ℝ)) atTop (𝓝 (0 : ℝ))

/-- Even parameters `k ≥ 2`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → Even k →
    Tendsto (fun n : ℕ => (maxGoodTriples n k : ℝ) / (n.choose 3 : ℝ))
      atTop (𝓝 (1 - 1 / (((k + 1) ^ 2 / 4 : ℕ) : ℝ)))

/-- Odd parameters `k ≥ 3`. -/
def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Odd k →
    Tendsto (fun n : ℕ => (maxGoodTriples n k : ℝ) / (n.choose 3 : ℝ))
      atTop (𝓝 (1 - 1 / (((k + 1) ^ 2 / 4 : ℕ) : ℝ)))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2212_13719.main := by
  intro h1 h2 h3 k hk
  by_cases hk1 : k = 1
  · subst hk1
    have hval : (1 : ℝ) - 1 / ((((1 + 1) ^ 2 / 4 : ℕ) : ℝ)) = 0 := by norm_num
    rw [hval]
    exact h1
  · rcases Nat.even_or_odd k with hev | hodd
    · exact h2 k (by omega) hev
    · exact h3 k (by obtain ⟨r, hr⟩ := hodd; omega) hodd

end OMA.R_arxiv_2212_13719_R2
