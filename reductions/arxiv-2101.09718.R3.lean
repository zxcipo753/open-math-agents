import OMAStatements.S_arxiv_2101_09718

/-!
# Reduction for arXiv:2101.09718

We decouple the asymptotic limit `count k / (10 * log k) → 1` into its two one-sided bounds:
* `H1`: eventual upper bound `< 1 + ε`,
* `H2`: eventual lower bound `> 1 - ε`.
-/

namespace OMA.R_arxiv_2101_09718_R3

open Filter

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    (OMA.S_arxiv_2101_09718.count k : ℝ) / (10 * Real.log k) < 1 + ε

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    1 - ε < (OMA.S_arxiv_2101_09718.count k : ℝ) / (10 * Real.log k)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2101_09718.main := by
  intro h1 h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ k : ℕ in atTop,
      (OMA.S_arxiv_2101_09718.count k : ℝ) / (10 * Real.log k) < 1 + ε ∧
      1 - ε < (OMA.S_arxiv_2101_09718.count k : ℝ) / (10 * Real.log k) := by
    filter_upwards [h1 ε hε, h2 ε hε] with k hu hl
    exact ⟨hu, hl⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨hu, hl⟩ := hN k hk
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.R_arxiv_2101_09718_R3
