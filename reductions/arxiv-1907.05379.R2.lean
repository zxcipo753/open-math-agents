import OMAStatements.S_arxiv_1907_05379

/-!
# Reduction for arXiv:1907.05379

We decouple convergence of the normalized expected longest convex chain `E L_n / n^(1/3) → 3`
into its two one-sided asymptotic bounds:
* `H1`: eventual upper bound `E L_n / n^(1/3) < 3 + ε`,
* `H2`: eventual lower bound `3 - ε < E L_n / n^(1/3)`.
-/

namespace OMA.R_arxiv_1907_05379_R2

open Filter

def H1 : Prop :=
  ∀ p₀ p₁ p₂ : ℝ × ℝ, AffineIndependent ℝ ![p₀, p₁, p₂] →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      OMA.S_arxiv_1907_05379.expectedLongest p₀ p₁ p₂ n / (n : ℝ) ^ ((1 : ℝ) / 3) < 3 + ε

def H2 : Prop :=
  ∀ p₀ p₁ p₂ : ℝ × ℝ, AffineIndependent ℝ ![p₀, p₁, p₂] →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      3 - ε < OMA.S_arxiv_1907_05379.expectedLongest p₀ p₁ p₂ n / (n : ℝ) ^ ((1 : ℝ) / 3)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1907_05379.main := by
  intro h1 h2 p₀ p₁ p₂ hind
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ n : ℕ in atTop,
      OMA.S_arxiv_1907_05379.expectedLongest p₀ p₁ p₂ n / (n : ℝ) ^ ((1 : ℝ) / 3) < 3 + ε ∧
      3 - ε < OMA.S_arxiv_1907_05379.expectedLongest p₀ p₁ p₂ n / (n : ℝ) ^ ((1 : ℝ) / 3) := by
    filter_upwards [h1 p₀ p₁ p₂ hind ε hε, h2 p₀ p₁ p₂ hind ε hε] with n hu hl
    exact ⟨hu, hl⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hu, hl⟩ := hN n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.R_arxiv_1907_05379_R2
