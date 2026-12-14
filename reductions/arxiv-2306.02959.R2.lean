import OMAStatements.S_arxiv_2306_02959

namespace OMA.R_arxiv_2306_02959_R2

open OMA.S_arxiv_2306_02959

/-- Upper bound on the hyperbolic optimization query complexity. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (r : ℝ), 2 ≤ d → 0 < r →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ∃ N : ℕ, (N : ℝ) ≤ C * (curvatureFactor r * d) * Real.log (1 / ε) ∧
          SolvesWithin d r ε N

/-- Lower bound on the hyperbolic optimization query complexity. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (d : ℕ) (r : ℝ), 2 ≤ d → 0 < r →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
        ∀ N : ℕ, (N : ℝ) < c * (curvatureFactor r * d) * Real.log (1 / ε) →
          ¬ SolvesWithin d r ε N

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2306_02959.main := by
  intro h1 h2
  rcases h1 with ⟨C, hC, hU⟩
  rcases h2 with ⟨c, hc, hL⟩
  exact ⟨c, C, hc, hC, fun d r hd hr => ⟨hU d r hd hr, hL d r hd hr⟩⟩

end OMA.R_arxiv_2306_02959_R2
