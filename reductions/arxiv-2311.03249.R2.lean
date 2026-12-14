import OMAStatements.S_arxiv_2311_03249

namespace OMA.R_arxiv_2311_03249_R2

open OMA.S_arxiv_2311_03249

/-- Multicolour Erdos-Hajnal conjecture when the ambient palette matches the pattern palette (s = t). -/
def H1 : Prop :=
  ∀ (k t : ℕ), 2 ≤ k → 2 ≤ t →
    ∀ pattern : EdgeColoring k t, IsSymmetric pattern → UsesEveryColor pattern →
      ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
        ∀ n : ℕ, k ≤ n →
          ∀ c : EdgeColoring n t, IsSymmetric c → ¬ ContainsPattern c pattern →
            ∃ S : Finset (Fin n), MissesAColor c S ∧
              C * Real.rpow (n : ℝ) ε ≤ (S.card : ℝ)

/-- Multicolour Erdos-Hajnal conjecture when the ambient coloring uses strictly more colors than the pattern (t < s). -/
def H2 : Prop :=
  ∀ (k t s : ℕ), 2 ≤ k → 2 ≤ t → t < s →
    ∀ pattern : EdgeColoring k t, IsSymmetric pattern → UsesEveryColor pattern →
      ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
        ∀ n : ℕ, k ≤ n →
          ∀ c : EdgeColoring n s, IsSymmetric c → ¬ ContainsPattern c pattern →
            ∃ S : Finset (Fin n), MissesAColor c S ∧
              C * Real.rpow (n : ℝ) ε ≤ (S.card : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2311_03249.main := by
  intro h1 h2 k t s hk ht hts pattern hsym huse
  rcases eq_or_lt_of_le hts with rfl | hlt
  · exact h1 k t hk ht pattern hsym huse
  · exact h2 k t s hk ht hlt pattern hsym huse

end OMA.R_arxiv_2311_03249_R2
