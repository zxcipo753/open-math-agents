import OMAStatements.S_arxiv_2401_05843

namespace OMA.R_arxiv_2401_05843_R2

open OMA.S_arxiv_2401_05843

/-- No Salem number of degree at most 44 lies in the open interval (a^{-1}, b^{-1}). -/
def H1 : Prop :=
  ∀ τ : ℝ, IsSalem τ → (minpoly ℤ τ).natDegree ≤ 44 → ∀ a b : ℝ,
    (0 < a ∧ a < 1 ∧ -1 + a + a ^ 31 = 0) →
    (0 < b ∧ b < 1 ∧ -1 + b + b ^ 12 = 0) →
    ¬ (a⁻¹ < τ ∧ τ < b⁻¹)

/-- No Salem number of degree strictly exceeding 44 lies in the open interval (a^{-1}, b^{-1}). -/
def H2 : Prop :=
  ∀ τ : ℝ, IsSalem τ → 44 < (minpoly ℤ τ).natDegree → ∀ a b : ℝ,
    (0 < a ∧ a < 1 ∧ -1 + a + a ^ 31 = 0) →
    (0 < b ∧ b < 1 ∧ -1 + b + b ^ 12 = 0) →
    ¬ (a⁻¹ < τ ∧ τ < b⁻¹)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2401_05843.main := by
  intro h1 h2 τ hS a b ha hb
  by_cases hdeg : (minpoly ℤ τ).natDegree ≤ 44
  · exact h1 τ hS hdeg a b ha hb
  · exact h2 τ hS (by omega) a b ha hb

end OMA.R_arxiv_2401_05843_R2
