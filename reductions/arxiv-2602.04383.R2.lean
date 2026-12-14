import OMAStatements.S_arxiv_2602_04383

namespace OMA.R_arxiv_2602_04383_R2

open MeasureTheory ProbabilityTheory OMA.S_arxiv_2602_04383

/-- Necessity: replica-symmetric free-energy limit implies the AT-line inequality. -/
def H1 : Prop :=
  ∀ β h q : ℝ, 0 < β → 0 < h → 0 ≤ q →
    q = (∫ z, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1)) →
    Filter.Tendsto (fun N : ℕ => F N β h) Filter.atTop (nhds (RS β h q)) →
      β ^ 2 * (∫ z, 1 / Real.cosh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1)) ≤ 1

/-- Sufficiency: the AT-line inequality implies convergence to the replica-symmetric free energy. -/
def H2 : Prop :=
  ∀ β h q : ℝ, 0 < β → 0 < h → 0 ≤ q →
    q = (∫ z, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1)) →
    β ^ 2 * (∫ z, 1 / Real.cosh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1)) ≤ 1 →
      Filter.Tendsto (fun N : ℕ => F N β h) Filter.atTop (nhds (RS β h q))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2602_04383.main := by
  intro h1 h2 β h q hβ hh hq hfix
  exact ⟨h1 β h q hβ hh hq hfix, h2 β h q hβ hh hq hfix⟩

end OMA.R_arxiv_2602_04383_R2
