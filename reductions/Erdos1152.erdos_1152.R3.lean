import FormalConjectures.ErdosProblems.«1152»

/-!
# Symmetric vs. Asymmetric Node-Array Split for Erdős Problem 1152 (`R3`)

Splits `Erdos1152.erdos_1152` according to whether the triangular array of interpolation nodes
`nodes : ℕ → Finset ℝ` is symmetric around `0` (`∀ n, ∀ x ∈ nodes n, -x ∈ nodes n`, `H1`) or
asymmetric (`H2`).
-/

namespace OMA.R_Erdos1152_erdos_1152_R3

open Filter Topology MeasureTheory Polynomial

/-- Symmetric interpolation node arrays in Erdős Problem 1152. -/
def H1 : Prop :=
  ∀ nodes : ℕ → Finset ℝ, (∀ n, (nodes n).card = n) →
    (∀ n, ∀ x ∈ nodes n, x ∈ Set.Icc (-1 : ℝ) 1) →
    (∀ n, ∀ x ∈ nodes n, -x ∈ nodes n) →
    ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
      ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
        ∀ p : ℕ → ℝ[X],
          (∀ n : ℕ, 1 ≤ n → ((p n).natDegree : ℝ) < (1 + ε n) * n) →
          (∀ n, ∀ x ∈ nodes n, (p n).eval x = f x) →
            ∀ᵐ t ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)),
              ¬ Tendsto (fun n => (p n).eval t) atTop (𝓝 (f t))

/-- Asymmetric interpolation node arrays in Erdős Problem 1152. -/
def H2 : Prop :=
  ∀ nodes : ℕ → Finset ℝ, (∀ n, (nodes n).card = n) →
    (∀ n, ∀ x ∈ nodes n, x ∈ Set.Icc (-1 : ℝ) 1) →
    ¬ (∀ n, ∀ x ∈ nodes n, -x ∈ nodes n) →
    ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
      ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
        ∀ p : ℕ → ℝ[X],
          (∀ n : ℕ, 1 ≤ n → ((p n).natDegree : ℝ) < (1 + ε n) * n) →
          (∀ n, ∀ x ∈ nodes n, (p n).eval x = f x) →
            ∀ᵐ t ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)),
              ¬ Tendsto (fun n => (p n).eval t) atTop (𝓝 (f t))

theorem main : H1 → H2 → type_of% @Erdos1152.erdos_1152 := by
  intro h1 h2 nodes hcard hmem ε hεpos hεtend
  by_cases hsym : ∀ n, ∀ x ∈ nodes n, -x ∈ nodes n
  · exact h1 nodes hcard hmem hsym ε hεpos hεtend
  · exact h2 nodes hcard hmem hsym ε hεpos hεtend

end OMA.R_Erdos1152_erdos_1152_R3
