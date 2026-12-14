import OMAStatements.S_arxiv_2210_05851


/-!
Reduction R2 for `arxiv-2210.05851`.
-/

namespace OMA.R_arxiv_2210_05851_R2

open OMA.S_arxiv_2210_05851
open MeasureTheory Set
open scoped ContDiff

def H1 : Prop :=
  ∀ (φ a : Domain 1 → ℝ),
    ContDiffOn ℝ ∞ φ (unitDomain 1) →
    ContDiff ℝ ∞ a → tsupport a ⊆ unitDomain 1 →
    (∀ p ∈ unitDomain 1, normal φ p ≠ 0) →
    (∀ p ∈ tsupport a, (along (normal φ) (frequencyHessian φ) p).det ≠ 0) →
    (∀ p ∈ unitDomain 1, ∃ c : ℝ,
      along (normal φ) (along (normal φ) (frequencyHessian φ)) p =
        c • along (normal φ) (frequencyHessian φ) p) →
    ∀ q : ℝ, 2 * ((1 : ℝ) + 1) / (1 : ℝ) < q →
      ∃ C : ℝ, 0 < C ∧
        ∀ (N : ℝ), 1 ≤ N → ∀ f : Space 1 → ℂ, MemLp f ⊤ volume →
          eLpNorm (oscillatory φ a N f) (ENNReal.ofReal q) volume ≤
            ENNReal.ofReal (C * Real.rpow N (-((1 : ℝ) + 1) / q)) *
              eLpNorm f ⊤ volume

def H2 : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (φ a : Domain m → ℝ),
    ContDiffOn ℝ ∞ φ (unitDomain m) →
    ContDiff ℝ ∞ a → tsupport a ⊆ unitDomain m →
    (∀ p ∈ unitDomain m, normal φ p ≠ 0) →
    (∀ p ∈ tsupport a, (along (normal φ) (frequencyHessian φ) p).det ≠ 0) →
    (∀ p ∈ unitDomain m, ∃ c : ℝ,
      along (normal φ) (along (normal φ) (frequencyHessian φ)) p =
        c • along (normal φ) (frequencyHessian φ) p) →
    ∀ q : ℝ, 2 * ((m : ℝ) + 1) / (m : ℝ) < q →
      ∃ C : ℝ, 0 < C ∧
        ∀ (N : ℝ), 1 ≤ N → ∀ f : Space m → ℂ, MemLp f ⊤ volume →
          eLpNorm (oscillatory φ a N f) (ENNReal.ofReal q) volume ≤
            ENNReal.ofReal (C * Real.rpow N (-((m : ℝ) + 1) / q)) *
              eLpNorm f ⊤ volume

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2210_05851.main := by
  intro hm1 hm2 m hm φ a hφ ha hsupp hnorm hdet hcol q hq
  dsimp only [H1, H2] at hm1 hm2
  by_cases h1 : m = 1
  · subst h1
    simpa using hm1 φ a hφ ha hsupp hnorm hdet hcol q (by simpa using hq)
  · exact hm2 m (by omega) φ a hφ ha hsupp hnorm hdet hcol q hq

end OMA.R_arxiv_2210_05851_R2
