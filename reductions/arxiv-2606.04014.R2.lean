import OMAStatements.S_arxiv_2606_04014

namespace OMA.R_arxiv_2606_04014_R2

open OMA.S_arxiv_2606_04014

def H1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K 2] (n : ℕ), 2 ≤ n →
    ∀ f : Series K n, f ∈ (variablePowerIdeal 1 : Ideal (Series K n)) ^ 2 →
      Module.Finite K (MilnorAlgebra f) →
      let μ := Module.finrank K (MilnorAlgebra f)
      let t : ℝ := min 1 ((n : ℝ) / (1 + Real.rpow (μ : ℝ) (1 / (n : ℝ))))
      t - ((n : ℝ) - 1 - t) / (2 : ℝ) ≤ fPureThreshold 2 f

def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ 2 →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (n : ℕ), 2 ≤ n →
      ∀ f : Series K n, f ∈ (variablePowerIdeal 1 : Ideal (Series K n)) ^ 2 →
        Module.Finite K (MilnorAlgebra f) →
        let μ := Module.finrank K (MilnorAlgebra f)
        let t : ℝ := min 1 ((n : ℝ) / (1 + Real.rpow (μ : ℝ) (1 / (n : ℝ))))
        t - ((n : ℝ) - 1 - t) / (p : ℝ) ≤ fPureThreshold p f

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2606_04014.main := by
  intro hp2 hpodd p hp K _ _ _ n hn f hf hfin
  dsimp only [H1, H2] at hp2 hpodd
  dsimp only
  by_cases h2 : p = 2
  · subst h2
    simpa using hp2 K n hn f hf hfin
  · exact hpodd p hp h2 K n hn f hf hfin

end OMA.R_arxiv_2606_04014_R2
