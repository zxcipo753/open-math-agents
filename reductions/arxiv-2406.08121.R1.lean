import OMAStatements.S_arxiv_2406_08121

namespace OMA.R_arxiv_2406_08121_R1

open OMA.S_arxiv_2406_08121
open Filter
open scoped BigOperators Topology

def H1 : Prop :=
  ∀ Z : ℂ → ℂ, IsZeta Z → RH Z →
    ∀ (n : Fin 1 → ℕ), (∀ i, 0 < n i) →
      ∃ zeros : ℝ → Finset ℂ,
        (∀ T z, z ∈ zeros T ↔ Z z = 0 ∧ 0 < z.im ∧ z.im ≤ T) ∧
        Tendsto (fun T : ℝ => meanMoment Z n (zeros T) / predictedMoment n T)
          atTop (𝓝 1)

def H2 : Prop :=
  ∀ Z : ℂ → ℂ, IsZeta Z → RH Z →
    ∀ (k : ℕ) (n : Fin k → ℕ), 2 ≤ k → (∀ i, 0 < n i) →
      ∃ zeros : ℝ → Finset ℂ,
        (∀ T z, z ∈ zeros T ↔ Z z = 0 ∧ 0 < z.im ∧ z.im ≤ T) ∧
        Tendsto (fun T : ℝ => meanMoment Z n (zeros T) / predictedMoment n T)
          atTop (𝓝 1)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2406_08121.main := by
  intro hk1 hk2 Z hZ hRH k n hk hn
  by_cases h1 : k = 1
  · subst h1
    exact hk1 Z hZ hRH n hn
  · exact hk2 Z hZ hRH k n (by omega) hn

end OMA.R_arxiv_2406_08121_R1
