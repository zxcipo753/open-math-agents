import FormalConjectures.ErdosProblems.«864»

/-!
# Reduction for Erdős Problem 864

We split subsets `A ⊆ {1, …, N}` with at most one repeated sum cleanly at the Sidon boundary:
* `H1`: Sidon sets (`IsSidon (A : Set ℕ)`, no repeated sums),
* `H2`: non-Sidon sets with a unique repeated sum (`¬ IsSidon (A : Set ℕ)`).
-/

namespace OMA.R_Erdos864_erdos_864_R4

open Filter

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Finset.Icc 1 N,
    IsSidon (A : Set ℕ) →
    (A.card : ℝ) ≤ (1 + ε) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Finset.Icc 1 N,
    Erdos864.HasAtMostOneRepeatedSum A → ¬ IsSidon (A : Set ℕ) →
    (A.card : ℝ) ≤ (1 + ε) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ)

theorem main : H1 → H2 → type_of% @Erdos864.erdos_864 := by
  intro h1 h2 ε hε
  filter_upwards [h1 ε hε, h2 ε hε] with N hN1 hN2 A hsub hrep
  by_cases hsid : IsSidon (A : Set ℕ)
  · exact hN1 A hsub hsid
  · exact hN2 A hsub hrep hsid

end OMA.R_Erdos864_erdos_864_R4
