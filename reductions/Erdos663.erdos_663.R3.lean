import FormalConjectures.ErdosProblems.«663»

/-!
Separates the base consecutive-pair case `k = 2` from the general multi-factor regime `k ≥ 3`.
-/

namespace OMA.R_Erdos663_erdos_663_R3

open Filter Asymptotics
open scoped BigOperators

/-- Consecutive-pair base case `k = 2`. -/
def H1 : Prop :=
  ∃ error : ℕ → ℝ,
    error =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ n in atTop,
      let P : ℕ := ∏ i ∈ Finset.Icc 1 2, (n + i)
      ∃ q : ℕ, q.Prime ∧ ¬ q ∣ P ∧ (∀ p : ℕ, p.Prime → ¬ p ∣ P → q ≤ p) ∧
        (q : ℝ) < (1 + error n) * Real.log n

/-- General block lengths `k ≥ 3`. -/
def H2 : Prop :=
  ∀ k ≥ 3, ∃ error : ℕ → ℝ,
    error =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ n in atTop,
      let P : ℕ := ∏ i ∈ Finset.Icc 1 k, (n + i)
      ∃ q : ℕ, q.Prime ∧ ¬ q ∣ P ∧ (∀ p : ℕ, p.Prime → ¬ p ∣ P → q ≤ p) ∧
        (q : ℝ) < (1 + error n) * Real.log n

theorem main : H1 → H2 → type_of% @Erdos663.erdos_663 := by
  intro h1 h2 k hk
  by_cases hk2 : k = 2
  · subst hk2
    exact h1
  · exact h2 k (by omega)

end OMA.R_Erdos663_erdos_663_R3
