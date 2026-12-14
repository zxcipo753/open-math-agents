import OMAStatements.S_arxiv_2411_07234
import Mathlib

/-!
# Base-Case Discharge (`k = 1`) and 3-Mixing vs Higher-Order Split (arxiv-2411.07234)

Unconditionally discharges the `k = 1` case of Rokhlin's multiple mixing conjecture directly
from the strong 2-mixing hypothesis, reducing the conjecture to 3-mixing (`k = 2`) and
higher-order mixing (`3 ≤ k`).
-/

namespace OMA.R_arxiv_2411_07234_R2

open Filter Topology MeasureTheory OMA.S_arxiv_2411_07234
open scoped BigOperators

/-- Three-fold mixing (`k = 2`) from strong 2-mixing. -/
def H1 : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X),
    MeasurePreserving T μ μ →
    (∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => μ (A ∩ (⇑T)^[n] '' B)) atTop (𝓝 (μ A * μ B))) →
    ∀ A : Fin 3 → Set X, (∀ i, MeasurableSet (A i)) →
      Tendsto
        (fun gaps : Fin 2 → ℕ =>
          μ (⋂ i : Fin 3,
            (⇑T)^[∑ j : Fin 2, if j.val < i.val then gaps j else 0] '' A i))
        atTop (𝓝 (∏ i : Fin 3, μ (A i)))

/-- Higher-order multiple mixing (`3 ≤ k`) from strong 2-mixing. -/
def H2 : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X),
    MeasurePreserving T μ μ →
    (∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => μ (A ∩ (⇑T)^[n] '' B)) atTop (𝓝 (μ A * μ B))) →
    ∀ k : ℕ, 3 ≤ k →
      ∀ A : Fin (k + 1) → Set X, (∀ i, MeasurableSet (A i)) →
        Tendsto
          (fun gaps : Fin k → ℕ =>
            μ (⋂ i : Fin (k + 1),
              (⇑T)^[∑ j : Fin k, if j.val < i.val then gaps j else 0] '' A i))
          atTop (𝓝 (∏ i : Fin (k + 1), μ (A i)))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2411_07234.main := by
  intro h1 h2 X _ μ _ T hmp hmix k hk A hA
  by_cases hk1 : k = 1
  · subst hk1
    have h2m := hmix (A 0) (A 1) (hA 0) (hA 1)
    have hcomp : Tendsto (fun gaps : Fin 1 → ℕ => μ (A 0 ∩ (⇑T)^[gaps 0] '' A 1))
        atTop (𝓝 (μ (A 0) * μ (A 1))) :=
      h2m.comp (Filter.tendsto_atTop.mpr fun b =>
        Filter.eventually_atTop.mpr ⟨fun _ => b, fun g hg => hg 0⟩)
    have heq : (fun gaps : Fin 1 → ℕ =>
        μ (⋂ i : Fin 2, (⇑T)^[∑ j : Fin 1, if j.val < i.val then gaps j else 0] '' A i)) =
        (fun gaps : Fin 1 → ℕ => μ (A 0 ∩ (⇑T)^[gaps 0] '' A 1)) := by
      funext gaps
      congr 1
      ext x
      simp [Fin.forall_fin_two]
    have hprod : (∏ i : Fin 2, μ (A i)) = μ (A 0) * μ (A 1) := by
      simp [Fin.prod_univ_two]
    rw [heq, hprod]
    exact hcomp
  · by_cases hk2 : k = 2
    · subst hk2
      exact h1 X μ T hmp hmix A hA
    · exact h2 X μ T hmp hmix k (by omega) A hA

end OMA.R_arxiv_2411_07234_R2
