import OMAStatements.S_wp_nagata_s_conjecture_on_curves

namespace OMA.R_wp_nagata_s_conjecture_on_curves_R2

open OMA.S_wp_nagata_s_conjecture_on_curves

def H1 : Prop :=
  ∀ r : ℕ, 10 ≤ r → r % 2 = 0 →
    ∃ E : ℕ → MvPolynomial (Fin r × Fin 2) ℂ,
      (∀ n, E n ≠ 0) ∧ (∃ p, outside E p) ∧
      ∀ p, outside E p → ∀ F : PlanePoly, F ≠ 0 → 0 < F.totalDegree →
        ∀ m : Fin r → ℕ, (∀ i, F ∈ pointIdeal (p i) ^ m i) →
          (∑ i, (m i : ℝ)) < (F.totalDegree : ℝ) * Real.sqrt (r : ℝ)

def H2 : Prop :=
  ∀ r : ℕ, 10 ≤ r → r % 2 = 1 →
    ∃ E : ℕ → MvPolynomial (Fin r × Fin 2) ℂ,
      (∀ n, E n ≠ 0) ∧ (∃ p, outside E p) ∧
      ∀ p, outside E p → ∀ F : PlanePoly, F ≠ 0 → 0 < F.totalDegree →
        ∀ m : Fin r → ℕ, (∀ i, F ∈ pointIdeal (p i) ^ m i) →
          (∑ i, (m i : ℝ)) < (F.totalDegree : ℝ) * Real.sqrt (r : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_wp_nagata_s_conjecture_on_curves.main := by
  intro hev hodd r hr
  by_cases hp : r % 2 = 0
  · exact hev r hr hp
  · exact hodd r hr (by omega)

end OMA.R_wp_nagata_s_conjecture_on_curves_R2
