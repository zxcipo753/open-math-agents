import FormalConjectures.ErdosProblems.«352»

/-!
# Bounded vs. Unbounded Measurable-Set Split for Erdős Problem 352 (`R3`)

Splits `Erdos352.erdos_352` (`∃ c > 0, ∀ A : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet A → ℙ A ≥ c.toEReal → ...`)
into:
- `H1`: bounded measurable subsets (`Bornology.IsBounded A`),
- `H2`: unbounded measurable subsets (`¬ Bornology.IsBounded A`).

Recombines the positive area thresholds `c₁, c₂ > 0` via `c = max c₁ c₂ > 0`.
-/

namespace OMA.R_Erdos352_erdos_352_R3

open MeasureTheory

/-- Bounded measurable-set regime of Erdős Problem 352. -/
def H1 : Prop :=
  ∃ c > (0 : ℝ), ∀ A : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet A → Bornology.IsBounded A →
    (volume A : EReal) ≥ c.toEReal →
      ∃ t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
        (∀ p : Fin 3, t.points p ∈ A) ∧
        EuclideanGeometry.triangle_area (t.points 0) (t.points 1) (t.points 2) = 1

/-- Unbounded measurable-set regime of Erdős Problem 352. -/
def H2 : Prop :=
  ∃ c > (0 : ℝ), ∀ A : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet A → ¬ Bornology.IsBounded A →
    (volume A : EReal) ≥ c.toEReal →
      ∃ t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
        (∀ p : Fin 3, t.points p ∈ A) ∧
        EuclideanGeometry.triangle_area (t.points 0) (t.points 1) (t.points 2) = 1

theorem main : H1 → H2 → type_of% @Erdos352.erdos_352 := by
  rintro ⟨c1, hc1, h1⟩ ⟨c2, hc2, h2⟩
  refine ⟨max c1 c2, lt_of_lt_of_le hc1 (le_max_left _ _), fun A hmeas hvol => ?_⟩
  have hle1 : (c1 : EReal) ≤ (max c1 c2 : ℝ) := EReal.coe_le_coe_iff.mpr (le_max_left c1 c2)
  have hle2 : (c2 : EReal) ≤ (max c1 c2 : ℝ) := EReal.coe_le_coe_iff.mpr (le_max_right c1 c2)
  by_cases hbd : Bornology.IsBounded A
  · exact h1 A hmeas hbd (le_trans hle1 hvol)
  · exact h2 A hmeas hbd (le_trans hle2 hvol)

end OMA.R_Erdos352_erdos_352_R3
