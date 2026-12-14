import OMAReductions.R_Erdos1154_erdos_1154_parts_ii_R1_H2_R1

/-!
# Midpoint Dimension Split (`a ≤ 1 / 2` vs. `1 / 2 < a`) for `Erdos1154.erdos_1154.parts.ii.R1.H2.R1.H2`

Splits the cofinal small-set family hypothesis `OMA.R_Erdos1154_erdos_1154_parts_ii_R1_H2_R1.H2`
cleanly at Hausdorff dimension `a = 1 / 2`:
- `H1`: lower half `a ∈ Ioc (0 : ℝ≥0∞) (1 / 2)`;
- `H2`: upper half `a ∈ Ioo (1 / 2 : ℝ≥0∞) 1`.
-/

namespace OMA.R_Erdos1154_erdos_1154_parts_ii_R1_H2_R1_H2_R1

open Set MeasureTheory
open scoped ENNReal

/-- Cofinal small-set family for `0 < a ≤ 1 / 2`. -/
def H1 : Prop :=
  ∀ a ∈ Ioc (0 : ℝ≥0∞) (1 / 2), ∃ E : (Ordinal.omega.{0} 1).ToType → Set ℝ,
    (∀ i, dimH (E i) < a) ∧
    (∀ s : Set ℝ, dimH s < a → ∃ i, s ⊆ E i)

/-- Cofinal small-set family for `1 / 2 < a < 1`. -/
def H2 : Prop :=
  ∀ a ∈ Ioo (1 / 2 : ℝ≥0∞) 1, ∃ E : (Ordinal.omega.{0} 1).ToType → Set ℝ,
    (∀ i, dimH (E i) < a) ∧
    (∀ s : Set ℝ, dimH s < a → ∃ i, s ⊆ E i)

theorem main : H1 → H2 → OMA.R_Erdos1154_erdos_1154_parts_ii_R1_H2_R1.H2 := by
  intro hlo hhi a ha
  rcases le_or_gt a (1 / 2 : ℝ≥0∞) with hle | hgt
  · exact hlo a ⟨ha.1, hle⟩
  · exact hhi a ⟨hgt, ha.2⟩

end OMA.R_Erdos1154_erdos_1154_parts_ii_R1_H2_R1_H2_R1
