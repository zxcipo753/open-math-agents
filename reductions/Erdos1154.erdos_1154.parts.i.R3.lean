import FormalConjectures.ErdosProblems.«1154»

/-!
# Endpoint Discharge and Half-Dimension Barrier Split of Erdos Problem 1154 (Part i)

Unconditionally proves the boundary dimensions `a = 0` (the countable subring `⊥`, i.e., `ℤ`)
and `a = 1` (the full ring `⊤`, i.e., `ℝ`), and splits the open interior `(0, 1)` at the
classical Falconer-Bourgain `1 / 2` Hausdorff dimension threshold.
-/

namespace OMA.R_Erdos1154_erdos_1154_parts_i_R3

open Set MeasureTheory
open scoped ENNReal

/-- Lower open half-interval `0 < a ≤ 1 / 2`. -/
def H1 : Prop :=
  ∀ a : ℝ≥0∞, 0 < a → a ≤ (1 / 2 : ℝ≥0∞) → ∃ R : Subring ℝ, dimH (R : Set ℝ) = a

/-- Upper open half-interval `1 / 2 < a < 1`. -/
def H2 : Prop :=
  ∀ a : ℝ≥0∞, (1 / 2 : ℝ≥0∞) < a → a < 1 → ∃ R : Subring ℝ, dimH (R : Set ℝ) = a

private lemma dimH_bot_subring : dimH (((⊥ : Subring ℝ) : Set ℝ)) = 0 := by
  have hcount : (((⊥ : Subring ℝ) : Set ℝ)).Countable := by
    have heq : (((⊥ : Subring ℝ) : Set ℝ)) = Set.range (Int.cast : ℤ → ℝ) := by
      ext x
      simp [Subring.mem_bot, Set.mem_range]
    rw [heq]
    exact Set.countable_range _
  exact hcount.dimH_zero

private lemma dimH_top_subring : dimH (((⊤ : Subring ℝ) : Set ℝ)) = 1 := by
  have heq : (((⊤ : Subring ℝ) : Set ℝ)) = Set.univ := by
    ext x
    simp
  rw [heq]
  simpa using Real.dimH_univ

theorem main : H1 → H2 → type_of% @Erdos1154.erdos_1154.parts.i := by
  intro h1 h2 a ha
  rcases ha with ⟨ha0, ha1⟩
  by_cases h0 : a = 0
  · subst h0
    exact ⟨⊥, dimH_bot_subring⟩
  · by_cases h1eq : a = 1
    · subst h1eq
      exact ⟨⊤, dimH_top_subring⟩
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm h0)
      have ha_lt1 : a < 1 := lt_of_le_of_ne ha1 h1eq
      rcases le_or_gt a (1 / 2 : ℝ≥0∞) with hle | hgt
      · exact h1 a ha_pos hle
      · exact h2 a hgt ha_lt1

end OMA.R_Erdos1154_erdos_1154_parts_i_R3
