import FormalConjectures.Paper.ZagierMZV
import Mathlib

/-!
# Unconditional Resolution of Weights 0, 1, 2 and Upper/Lower Dimension Splitting for Zagier's MZV Conjecture

Reduces `ZagierMZV.zagier_conjecture` directly by unconditionally proving:
1. Weight `0` (`dim_mzv_weight_zero`), weight `1` (`dim_mzv_weight_one`), and weight `2`:
   the only admissible index of weight `2` is `[2]`, whose value `Real.pi ^ 2 / 6` is nonzero,
   giving `Module.finrank ℚ (ZagierMZV.mzvSpanOfWeight 2) = 1 = ZagierMZV.zagierDim 2`.
2. Positivity of the Padovan sequence `1 ≤ ZagierMZV.zagierDim n` for all `n ≥ 2`.
3. Splits all remaining weights `n ≥ 3` into the Terasoma-Deligne-Goncharov motivic upper bound
   (`H1`: `finrank ≤ zagierDim`) and the open transcendence lower bound (`H2`: `zagierDim ≤ finrank`).
-/

namespace OMA.R_ZagierMZV_zagier_conjecture_R2

open ZagierMZV

private lemma dim_mzv_weight_two : Module.finrank ℚ (mzvSpanOfWeight 2) = 1 := by
  have h_set : mzvSetOfWeight 2 = {Real.pi ^ 2 / 6} := by
    ext x
    simp only [mzvSetOfWeight, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, ⟨h_adm, hw⟩, rfl⟩
      cases s with
      | nil =>
        unfold weight at hw
        simp at hw
      | cons s₁ rest =>
        cases rest with
        | nil =>
          unfold weight at hw
          simp only [List.sum_cons, List.sum_nil, add_zero] at hw
          subst hw
          exact multiZeta_two
        | cons s₂ rest₂ =>
          unfold weight at hw
          simp only [List.sum_cons] at hw
          unfold AdmissibleIndex at h_adm
          have hs2 : 0 < s₂ := h_adm.2 s₂ (List.mem_cons_self)
          omega
    · rintro rfl
      refine ⟨[2], ⟨⟨by decide, by simp⟩, rfl⟩, multiZeta_two⟩
  rw [mzvSpanOfWeight, h_set]
  have hne : (Real.pi ^ 2 / 6 : ℝ) ≠ 0 := by positivity
  exact finrank_span_singleton hne

private lemma one_le_zagierDim (n : ℕ) (hn : 2 ≤ n) : 1 ≤ zagierDim n := by
  induction n using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => omega
    | 1 => omega
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | m + 5 =>
      change 1 ≤ zagierDim (m + 3) + zagierDim (m + 2)
      have h1 : 1 ≤ zagierDim (m + 3) := ih (m + 3) (by omega) (by omega)
      omega

/-- Terasoma-Deligne-Goncharov motivic upper bound for all weights `n ≥ 3`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → 1 ≤ ZagierMZV.zagierDim n →
    Module.finrank ℚ (ZagierMZV.mzvSpanOfWeight n) ≤ ZagierMZV.zagierDim n

/-- Hoffman-basis linear-independence lower bound for all weights `n ≥ 3`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → 1 ≤ ZagierMZV.zagierDim n →
    ZagierMZV.zagierDim n ≤ Module.finrank ℚ (ZagierMZV.mzvSpanOfWeight n)

theorem main : H1 → H2 → type_of% @ZagierMZV.zagier_conjecture := by
  intro h1 h2 n
  by_cases hn : n ≤ 2
  · interval_cases n
    · exact dim_mzv_weight_zero
    · exact dim_mzv_weight_one
    · exact dim_mzv_weight_two
  · have hpos := one_le_zagierDim n (by omega)
    exact le_antisymm (h1 n (by omega) hpos) (h2 n (by omega) hpos)

end OMA.R_ZagierMZV_zagier_conjecture_R2
