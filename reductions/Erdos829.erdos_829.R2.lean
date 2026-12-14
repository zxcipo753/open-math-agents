import FormalConjectures.ErdosProblems.«829»

/-!
# Even-vs-Odd Representation Split of Erdos Problem 829

Splits the polylogarithmic upper bound `sumRep cubes n = O((log n)^C)` into even `n` and
odd `n`, combining the exponents via `max` and proving `O((log n)^C₁)` embeds in
`O((log n)^(max C₁ C₂))` for `log n ≥ 1`.
-/

namespace OMA.R_Erdos829_erdos_829_R2

open AdditiveCombinatorics Asymptotics Filter Erdos829

/-- Polylogarithmic bound on representations as sums of two cubes for even `n`. -/
def H1 : Prop :=
  ∃ C : ℕ, ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, Even n →
    (sumRep cubes n : ℝ) ≤ M * (Real.log n) ^ C

/-- Polylogarithmic bound on representations as sums of two cubes for odd `n`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, Odd n →
    (sumRep cubes n : ℝ) ≤ M * (Real.log n) ^ C

theorem main : H1 → H2 → type_of% @Erdos829.erdos_829 := by
  intro h1 h2
  rcases h1 with ⟨C₁, M₁, hev⟩
  rcases h2 with ⟨C₂, M₂, hodd⟩
  refine ⟨max C₁ C₂, Asymptotics.isBigO_iff.mpr ⟨max (max M₁ M₂) 0, ?_⟩⟩
  have hlog1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (⌈Real.exp 1⌉₊ + 1)] with n hn
    have hceil : Real.exp 1 ≤ (⌈Real.exp 1⌉₊ : ℝ) := Nat.le_ceil _
    have hstep : (⌈Real.exp 1⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : ⌈Real.exp 1⌉₊ ≤ n)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) (by linarith)
  filter_upwards [hev, hodd, hlog1] with n hn1 hn2 h1le
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith
  have hM_nn : 0 ≤ max (max M₁ M₂) 0 := le_max_right _ _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (pow_nonneg hlog_nn _)]
  rcases Nat.even_or_odd n with he | ho
  · have hpow : (Real.log (n : ℝ)) ^ C₁ ≤ (Real.log (n : ℝ)) ^ (max C₁ C₂) :=
      pow_le_pow_right₀ h1le (le_max_left C₁ C₂)
    have hM1 : M₁ ≤ max (max M₁ M₂) 0 := le_trans (le_max_left M₁ M₂) (le_max_left _ 0)
    calc (sumRep cubes n : ℝ) ≤ M₁ * (Real.log (n : ℝ)) ^ C₁ := hn1 he
      _ ≤ max (max M₁ M₂) 0 * (Real.log (n : ℝ)) ^ C₁ :=
        mul_le_mul_of_nonneg_right hM1 (pow_nonneg hlog_nn _)
      _ ≤ max (max M₁ M₂) 0 * (Real.log (n : ℝ)) ^ (max C₁ C₂) :=
        mul_le_mul_of_nonneg_left hpow hM_nn
  · have hpow : (Real.log (n : ℝ)) ^ C₂ ≤ (Real.log (n : ℝ)) ^ (max C₁ C₂) :=
      pow_le_pow_right₀ h1le (le_max_right C₁ C₂)
    have hM2 : M₂ ≤ max (max M₁ M₂) 0 := le_trans (le_max_right M₁ M₂) (le_max_left _ 0)
    calc (sumRep cubes n : ℝ) ≤ M₂ * (Real.log (n : ℝ)) ^ C₂ := hn2 ho
      _ ≤ max (max M₁ M₂) 0 * (Real.log (n : ℝ)) ^ C₂ :=
        mul_le_mul_of_nonneg_right hM2 (pow_nonneg hlog_nn _)
      _ ≤ max (max M₁ M₂) 0 * (Real.log (n : ℝ)) ^ (max C₁ C₂) :=
        mul_le_mul_of_nonneg_left hpow hM_nn

end OMA.R_Erdos829_erdos_829_R2
