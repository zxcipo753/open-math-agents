import OMAReductions.R_arxiv_2109_03767_R1

namespace OMA.R_arxiv_2109_03767_R1_H3_R1
open OMA.S_arxiv_2109_03767 Filter Asymptotics

/-- The size of the pair correlation. -/
def H1 : Prop :=
  (fun h : ℕ => (h : ℝ) * Real.log h) =O[atTop] R 2

/-- A nonvanishing quintic term, expressed using the pair correlation. -/
def H2 : Prop :=
  (fun h : ℕ => (R 2 h)^2 * Real.log h) =O[atTop] R 5

/-- Successive odd moments factor asymptotically after extracting one pair.
The coefficient may depend on the order and can have either sign. -/
def H3 : Prop :=
  ∀ k : ℕ, Odd k → 5 ≤ k → ∃ c : ℝ, c ≠ 0 ∧
    R (k + 2) ~[atTop] (fun h => c * (R 2 h * R k h))

lemma propagate (pair : H1) (base : H2) (step : H3) (m : ℕ) :
    (fun h : ℕ => (h : ℝ) ^ (m + 2) * Real.log h ^ (m + 3)) =O[atTop]
      R (2 * m + 5) := by
  induction m with
  | zero =>
    have b := (pair.mul pair).mul (isBigO_refl (fun h : ℕ => Real.log h) atTop)
    simp only [← sq] at b
    have eq : (fun h : ℕ => ((h : ℝ) * Real.log h)^2 * Real.log h) =
        (fun h : ℕ => (h : ℝ)^2 * Real.log h ^ 3) := by funext h; ring
    rw [eq] at b
    exact b.trans base
  | succ m ih =>
    let k := 2 * m + 5
    obtain ⟨c, hc, fact⟩ := step k ⟨m + 2, by unfold k; omega⟩ (by unfold k; omega)
    have mult : (fun h => c * (R 2 h * R k h)) =Θ[atTop] (fun h => R 2 h * R k h) :=
      (isTheta_refl _ _).const_mul_left hc
    have b := (pair.mul ih).trans (fact.isTheta.trans mult).symm.isBigO
    rw [show 2 * (m + 1) + 5 = k + 2 by unfold k; omega]
    convert b using 1 <;> try rfl
    funext h
    ring

lemma transfer (k : ℕ) (hk : 5 ≤ k) (f : ℕ → ℝ) (C : ℝ)
    (err : ∀ h : ℕ, 1 ≤ h → |R k h - f h| ≤ C / (h : ℝ)^2)
    (b : (fun h : ℕ => (h : ℝ) ^ ((k-1)/2) * Real.log h ^ ((k+1)/2)) =O[atTop] R k) :
    (fun h : ℕ => (h : ℝ) ^ ((k-1)/2) * Real.log h ^ ((k+1)/2)) =O[atTop] f := by
  let g := fun h : ℕ => (h : ℝ) ^ ((k-1)/2) * Real.log h ^ ((k+1)/2)
  have grow : Tendsto g atTop atTop := by
    have hn := (tendsto_natCast_atTop_atTop : Tendsto (fun h : ℕ => (h : ℝ)) atTop atTop)
    exact ((tendsto_pow_atTop (show (k-1)/2 ≠ 0 by omega)).comp hn).atTop_mul_atTop₀
      ((tendsto_pow_atTop (show (k+1)/2 ≠ 0 by omega)).comp (Real.tendsto_log_atTop.comp hn))
  have little : (fun _ : ℕ => |C|) =o[atTop] g := by
    rw [isLittleO_const_left]
    exact Or.inr (tendsto_norm_atTop_atTop.comp grow)
  have bound : (f - R k) =O[atTop] (fun _ : ℕ => |C|) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with h hh
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm, one_mul, Real.norm_eq_abs, abs_abs]
    have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
    exact (err h hh).trans ((div_le_div_of_nonneg_right (le_abs_self C) (by positivity)).trans
      (div_le_self (abs_nonneg C) (one_le_pow₀ hh')))
  have eq : f ~[atTop] R k := ((bound.trans_isLittleO little).trans_isBigO b).isEquivalent
  exact b.trans eq.isTheta.symm.isBigO

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2109_03767_R1.H3 := by
  intro pair base step k odd hk
  refine transfer k hk _ _ (OMA.R_arxiv_2109_03767_R1.finiteMoment_error k) ?_
  obtain ⟨j, hj⟩ := odd
  have b := propagate pair base step (j - 2)
  rwa [show j - 2 + 2 = (k - 1) / 2 by omega,
    show j - 2 + 3 = (k + 1) / 2 by omega, show 2 * (j - 2) + 5 = k by omega] at b

end OMA.R_arxiv_2109_03767_R1_H3_R1
