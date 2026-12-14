import FormalConjectures.GreensOpenProblems.«87»

/-!
# Positive Lower-Bound and Cauchy-Ratio Decomposition for Green's Problem 87 (`R2`)

Reduces `Green87.green_87.asymptotic` (`p(k) ~ C k^{-δ} (log k)^{-3/2}`) via completeness of `ℝ`:
- `H1`: Positive asymptotic lower bound on the normalized ratio `p(k) / (k^{-δ} (log k)^{-3/2})`.
- `H2`: Cauchy convergence of the normalized ratio `p(k) / (k^{-δ} (log k)^{-3/2})`.

Unconditionally derives a strictly positive limit `C > 0` from completeness (`H2`) and the lower
bound (`H1`), proves `k^{-δ} (log k)^{-3/2} > 0` for `k ≥ 2`, and concludes `Asymptotics.IsEquivalent`.
-/

namespace OMA.R_Green87_green_87_asymptotic_R2

open Filter Asymptotics Topology Green87

/-- Positive asymptotic lower bound on `p(k) / (k^{-δ} (log k)^{-3/2})`. -/
def H1 : Prop :=
  ∀ p : ℕ → ℝ, (∀ k, Tendsto (fun n ↦ i n k) atTop (𝓝 (p k))) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      c ≤ p k / ((k : ℝ) ^ (-δ) * (Real.log k) ^ (-(3 / 2 : ℝ)))

/-- Cauchy convergence of the normalized ratio `p(k) / (k^{-δ} (log k)^{-3/2})`. -/
def H2 : Prop :=
  ∀ p : ℕ → ℝ, (∀ k, Tendsto (fun n ↦ i n k) atTop (𝓝 (p k))) →
    CauchySeq (fun k : ℕ ↦ p k / ((k : ℝ) ^ (-δ) * (Real.log k) ^ (-(3 / 2 : ℝ))))

theorem main : H1 → H2 → type_of% @Green87.green_87.asymptotic := by
  intro h1 h2 p hp
  rcases cauchySeq_tendsto_of_complete (h2 p hp) with ⟨C, hC⟩
  rcases h1 p hp with ⟨c, hc, hle⟩
  have hcleC : c ≤ C := ge_of_tendsto hC hle
  have hCpos : 0 < C := lt_of_lt_of_le hc hcleC
  refine ⟨C, hCpos, ?_⟩
  have hne : ∀ᶠ k : ℕ in atTop, C * (k : ℝ) ^ (-δ) * (Real.log k) ^ (-(3 / 2 : ℝ)) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlogpos : (0 : ℝ) < Real.log (k : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hr1 : (0 : ℝ) < (k : ℝ) ^ (-δ) := Real.rpow_pos_of_pos hkpos _
    have hr2 : (0 : ℝ) < (Real.log (k : ℝ)) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hlogpos _
    exact ne_of_gt (mul_pos (mul_pos hCpos hr1) hr2)
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
  have hdiv : Tendsto (fun k : ℕ ↦
      (p k / ((k : ℝ) ^ (-δ) * (Real.log k) ^ (-(3 / 2 : ℝ)))) / C) atTop (𝓝 1) := by
    simpa [div_self hCpos.ne'] using hC.div_const C
  refine hdiv.congr (fun k => ?_)
  simp only [Pi.div_apply]
  ring

end OMA.R_Green87_green_87_asymptotic_R2
