import FormalConjectures.ErdosProblems.«390»

/-!
# Positive Boundedness and Limsup-Liminf Collapse Split of Erdos Problem 390

Separates two-sided positive boundedness of `(f n - 2 * n) * log n / n` from equality of
its limsup and liminf (`limsup ≤ liminf`), proving asymptotic equivalence
`(f n - 2 * n) ~ c * n / log n` with `c = liminf > 0`.
-/

namespace OMA.R_Erdos390_erdos_390_R2

open Filter Asymptotics Real Erdos390
open scoped Topology

/-- Eventual positive lower bound and eventual upper bound on `(f n - 2 * n) * log n / n`. -/
def H1 : Prop :=
  (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n : ℕ in atTop,
    c₀ ≤ ((f n : ℝ) - 2 * (n : ℝ)) * log (n : ℝ) / (n : ℝ)) ∧
  atTop.IsBoundedUnder (· ≤ ·)
    (fun n : ℕ => ((f n : ℝ) - 2 * (n : ℝ)) * log (n : ℝ) / (n : ℝ))

/-- Oscillation collapse `limsup ≤ liminf`. -/
def H2 : Prop :=
  limsup (fun n : ℕ => ((f n : ℝ) - 2 * (n : ℝ)) * log (n : ℝ) / (n : ℝ)) atTop ≤
  liminf (fun n : ℕ => ((f n : ℝ) - 2 * (n : ℝ)) * log (n : ℝ) / (n : ℝ)) atTop

theorem main : H1 → H2 → type_of% @Erdos390.erdos_390 := by
  intro h1 h2
  rcases h1 with ⟨⟨c₀, hc₀, hlo⟩, hbdd_up⟩
  let q : ℕ → ℝ := fun n => ((f n : ℝ) - 2 * (n : ℝ)) * log (n : ℝ) / (n : ℝ)
  have hbdd_lo : atTop.IsBoundedUnder (· ≥ ·) q := ⟨c₀, hlo⟩
  set c : ℝ := liminf q atTop
  have hc_ge : c₀ ≤ c := le_liminf_of_le hbdd_up.isCoboundedUnder_ge hlo
  have hc_pos : 0 < c := lt_of_lt_of_le hc₀ hc_ge
  have htend : Tendsto q atTop (𝓝 c) :=
    tendsto_of_le_liminf_of_limsup_le le_rfl h2 hbdd_up hbdd_lo
  refine ⟨c, ?_⟩
  rw [Asymptotics.isEquivalent_iff_exists_eq_mul]
  refine ⟨fun n => q n / c, ?_, ?_⟩
  · have hdiv : Tendsto (fun n => q n / c) atTop (𝓝 (c / c)) :=
      htend.div_const c
    rwa [div_self hc_pos.ne'] at hdiv
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : (0 : ℝ) < log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    dsimp only [q, Pi.mul_apply]
    have h1 : c ≠ 0 := hc_pos.ne'
    have h2 : (n : ℝ) ≠ 0 := hn_pos.ne'
    have h3 : log (n : ℝ) ≠ 0 := hlog_pos.ne'
    field_simp [h1, h2, h3]

end OMA.R_Erdos390_erdos_390_R2
