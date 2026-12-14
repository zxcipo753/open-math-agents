import FormalConjectures.ErdosProblems.«1057»

/-!
# Reduction for Erdős Problem 1057

We unconditionally prove the trivial counting upper bound `carmichaelCounting x ≤ 2 * x`
for all `x ≥ 1`, which implies the full upper asymptotic half
`∀ ε > 0, ∀ᶠ x in atTop, Real.log (carmichaelCounting x) / Real.log x < 1 + ε`.
This reduces `Tendsto (fun x => log (C(x)) / log x) atTop (𝓝 1)` purely to the open
lower bound `1 - ε < log (C(x)) / log x`, which we split by the parity of `⌊x⌋₊`:
* `H1`: `Even ⌊x⌋₊`,
* `H2`: `Odd ⌊x⌋₊`.
-/

namespace OMA.R_Erdos1057_erdos_1057_R2

open Filter Real
open scoped Topology

private lemma carmichaelCounting_le_two_mul {x : ℝ} (hx : 1 ≤ x) :
    Erdos1057.carmichaelCounting x ≤ 2 * x := by
  unfold Erdos1057.carmichaelCounting
  have hx0 : 0 ≤ x := by linarith
  have hsub : {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x} ⊆ Set.Iic ⌊x⌋₊ := by
    intro n hn
    exact (Nat.le_floor_iff hx0).mpr hn.2
  have hcard : {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard ≤ ⌊x⌋₊ + 1 := by
    calc {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard
        ≤ (Set.Iic ⌊x⌋₊).ncard := Set.ncard_le_ncard hsub (Set.finite_Iic _)
      _ = ⌊x⌋₊ + 1 := by
          have hfin : (Set.Iic ⌊x⌋₊ : Set ℕ) = ↑(Finset.Iic ⌊x⌋₊) := by
            ext n; simp
          rw [hfin, Set.ncard_coe_finset, Nat.card_Iic]
  have hcard_r : ({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1 := by
    exact_mod_cast hcard
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  linarith

private lemma upper_bound_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Real.log (Erdos1057.carmichaelCounting x) / Real.log x < 1 + ε := by
  refine Filter.eventually_atTop.mpr ⟨max 2 (Real.exp (Real.log 2 / ε) + 1), fun x hx => ?_⟩
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := by linarith
  have hxexp : Real.exp (Real.log 2 / ε) < x := by
    have := le_trans (le_max_right _ _) hx
    linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_gt : Real.log 2 / ε < Real.log x := (Real.lt_log_iff_exp_lt hx_pos).mpr hxexp
  have hC_le : Erdos1057.carmichaelCounting x ≤ 2 * x := carmichaelCounting_le_two_mul hx1
  have hlogC_le : Real.log (Erdos1057.carmichaelCounting x) ≤ Real.log 2 + Real.log x := by
    by_cases hC0 : Erdos1057.carmichaelCounting x = 0
    · rw [hC0, Real.log_zero]
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    · have hC_nonneg : 0 ≤ Erdos1057.carmichaelCounting x := by
        unfold Erdos1057.carmichaelCounting
        exact Nat.cast_nonneg _
      have hC_pos : 0 < Erdos1057.carmichaelCounting x := lt_of_le_of_ne hC_nonneg (Ne.symm hC0)
      calc Real.log (Erdos1057.carmichaelCounting x)
          ≤ Real.log (2 * x) := Real.log_le_log hC_pos hC_le
        _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
  rw [div_lt_iff₀ hlogx_pos]
  have hlog2_lt : Real.log 2 < ε * Real.log x := by
    have := mul_lt_mul_of_pos_left hlogx_gt hε
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  nlinarith

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, Even ⌊x⌋₊ →
    1 - ε < Real.log (Erdos1057.carmichaelCounting x) / Real.log x

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, Odd ⌊x⌋₊ →
    1 - ε < Real.log (Erdos1057.carmichaelCounting x) / Real.log x

theorem main : H1 → H2 → type_of% @Erdos1057.erdos_1057 := by
  intro h1 h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ x : ℝ in atTop,
      Real.log (Erdos1057.carmichaelCounting x) / Real.log x < 1 + ε ∧
      1 - ε < Real.log (Erdos1057.carmichaelCounting x) / Real.log x := by
    filter_upwards [upper_bound_eventually hε, h1 ε hε, h2 ε hε] with x hup hlo1 hlo2
    refine ⟨hup, ?_⟩
    rcases Nat.even_or_odd ⌊x⌋₊ with he | ho
    · exact hlo1 he
    · exact hlo2 ho
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  refine ⟨M, fun x hx => ?_⟩
  obtain ⟨hup, hlo⟩ := hM x hx
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.R_Erdos1057_erdos_1057_R2
