import OMAReductions.R_arxiv_2109_03767_R1

namespace OMA.R_arxiv_2109_03767_R1_H1_R1
open OMA.S_arxiv_2109_03767 Filter Asymptotics Finset
open scoped Topology

/-- Cancellation in prefix sums of the relative cubic error. -/
def H1 : Prop :=
  let u := fun h : ℕ => R 3 h / (9 / 4 * ((h : ℝ) * Real.log h ^ 2)) - 1
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, |∑ h ∈ range n, u h| ≤ η * n

/-- One-sided slow decrease on windows of positive relative length.
Upward jumps are unrestricted. -/
def H2 : Prop :=
  let u := fun h : ℕ => R 3 h / (9 / 4 * ((h : ℝ) * Real.log h ^ 2)) - 1
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ∃ m : ℕ, δ * n ≤ m ∧ 2 * m ≤ n ∧
      (∀ i ∈ Ico n (n+m), u n - ε ≤ u i) ∧
      (∀ i ∈ Ico (n-m) n, u i ≤ u n + ε)

lemma recover (u : ℕ → ℝ)
    (avg : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, |∑ h ∈ range n, u h| ≤ η * n)
    (slow : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∃ m : ℕ, δ * n ≤ m ∧ 2 * m ≤ n ∧
        (∀ i ∈ Ico n (n+m), u n - ε ≤ u i) ∧
        (∀ i ∈ Ico (n-m) n, u i ≤ u n + ε)) :
    Tendsto u atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ, hd, win⟩ := slow (ε / 2) (by positivity)
  let η := ε * δ / 16
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨N, hn⟩ := eventually_atTop.1 (avg η hp)
  filter_upwards [win, eventually_ge_atTop (2*N+1)] with n hw hN
  obtain ⟨m, hm, small, right, left⟩ := hw
  have pn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have pm := lt_of_lt_of_le (mul_pos hd pn) hm
  have mn : m ≤ n := by omega
  have bound (j : ℕ) (hj : N ≤ j) (hj' : j ≤ 2*n) :
      |∑ i ∈ range j, u i| ≤ ε * m / 8 := by
    refine (hn j hj).trans ?_
    have h : (j : ℝ) ≤ 2 * n := by exact_mod_cast hj'
    unfold η
    nlinarith only [mul_le_mul_of_nonneg_left h (mul_pos he hd).le,
      mul_le_mul_of_nonneg_left hm he.le]
  have l := abs_le.mp (bound (n-m) (by omega) (by omega))
  have c := abs_le.mp (bound n (by omega) (by omega))
  have r := abs_le.mp (bound (n+m) (by omega) (by omega))
  have a := card_nsmul_le_sum _ u _ right
  have b := sum_le_card_nsmul _ u _ left
  rw [Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul] at a
  rw [Nat.card_Ico, Nat.sub_sub_self mn, nsmul_eq_mul] at b
  have s := sum_range_add_sum_Ico u (show n ≤ n+m by omega)
  have t := sum_range_add_sum_Ico u (show n-m ≤ n by omega)
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> apply lt_of_mul_lt_mul_left _ pm.le <;>
    nlinarith only [a, b, s, t, l.2, c.1, r.2, mul_pos he pm]

lemma negligible (f : ℕ → ℝ) (C : ℝ)
    (err : ∀ n : ℕ, 1 ≤ n → |R 3 n - f n| ≤ C / (n : ℝ)^2) :
    (f - R 3) =o[atTop] (fun n : ℕ => 9 / 4 * ((n : ℝ) * Real.log n ^ 2)) := by
  apply IsLittleO.of_bound
  intro ε he
  have hn := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  filter_upwards [hn.eventually (eventually_ge_atTop 1),
    hn.eventually (eventually_ge_atTop (|C| / ε)),
    (Real.tendsto_log_atTop.comp hn).eventually (eventually_ge_atTop 1)] with n h q l
  change (1 : ℝ) ≤ n at h
  change |C| / ε ≤ (n : ℝ) at q
  change 1 ≤ Real.log n at l
  have nn : 1 ≤ n := by exact_mod_cast h
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (9 : ℝ) / 4 * ((n : ℝ) * Real.log n ^ 2) by positivity)]
  refine (err n nn).trans ((div_le_div_of_nonneg_right (le_abs_self C) (by positivity)).trans
    ((div_le_self (abs_nonneg C) (one_le_pow₀ h)).trans ?_))
  refine ((div_le_iff₀ he).mp q).trans ?_
  rw [mul_comm (n : ℝ)]
  apply mul_le_mul_of_nonneg_left _ he.le
  nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ l (n := 2)) (Nat.cast_nonneg (α := ℝ) n)]

theorem main : H1 → H2 → OMA.R_arxiv_2109_03767_R1.H1 := by
  intro avg slow
  let g := fun h : ℕ => 9 / 4 * ((h : ℝ) * Real.log h ^ 2)
  have eq : R 3 ~[atTop] g := by
    apply isEquivalent_of_tendsto_one
    have b := (recover (fun n => R 3 n / g n - 1) avg slow).add_const 1
    simpa only [sub_add_cancel, zero_add, Pi.div_def] using b
  have e := negligible _ _ (OMA.R_arxiv_2109_03767_R1.finiteMoment_error 3)
  apply IsLittleO.isEquivalent
  have d : (R 3 - g) =o[atTop] g := eq
  have t := e.add d
  simp only [Pi.sub_apply, sub_add_sub_cancel] at t
  have hg : g = (fun h : ℕ => 9 / 4 * ((h : ℝ)^((3-1)/2 : ℕ) * Real.log h ^ ((3+1)/2 : ℕ))) := by
    norm_num [g]
  change _ =o[atTop] g at t
  rw [hg] at t
  exact t

end OMA.R_arxiv_2109_03767_R1_H1_R1
