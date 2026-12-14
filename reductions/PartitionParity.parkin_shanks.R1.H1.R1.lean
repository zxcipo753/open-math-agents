import OMAReductions.R_PartitionParity_parkin_shanks_R1
import Mathlib

/-! Recovering the density from second moments of sliding parity sums. -/

namespace OMA.R_PartitionParity_parkin_shanks_R1_H1_R1

open Filter Finset

/-- For each fixed window length the mean square imbalance grows at most linearly
in that length, once sufficiently many starting positions have been sampled. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in atTop,
    (∑ i ∈ range n, (∑ j ∈ range k,
      if Even (Nat.partitionNumber (i+j)) then (1 : ℝ) else -1)^2) ≤ 2 * (k : ℝ) * n

/-- Boundary loss when averaging translates of a signed indicator. -/
def H2 : Prop :=
  ∀ (P : ℕ → Prop) [DecidablePred P] (n k : ℕ),
    |(k : ℝ) * (2 * (({i | P i} ∩ Set.Iio n).ncard : ℝ) - n) -
      ∑ i ∈ range n, ∑ j ∈ range k, if P (i+j) then (1 : ℝ) else -1| ≤ (k : ℝ)^2

lemma estimate (n k ε c t : ℝ) (hn : 0 < n) (hk : 0 < k) (he : 0 < ε)
    (large : 2 < ε^2 * k) (long : k < ε * n)
    (sq : t^2 ≤ n * (2*k*n)) (edge : |k*(2*c-n)-t| ≤ k^2) :
    |c/n - 1/2| < ε := by
  have small : |t| < ε*k*n := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    exact sq.trans_lt (by nlinarith only [mul_lt_mul_of_pos_right large (show 0 < k*n^2 by positivity)])
  have bound : k * |2*c-n| < k * (ε*(2*n)) := by
    rw [← abs_of_pos hk, ← abs_mul, abs_of_pos hk]
    have h := abs_sub_le (k*(2*c-n)) t 0
    rw [sub_zero, sub_zero] at h
    nlinarith only [h, edge, small, mul_lt_mul_of_pos_left long hk]
  rw [show c/n - 1/2 = (2*c-n)/(2*n) by field_simp, abs_div,
    abs_of_pos (show 0 < 2*n by positivity), div_lt_iff₀ (by positivity : 0 < 2*n)]
  exact (mul_lt_mul_iff_right₀ hk).mp bound

theorem main : H1 → H2 → OMA.R_PartitionParity_parkin_shanks_R1.H1 := by
  intro moments boundary
  let S := {i : ℕ | Even (Nat.partitionNumber i)}
  change Tendsto (fun n => S.partialDensity Set.univ n) atTop (nhds (1/2))
  apply Metric.tendsto_nhds.2
  intro ε he
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε^2)
  have kp : (0 : ℝ) < k := lt_trans (by positivity) hk
  have large := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hk
  filter_upwards [moments k (by exact_mod_cast kp),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop ((k : ℝ)/ε))]
    with n hm hn
  have np : (0 : ℝ) < n := lt_trans (by positivity) hn
  let w (i : ℕ) := ∑ j ∈ range k, if Even (Nat.partitionNumber (i+j)) then (1 : ℝ) else -1
  have cs : (∑ i ∈ range n, w i)^2 ≤ (n : ℝ) * ∑ i ∈ range n, (w i)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1 : ℝ)) w
  have den : ((Set.univ : Set ℕ) ∩ Set.Iio n).ncard = n := by
    rw [Set.univ_inter, show Set.Iio n = (range n : Set ℕ) by ext; simp,
      Set.ncard_coe_finset, card_range]
  rw [Real.dist_eq, Set.partialDensity, Set.inter_univ, den]
  exact estimate _ _ _ _ _ np kp he (by rwa [mul_comm _ (k : ℝ)])
    (by rw [mul_comm]; exact (div_lt_iff₀ he).mp hn)
    (cs.trans (mul_le_mul_of_nonneg_left hm np.le)) (boundary (fun i => Even (Nat.partitionNumber i)) n k)

end OMA.R_PartitionParity_parkin_shanks_R1_H1_R1
