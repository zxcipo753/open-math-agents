import OMAReductions.R_Irrational_irrational_eulerMascheroniConstant_R1

/-!
# Sondow Half-Product Logarithm Identity and Weyl Equidistribution Reduction for `Irrational.irrational_eulerMascheroniConstant.R1.H2`

Unconditionally proves:
1. For every `n : ℕ`, Sondow's logarithmic sum `L n` equals `2 * Real.log (T n : ℝ)` where
   `T n = ∏ k ∈ Icc 1 n, (n + k) ^ (∑ i, ∑ j, (d n / j) * (n.choose i)^2)` is a positive integer
   (so Sondow's integer product `S n = (T n)^2` is always a perfect square).
2. For all `n ≥ 2`, `(1/2 : ℝ) ^ n ≤ 1 / 4`, so visiting `[1/4, 1)` infinitely often suffices
   for `(1/2 : ℝ) ^ n ≤ Int.fract (L n)`.

Reduces `Irrational.irrational_eulerMascheroniConstant.R1.H2` cleanly into:
- `H1`: Weyl's equidistribution criterion (provable via trigonometric/Fejér approximation):
  vanishing Cesàro exponential sums for all `h ≠ 0` imply infinitely many `n` with
  `1 / 4 ≤ Int.fract (u n)`;
- `H2`: Weyl exponential-sum cancellation for `2 * Real.log (T n : ℝ)`.
-/

namespace OMA.R_Irrational_irrational_eulerMascheroniConstant_R1_H2_R1

private lemma sondow_log_eq_two_mul_log (n : ℕ) :
    let d := (Finset.Icc 1 (2 * n)).lcm id
    let T : ℕ := ∏ k ∈ Finset.Icc 1 n,
      (n + k) ^ (∑ i ∈ Finset.Icc 0 (min (k - 1) (n - k)),
        ∑ j ∈ Finset.Icc (i + 1) (n - i), (d / j) * (n.choose i) ^ 2)
    (∑ k ∈ Finset.Icc 1 n,
      ∑ i ∈ Finset.Icc 0 (min (k - 1) (n - k)),
        ∑ j ∈ Finset.Icc (i + 1) (n - i),
          ((2 * (d / j) * (n.choose i) ^ 2 : ℕ) : ℝ) * Real.log ((n + k : ℕ) : ℝ)) =
      2 * Real.log (T : ℝ) := by
  intro d T
  have hTcast : (T : ℝ) = ∏ k ∈ Finset.Icc 1 n,
      (((n + k : ℕ) : ℝ) ^ (∑ i ∈ Finset.Icc 0 (min (k - 1) (n - k)),
        ∑ j ∈ Finset.Icc (i + 1) (n - i), (d / j) * (n.choose i) ^ 2)) := by
    dsimp only [T]
    push_cast
    rfl
  rw [hTcast]
  have hne : ∀ k ∈ Finset.Icc 1 n,
      (((n + k : ℕ) : ℝ) ^ (∑ i ∈ Finset.Icc 0 (min (k - 1) (n - k)),
        ∑ j ∈ Finset.Icc (i + 1) (n - i), (d / j) * (n.choose i) ^ 2)) ≠ 0 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hpos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + k)
    exact pow_ne_zero _ hpos.ne'
  rw [Real.log_prod hne, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.log_pow, ← mul_assoc]
  rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- Weyl's equidistribution criterion: if all nontrivial Cesàro exponential sums of a real
sequence `u` vanish, then `1 / 4 ≤ Int.fract (u n)` holds for infinitely many `n`. -/
def H1 : Prop :=
  ∀ u : ℕ → ℝ,
    (∀ h : ℤ, h ≠ 0 →
      Filter.Tendsto
        (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * Complex.ofReal (u n)))
        Filter.atTop (nhds 0)) →
    ∀ N : ℕ, ∃ n ≥ N, (1 / 4 : ℝ) ≤ Int.fract (u n)

/-- Weyl exponential-sum cancellation for Sondow's half-product logarithm `2 * Real.log (T n)`. -/
def H2 : Prop :=
  let d (n : ℕ) := (Finset.Icc 1 (2 * n)).lcm id
  let T (n : ℕ) : ℕ := ∏ k ∈ Finset.Icc 1 n,
    (n + k) ^ (∑ i ∈ Finset.Icc 0 (min (k - 1) (n - k)),
      ∑ j ∈ Finset.Icc (i + 1) (n - i), (d n / j) * (n.choose i) ^ 2)
  ∀ h : ℤ, h ≠ 0 →
    Filter.Tendsto
      (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * Complex.ofReal (2 * Real.log (T n : ℝ))))
      Filter.atTop (nhds 0)

theorem main : H1 → H2 → OMA.R_Irrational_irrational_eulerMascheroniConstant_R1.H2 := by
  intro hweyl hcancel N
  obtain ⟨n, hn, hfrac⟩ := hweyl _ hcancel (max N 2)
  have hN : N ≤ n := le_trans (le_max_left N 2) hn
  have h2 : 2 ≤ n := le_trans (le_max_right N 2) hn
  refine ⟨n, hN, ?_⟩
  have hpow : (1 / 2 : ℝ) ^ n ≤ 1 / 4 := by
    calc (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
      _ = 1 / 4 := by norm_num
  have hEq := sondow_log_eq_two_mul_log n
  dsimp only at hEq hfrac ⊢
  rw [hEq]
  exact le_trans hpow hfrac

end OMA.R_Irrational_irrational_eulerMascheroniConstant_R1_H2_R1
