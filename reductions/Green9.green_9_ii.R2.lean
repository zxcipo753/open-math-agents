import FormalConjectures.GreensOpenProblems.«9»

/-!
# Parity Split (`Even N` vs. `Odd N`) with Exponent Recombination for Green's Open Problem 9(ii) (`R2`)

Splits `Green9.green_9_ii` (`∃ c > 0, (r 5 N : ℝ) ≪ N * (Real.log N) ^ (-c)`) into:
- `H1`: even integers (`N = 2 * k`),
- `H2`: odd integers (`N = 2 * k + 1`).

Recombines the positive exponents `c₁, c₂ > 0` via `c = min c₁ c₂ > 0` using monotonicity of
`(Real.log N) ^ (-c)` for `N ≥ 3` (`1 < Real.log N`), and takes `max C₁ C₂` for the big-O constant.
-/

namespace OMA.R_Green9_green_9_ii_R2

open Filter Asymptotics Green9

/-- Even-integer regime of Green's Open Problem 9(ii). -/
def H1 : Prop :=
  ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
    (r 5 (2 * k) : ℝ) ≤ C * ((2 * k : ℕ) : ℝ) * (Real.log ((2 * k : ℕ) : ℝ)) ^ (-c)

/-- Odd-integer regime of Green's Open Problem 9(ii). -/
def H2 : Prop :=
  ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
    (r 5 (2 * k + 1) : ℝ) ≤ C * ((2 * k + 1 : ℕ) : ℝ) * (Real.log ((2 * k + 1 : ℕ) : ℝ)) ^ (-c)

theorem main : H1 → H2 → type_of% @Green9.green_9_ii := by
  rintro ⟨c1, hc1, C1, h1⟩ ⟨c2, hc2, C2, h2⟩
  let c : ℝ := min c1 c2
  have hc : 0 < c := lt_min hc1 hc2
  refine ⟨c, hc, ?_⟩
  rw [Asymptotics.isBigO_iff]
  rcases Filter.eventually_atTop.mp h1 with ⟨K1, hK1⟩
  rcases Filter.eventually_atTop.mp h2 with ⟨K2, hK2⟩
  let C : ℝ := max (max C1 C2) 0
  refine ⟨C, Filter.eventually_atTop.mpr ⟨2 * max K1 K2 + 4, fun N hN => ?_⟩⟩
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
  have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have he3 : Real.exp 1 ≤ (3 : ℝ) := le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
    have hlog_e : (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    rw [hlog_e]
    exact Real.log_le_log (Real.exp_pos 1) (le_trans he3 hN3)
  have hlogpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by norm_num) hlog1
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hrpow_nonneg : 0 ≤ (Real.log (N : ℝ)) ^ (-c) := Real.rpow_nonneg hlogpos.le _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (mul_nonneg hNnonneg hrpow_nonneg)]
  have hC1 : C1 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : C2 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC0 : 0 ≤ C := le_max_right _ _
  by_cases hev : N % 2 = 0
  · let k := N / 2
    have hNk : 2 * k = N := by omega
    have hk1 : K1 ≤ k := by omega
    have hb := hK1 k hk1
    rw [hNk] at hb
    have hpow : (Real.log (N : ℝ)) ^ (-c1) ≤ (Real.log (N : ℝ)) ^ (-c) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (min_le_left c1 c2))
    have hpos1 : 0 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ (-c1) :=
      mul_nonneg hNnonneg (Real.rpow_nonneg hlogpos.le _)
    calc
      (r 5 N : ℝ) ≤ C1 * ((N : ℝ) * (Real.log (N : ℝ)) ^ (-c1)) := by linarith [hb]
      _ ≤ C * ((N : ℝ) * (Real.log (N : ℝ)) ^ (-c1)) := mul_le_mul_of_nonneg_right hC1 hpos1
      _ ≤ C * ((N : ℝ) * (Real.log (N : ℝ)) ^ (-c)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hNnonneg) hC0
  · let k := N / 2
    have hNk : 2 * k + 1 = N := by omega
    have hk2 : K2 ≤ k := by omega
    have hb := hK2 k hk2
    rw [hNk] at hb
    have hpow : (Real.log (N : ℝ)) ^ (-c2) ≤ (Real.log (N : ℝ)) ^ (-c) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (min_le_right c1 c2))
    have hpos2 : 0 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ (-c2) :=
      mul_nonneg hNnonneg (Real.rpow_nonneg hlogpos.le _)
    calc
      (r 5 N : ℝ) ≤ C2 * ((N : ℝ) * (Real.log (N : ℝ)) ^ (-c2)) := by linarith [hb]
      _ ≤ C * ((N : ℝ) * (Real.log (N : ℝ)) ^ (-c2)) := mul_le_mul_of_nonneg_right hC2 hpos2
      _ ≤ C * ((N : ℝ) * (Real.log (N : ℝ)) ^ (-c)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hNnonneg) hC0

end OMA.R_Green9_green_9_ii_R2
