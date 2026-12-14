import OMAReductions.R_Erdos234_erdos_234_R1_H2_R1

/-!
# Exact `k = 1` Discharge, Dyadic Precision (`k = 2^r`), and Origin (`c = 0`) vs. Positive (`0 < c`) Continuity Split for `Erdos234.erdos_234.R1.H2.R1.H2`

Unconditionally proves:
1. **`k = 1` discharge**: every empirical ratio lies in `[0, 1]`, so the difference between any
   two empirical ratios is at most `1 = 1 / 1` (with `m = 1`, `N0 = 0`).
2. **Origin simplification (`c = 0`)**: at `c = 0`, `max 0 (0 - 1 / m) = 0`, and since
   `(primeGap n : ℝ) / log (n : ℝ) ≥ 0` for all `n : ℕ`, the lower count is identically `0`!
3. **Dyadic precision monotonicity**: `k ≤ 2 ^ k` implies `1 / (2 ^ k : ℝ) ≤ 1 / (k : ℝ)`.

Splits `OMA.R_Erdos234_erdos_234_R1_H2_R1.H2` cleanly into:
- `H1`: right-continuity at the origin `c = 0` at dyadic precisions `1 / 2 ^ r` (`1 ≤ r`);
- `H2`: interior continuity at strictly positive thresholds `0 < c` at dyadic precisions
  `1 / 2 ^ r` (`1 ≤ r`).
-/

namespace OMA.R_Erdos234_erdos_234_R1_H2_R1_H2_R1

open Real
open scoped NNReal Classical

private lemma ratio_mem_unit (x : ℝ) (N : ℕ) :
    0 ≤ (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < x)).card : ℝ) / (N : ℝ) ∧
    (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < x)).card : ℝ) / (N : ℝ) ≤ 1 := by
  constructor
  · positivity
  · by_cases hN : N = 0
    · simp [hN]
    · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hN)
      rw [div_le_one hNpos]
      have hcard :
          ((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < x)).card ≤ N := by
        calc _ ≤ (Finset.range N).card := Finset.card_filter_le _ _
          _ = N := Finset.card_range N
      exact_mod_cast hcard

/-- Right-continuity at `c = 0` (the lower count vanishes identically) at dyadic precisions
`1 / 2 ^ r` (`1 ≤ r`). -/
def H1 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ m : ℕ, 1 ≤ m ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < 1 / (m : ℝ))).card : ℝ) / (N : ℝ) ≤
      1 / ((2 ^ r : ℕ) : ℝ)

/-- Interior continuity at strictly positive thresholds `0 < c` at dyadic precisions
`1 / 2 ^ r` (`1 ≤ r`). -/
def H2 : Prop :=
  ∀ c : ℝ≥0, 0 < c → ∀ r : ℕ, 1 ≤ r → ∃ m : ℕ, 1 ≤ m ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (c : ℝ) + 1 / (m : ℝ))).card : ℝ) / (N : ℝ) -
    (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < max 0 ((c : ℝ) - 1 / (m : ℝ)))).card : ℝ) / (N : ℝ) ≤
      1 / ((2 ^ r : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos234_erdos_234_R1_H2_R1.H2 := by
  intro hzero hpos c k hk
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨1, le_rfl, 0, fun N _ => ?_⟩
    obtain ⟨_, hhi⟩ := ratio_mem_unit ((c : ℝ) + 1 / ((1 : ℕ) : ℝ)) N
    obtain ⟨hlo, _⟩ := ratio_mem_unit (max 0 ((c : ℝ) - 1 / ((1 : ℕ) : ℝ))) N
    rw [Nat.cast_one, div_one]
    linarith
  · have hk_le : (k : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    have hinv : 1 / ((2 ^ k : ℕ) : ℝ) ≤ 1 / (k : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < k)) hk_le
    by_cases hc0 : c = 0
    · subst hc0
      obtain ⟨m, hm, N0, hN0⟩ := hzero k (by omega)
      refine ⟨m, hm, N0, fun N hN => ?_⟩
      have hmax : max (0 : ℝ) (((0 : ℝ≥0) : ℝ) - 1 / (m : ℝ)) = 0 := by
        rw [NNReal.coe_zero, zero_sub, max_eq_left]
        have : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
        linarith
      have hempty :
          ((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < 0)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro n _
        rw [not_lt]
        exact div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n)
      rw [hmax, hempty, NNReal.coe_zero, zero_add, Nat.cast_zero, zero_div, sub_zero]
      exact le_trans (hN0 N hN) hinv
    · obtain ⟨m, hm, N0, hN0⟩ := hpos c (pos_iff_ne_zero.mpr hc0) k (by omega)
      exact ⟨m, hm, N0, fun N hN => le_trans (hN0 N hN) hinv⟩

end OMA.R_Erdos234_erdos_234_R1_H2_R1_H2_R1
