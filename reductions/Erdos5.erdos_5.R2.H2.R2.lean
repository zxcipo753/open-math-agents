import OMAReductions.R_Erdos5_erdos_5_R2

/-!
# Rational-Density Reduction and Zero vs. Positive Limit-Point Split for `Erdos5.erdos_5.R2.H2`

Unconditionally proves by density of `ℚ` in `ℝ` (`exists_rat_btwn`) and the triangle inequality
that approximating every nonnegative rational `q : ℚ` to tolerance `1 / (2M + 2)` implies
approximating every nonnegative real `C : ℝ` to tolerance `1 / (M + 1)`.

Splits the rational approximation core cleanly at `q = 0` into:
- `H1`: the zero limit-point case `q = 0` (arbitrarily late small normalized prime gaps);
- `H2`: all strictly positive rational limit points `0 < q`.
-/

namespace OMA.R_Erdos5_erdos_5_R2_H2_R2

/-- Zero limit-point case (`C = 0`): arbitrarily late arbitrarily small normalized prime gaps. -/
def H1 : Prop :=
  ∀ M N : ℕ, ∃ n ≥ N, |Erdos5.normalizedGap n| < 1 / ((M : ℝ) + 1)

/-- Strictly positive rational limit points (`0 < q`). -/
def H2 : Prop :=
  ∀ q : ℚ, 0 < q → ∀ M N : ℕ, ∃ n ≥ N,
    |Erdos5.normalizedGap n - (q : ℝ)| < 1 / ((M : ℝ) + 1)

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_R2.H2 := by
  intro h0 hpos C hC M N
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · obtain ⟨n, hn, hlt⟩ := h0 M N
    exact ⟨n, hn, by simpa using hlt⟩
  · set ε : ℝ := 1 / (2 * ((M : ℝ) + 1))
    have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hεpos : 0 < ε := by dsimp [ε]; positivity
    have hlt_int : max (0 : ℝ) (C - ε) < C + ε := max_lt (by linarith) (by linarith)
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlt_int
    have hq_pos_R : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq_lo
    have hq_pos : (0 : ℚ) < q := by exact_mod_cast hq_pos_R
    have hq_sub : |(q : ℝ) - C| < ε := by
      have h1 : C - ε < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq_lo
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    obtain ⟨n, hn, hgn⟩ := hpos q hq_pos (2 * M + 1) N
    have hε_eq : (1 : ℝ) / (((2 * M + 1 : ℕ) : ℝ) + 1) = ε := by
      dsimp [ε]
      push_cast
      ring
    rw [hε_eq] at hgn
    have htri : |Erdos5.normalizedGap n - C| ≤
        |Erdos5.normalizedGap n - (q : ℝ)| + |(q : ℝ) - C| := abs_sub_le _ _ _
    have h2ε : ε + ε = 1 / ((M : ℝ) + 1) := by
      dsimp [ε]
      field_simp [hMpos.ne']
      ring
    exact ⟨n, hn, by linarith⟩

end OMA.R_Erdos5_erdos_5_R2_H2_R2
