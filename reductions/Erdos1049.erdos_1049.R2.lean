import FormalConjectures.ErdosProblems.«1049»

/-!
# Integer vs Non-Integer Rational Split of Erdos Problem 1049

Splits the irrationality of the Lambert-type series `∑' n : ℕ+, 1 / (t^n - 1)` for rational `t > 1`
into integers `m ≥ 2` (Erdos's 1948 theorem) and genuinely non-integer rationals `t.den ≠ 1`.
-/

namespace OMA.R_Erdos1049_erdos_1049_R2

/-- Integer bases `m ≥ 2`. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → Irrational (∑' n : ℕ+, 1 / ((m : ℝ) ^ (n : ℕ) - 1))

/-- Non-integer rational bases `t > 1` (`t.den ≠ 1`). -/
def H2 : Prop :=
  ∀ t : ℚ, 1 < t → t.den ≠ 1 → Irrational (∑' n : ℕ+, 1 / ((t : ℝ) ^ (n : ℕ) - 1))

theorem main : H1 → H2 → type_of% @Erdos1049.erdos_1049 := by
  intro h1 h2 t ht
  by_cases hden : t.den = 1
  · have ht_int : (t : ℚ) = (t.num : ℚ) := by
      have h := (Rat.num_div_den t).symm
      rw [hden] at h
      simpa using h
    have hnum_gt : (1 : ℤ) < t.num := by
      have : (1 : ℚ) < (t.num : ℚ) := by rwa [← ht_int]
      exact_mod_cast this
    let m : ℕ := t.num.toNat
    have hm2 : 2 ≤ m := by omega
    have htm : (t : ℝ) = (m : ℝ) := by
      have hq : (t : ℚ) = (m : ℚ) := by
        rw [ht_int]
        have hcast : (m : ℤ) = t.num := Int.toNat_of_nonneg (by omega)
        exact_mod_cast hcast.symm
      exact_mod_cast hq
    rw [htm]
    exact h1 m hm2
  · exact h2 t ht hden

end OMA.R_Erdos1049_erdos_1049_R2
