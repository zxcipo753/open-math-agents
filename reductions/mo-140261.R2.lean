import OMAStatements.S_mo_140261

/-!
# Reduce mo-140261 by discharging height n = 1 and separating n = 2 from n ≥ 3

Unconditionally proves that `2^a` is never an integer for any negative integer `a < 0` (since
`0 < 2^a < 1`), and splits taller power towers into `n = 2` (`H1`) and `n ≥ 3` (`H2`).
-/

namespace OMA.R_mo_140261_R2

open OMA.S_mo_140261

/-- Height-2 power tower `2^(2^a)` is never an integer for `a < 0`. -/
def H1 : Prop :=
  ∀ a : ℤ, a < 0 → ¬ ∃ m : ℤ, f 2 (a : ℝ) = (m : ℝ)

/-- Power towers of height `n ≥ 3` topped by a negative integer `a < 0` are never integers. -/
def H2 : Prop :=
  ∀ (n : ℕ) (a : ℤ), 3 ≤ n → a < 0 → ¬ ∃ m : ℤ, f n (a : ℝ) = (m : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_140261.main := by
  intro h1 h2 n a hn ha
  by_cases hn1 : n = 1
  · subst hn1
    rintro ⟨m, hm⟩
    simp only [f] at hm
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (a : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hlt1 : (2 : ℝ) ^ (a : ℝ) < (1 : ℝ) := by
      have haR : (a : ℝ) < 0 := Int.cast_lt_zero.mpr ha
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) haR
    rw [hm] at hpos hlt1
    have hm_gt : (0 : ℤ) < m := Int.cast_pos.mp hpos
    have hm_lt : m < (1 : ℤ) := by exact_mod_cast hlt1
    omega
  · by_cases hn2 : n = 2
    · subst hn2
      exact h1 a ha
    · exact h2 n a (by omega) ha

end OMA.R_mo_140261_R2
