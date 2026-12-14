import OMAReductions.R_KeithNumber_keith_numbers_infinite_R1

/-!
# Exact `m = 0` Discharge and Dyadic Counting Split (`m = 1` vs. `m = 2^r`) for `KeithNumber.keith_numbers_infinite.R1.H2`

Unconditionally discharges `m = 0` (`N = 0`) and uses `m ≤ 2 ^ m` to split the Keith-number
counting core `OMA.R_KeithNumber_keith_numbers_infinite_R1.H2` cleanly into:
- `H1`: existence of at least one Keith number (`m = 1`);
- `H2`: dyadic lower bounds `2 ^ r ≤ #(Keith ∩ [0, N))` (`1 ≤ r`).
-/

namespace OMA.R_KeithNumber_keith_numbers_infinite_R1_H2_R2

open KeithNumber

/-- At least one Keith number lies below some `N` (`m = 1`). -/
def H1 : Prop :=
  ∃ N : ℕ, 1 ≤ (({N : ℕ | IsKeithNumber N}) ∩ Set.Iio N).ncard

/-- Dyadic counting lower bounds (`m = 2 ^ r`, `1 ≤ r`). -/
def H2 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ N : ℕ, 2 ^ r ≤ (({N : ℕ | IsKeithNumber N}) ∩ Set.Iio N).ncard

theorem main : H1 → H2 → OMA.R_KeithNumber_keith_numbers_infinite_R1.H2 := by
  intro h1 hdyad m
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨0, Nat.zero_le _⟩
  · by_cases hm1 : m = 1
    · subst hm1
      exact h1
    · obtain ⟨N, hN⟩ := hdyad m (by omega)
      have hle : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
      exact ⟨N, le_trans hle hN⟩

end OMA.R_KeithNumber_keith_numbers_infinite_R1_H2_R2
