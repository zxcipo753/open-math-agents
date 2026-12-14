import OMAReductions.R_Erdos412_erdos_412_R1_H2_R1

/-!
# Unconditional `n ∈ {9, 25, 49}` Discharges (`81 ≤ n`) and Mod-3 Root Split for `Erdos412.erdos_412.R1.H2.R1.H1`

Unconditionally proves that every `n ≥ 2` whose entire `σ₁`-orbit consists of odd squares satisfies
`n = r * r` with `Odd r` and `r ∉ {1, 3, 5, 7}` (since `σ₁ 9 = 13`, `σ₁ 25 = 31`, `σ₁ 49 = 57` are
all non-squares), forcing `9 ≤ r` (`81 ≤ n`).
Splits the surviving odd-square orbit seeds cleanly by `3 ∣ r`:
- `H1`: `3 ∣ r` (`9 ≤ r`, `Odd r`, `9 ∣ n`);
- `H2`: `¬ 3 ∣ r` (`11 ≤ r`, `Odd r`).
-/

namespace OMA.R_Erdos412_erdos_412_R1_H2_R1_H1_R1

open ArithmeticFunction.sigma

private lemma not_sq_sigma_nine : ¬ IsSquare (σ 1 9) := by
  have h : σ 1 9 = 13 := by rw [ArithmeticFunction.sigma_one_apply]; decide
  rw [h]
  rintro ⟨k, hk⟩
  have hle : k ≤ 4 := by nlinarith
  interval_cases k <;> omega

private lemma not_sq_sigma_25 : ¬ IsSquare (σ 1 25) := by
  have h : σ 1 25 = 31 := by rw [ArithmeticFunction.sigma_one_apply]; decide
  rw [h]
  rintro ⟨k, hk⟩
  have hle : k ≤ 6 := by nlinarith
  interval_cases k <;> omega

private lemma not_sq_sigma_49 : ¬ IsSquare (σ 1 49) := by
  have h : σ 1 49 = 57 := by rw [ArithmeticFunction.sigma_one_apply]; decide
  rw [h]
  rintro ⟨k, hk⟩
  have hle : k ≤ 8 := by nlinarith
  interval_cases k <;> omega

/-- Odd-square orbit seeds `n = r * r` with `9 ≤ r`, `Odd r`, and `3 ∣ r`. -/
def H1 : Prop :=
  ∀ r : ℕ, 9 ≤ r → Odd r → 3 ∣ r →
    (∀ k : ℕ, Odd ((σ 1)^[k] (r * r)) ∧ IsSquare ((σ 1)^[k] (r * r))) →
    ∃ m : ℕ, 2 ≤ m ∧ Even m ∧
      ∃ i j : ℕ, (σ 1)^[i] (r * r) = (σ 1)^[j] m

/-- Odd-square orbit seeds `n = r * r` with `11 ≤ r`, `Odd r`, and `¬ 3 ∣ r`. -/
def H2 : Prop :=
  ∀ r : ℕ, 11 ≤ r → Odd r → ¬ 3 ∣ r →
    (∀ k : ℕ, Odd ((σ 1)^[k] (r * r)) ∧ IsSquare ((σ 1)^[k] (r * r))) →
    ∃ m : ℕ, 2 ≤ m ∧ Even m ∧
      ∃ i j : ℕ, (σ 1)^[i] (r * r) = (σ 1)^[j] m

theorem main : H1 → H2 → OMA.R_Erdos412_erdos_412_R1_H2_R1.H1 := by
  intro hdiv hndiv n hn horb
  obtain ⟨hodd0, r, hr⟩ := horb 0
  simp only [Function.iterate_zero, id_eq] at hodd0 hr
  have hodd_r : Odd r := by
    rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ho
    · exfalso
      have hev : Even n := ⟨2 * t * t, by rw [hr]; ring⟩
      exact (Nat.not_even_iff_odd.mpr hodd0) hev
    · exact ho
  have hsq1 : IsSquare (σ 1 n) := by simpa using (horb 1).2
  have hr9 : 9 ≤ r := by
    by_contra hlt
    have hr_cases : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by
      rcases hodd_r with ⟨t, rfl⟩
      omega
    rcases hr_cases with rfl | rfl | rfl | rfl
    · omega
    · rw [hr] at hsq1; exact not_sq_sigma_nine hsq1
    · rw [hr] at hsq1; exact not_sq_sigma_25 hsq1
    · rw [hr] at hsq1; exact not_sq_sigma_49 hsq1
  rw [hr] at horb ⊢
  by_cases h3 : 3 ∣ r
  · exact hdiv r hr9 hodd_r h3 horb
  · have hr11 : 11 ≤ r := by
      rcases hodd_r with ⟨t, rfl⟩
      by_contra hlt
      have : 2 * t + 1 = 9 := by omega
      exact h3 ⟨3, by omega⟩
    exact hndiv r hr11 hodd_r h3 horb

end OMA.R_Erdos412_erdos_412_R1_H2_R1_H1_R1
