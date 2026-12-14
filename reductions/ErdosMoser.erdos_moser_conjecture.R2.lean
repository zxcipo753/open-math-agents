import FormalConjectures.Wikipedia.ErdosMoser

/-!
Unconditionally resolves both `k = 1` (forcing `m = 3`) and `k = 2` (proving impossibility
via the closed-form sum of squares identity `6 * powerSum 2 m = (m - 1) * m * (2 * m - 1)`),
and splits the remaining `k ≥ 3` regime across even (`H1`) and odd (`H2`) exponents.
-/

namespace OMA.R_ErdosMoser_erdos_moser_conjecture_R2

open ErdosMoser

/-- Even exponents `k ≥ 4`. -/
def H1 : Prop :=
  ∀ k m : ℕ, 4 ≤ k → Even k → 0 < m → powerSum k m = m ^ k → False

/-- Odd exponents `k ≥ 3`. -/
def H2 : Prop :=
  ∀ k m : ℕ, 3 ≤ k → Odd k → 0 < m → powerSum k m = m ^ k → False

theorem main : H1 → H2 → type_of% @ErdosMoser.erdos_moser_conjecture := by
  intro h1 h2 k m hk hm heq
  by_cases hk1 : k = 1
  · subst hk1
    have hsum1 : ∀ n : ℕ, 2 * powerSum 1 n = n * (n - 1) := by
      intro n
      induction n with
      | zero => simp [powerSum]
      | succ n ih =>
        cases n with
        | zero => simp [powerSum]
        | succ n =>
          have hstep : powerSum 1 (n + 2) = powerSum 1 (n + 1) + (n + 1) := by
            unfold powerSum
            rw [Finset.sum_Ico_succ_top (by omega)]
            simp
          rw [hstep, Nat.mul_add, ih]
          simp only [Nat.add_sub_cancel]
          ring
    have h2 := hsum1 m
    rw [heq, pow_one] at h2
    have hmul : m * (m - 1) = m * 2 := by linarith
    have hm1 : m - 1 = 2 := Nat.eq_of_mul_eq_mul_left hm hmul
    exact ⟨rfl, by omega⟩
  · by_cases hk2 : k = 2
    · subst hk2
      have hsum2 : ∀ n : ℕ, 6 * powerSum 2 n = (n - 1) * n * (2 * n - 1) := by
        intro n
        induction n with
        | zero => simp [powerSum]
        | succ n ih =>
          cases n with
          | zero => simp [powerSum]
          | succ n =>
            have hstep : powerSum 2 (n + 2) = powerSum 2 (n + 1) + (n + 1) ^ 2 := by
              unfold powerSum
              rw [Finset.sum_Ico_succ_top (by omega)]
            rw [hstep, Nat.mul_add, ih]
            have h1' : n + 1 - 1 = n := by omega
            have h2' : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
            have h3' : n + 2 - 1 = n + 1 := by omega
            have h4' : 2 * (n + 2) - 1 = 2 * n + 3 := by omega
            rw [h1', h2', h3', h4']
            ring
      have h6 := hsum2 m
      rw [heq] at h6
      have hmul : m * (6 * m) = m * ((m - 1) * (2 * m - 1)) := by
        calc m * (6 * m) = 6 * m ^ 2 := by ring
          _ = (m - 1) * m * (2 * m - 1) := h6
          _ = m * ((m - 1) * (2 * m - 1)) := by ring
      have hquad : 6 * m = (m - 1) * (2 * m - 1) := Nat.eq_of_mul_eq_mul_left hm hmul
      by_cases hm4 : m ≤ 4
      · interval_cases m <;> norm_num at hquad
      · have hge5 : 5 ≤ m := by omega
        have h1' : (m - 1 : ℕ) * (2 * m - 1) ≥ 4 * (2 * m - 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
    · exfalso
      rcases Nat.even_or_odd k with hev | hodd
      · have ⟨_m_eo, _hm_eo⟩ := hev
        exact h1 k m (by omega) hev hm heq
      · have ⟨_m_eo, _hm_eo⟩ := hodd
        exact h2 k m (by omega) hodd hm heq

end OMA.R_ErdosMoser_erdos_moser_conjecture_R2
