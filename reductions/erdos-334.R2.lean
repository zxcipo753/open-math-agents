import OMAStatements.S_erdos_334

/-!
# Linear-Case Proof and Odd-Exponent Reduction of Erdos Problem 334

Unconditionally proves the `k = 1` case (`bestSmoothBound n ≤ n` for `n ≥ 2` via `n = (n - 1) + 1`)
and proves downward monotonicity in `k` (`b ^ k ≤ b ^ (k + 1)`), collapsing all even `k ≥ 4` to
odd `k + 1` and leaving only `k = 2` and odd `k ≥ 3`.
-/

namespace OMA.R_erdos_334_R2

open Filter OMA.S_erdos_334

/-- Quadratic smooth-sum bound (`k = 2`): eventually `(bestSmoothBound n) ^ 2 ≤ n`. -/
def H1 : Prop :=
  ∀ᶠ n in atTop, (bestSmoothBound n) ^ 2 ≤ n

/-- Higher odd exponents (`k ≥ 3`, odd `k`): eventually `(bestSmoothBound n) ^ k ≤ n`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Odd k → ∀ᶠ n in atTop, (bestSmoothBound n) ^ k ≤ n

private lemma bestSmoothBound_le_self {n : ℕ} (hn : 2 ≤ n) : bestSmoothBound n ≤ n := by
  apply Nat.sInf_le
  refine ⟨n - 1, 1, by omega, ?_, ?_⟩
  · intro p hp hdvd
    have hne : n - 1 ≠ 0 := by omega
    have hle : p ≤ n - 1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
    omega
  · intro p hp hdvd
    exact absurd (Nat.dvd_one.mp hdvd) hp.ne_one

private lemma pow_le_pow_succ_nat (b k : ℕ) (hk : 1 ≤ k) : b ^ k ≤ b ^ (k + 1) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [zero_pow (by omega), zero_pow (by omega)]
  · exact Nat.pow_le_pow_right hb (Nat.le_succ k)

theorem main : H1 → H2 → type_of% @OMA.S_erdos_334.main := by
  intro h1 h2 k hk
  by_cases hk1 : k = 1
  · subst hk1
    filter_upwards [eventually_ge_atTop 2] with n hn
    simpa only [pow_one] using bestSmoothBound_le_self hn
  · by_cases hk2 : k = 2
    · subst hk2
      exact h1
    · rcases Nat.even_or_odd k with hev | hodd
      · filter_upwards [h2 (k + 1) (by omega) hev.add_one] with n hn
        exact le_trans (pow_le_pow_succ_nat (bestSmoothBound n) k hk) hn
      · exact h2 k (by omega) hodd

end OMA.R_erdos_334_R2
