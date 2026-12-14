import FormalConjectures.Wikipedia.FeitThompsonPrimeConjecture

/-!
# Reduction for the Feit–Thompson Prime Conjecture

We unconditionally prove the case `p = 2`: for every prime `q > 2`,
`(q ^ 2 - 1) / (q - 1) = q + 1` is even whereas `(2 ^ q - 1) / (2 - 1) = 2 ^ q - 1` is odd,
so `(q ^ 2 - 1) / (q - 1)` cannot divide `(2 ^ q - 1) / (2 - 1)`.
The remaining odd prime pairs `3 ≤ p < q` are split modulo `4` on `p`:
* `H1`: `p % 4 = 1`,
* `H2`: `p % 4 = 3`.
-/

namespace OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R2

private lemma case_p_eq_two {q : ℕ} (hq : q.Prime) (h2q : 2 < q) :
    ¬ (q ^ 2 - 1) / (q - 1) ∣ (2 ^ q - 1) / (2 - 1) := by
  have hq_odd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h1
    · omega
    · exact h1
  have hq1_pos : 0 < q - 1 := by omega
  have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    have : 1 ≤ q := by omega
    zify [this, show 1 ≤ q ^ 2 by nlinarith]
    ring
  have hlhs : (q ^ 2 - 1) / (q - 1) = q + 1 := by
    rw [hfac, Nat.mul_div_cancel _ hq1_pos]
  have hrhs : (2 ^ q - 1) / (2 - 1) = 2 ^ q - 1 := by simp
  rw [hlhs, hrhs]
  intro hdvd
  have h2dvd_lhs : 2 ∣ q + 1 := ⟨(q + 1) / 2, by omega⟩
  have h2dvd_rhs : 2 ∣ 2 ^ q - 1 := dvd_trans h2dvd_lhs hdvd
  have hpow_ge : 2 ≤ 2 ^ q := by
    have : 2 ^ 1 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have h2dvd_pow : 2 ∣ 2 ^ q := dvd_pow_self 2 (by omega : q ≠ 0)
  have h2dvd_one : 2 ∣ 1 := by
    have hsub := Nat.dvd_sub h2dvd_pow h2dvd_rhs
    have heq : 2 ^ q - (2 ^ q - 1) = 1 := by omega
    rwa [heq] at hsub
  omega

def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p % 4 = 1 → p < q →
    ¬ (q ^ p - 1) / (q - 1) ∣ (p ^ q - 1) / (p - 1)

def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p % 4 = 3 → p < q →
    ¬ (q ^ p - 1) / (q - 1) ∣ (p ^ q - 1) / (p - 1)

theorem main : H1 → H2 → type_of% @FeitThompsonPrimeConjecture.feit_thompson_primes := by
  intro h1 h2 p q hp hq hpq
  rcases hp.eq_two_or_odd with rfl | hpodd
  · exact case_p_eq_two hq hpq
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod4 with h1m | h3m
    · exact h1 p q hp hq hp3 h1m hpq
    · exact h2 p q hp hq hp3 h3m hpq

end OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R2
