import FormalConjectures.Wikipedia.CramerConjecture

/-!
# Reduce the strong numerical Cramér inequality `cramerRatio n < 1` (`n ≥ 4`) by discharging all gaps `≤ 4` unconditionally

Proves unconditionally that for every `n ≥ 4`:
1. `Nat.nth Nat.Prime n ≥ 11 > exp 2`, hence `2 < Real.log (Nat.nth Nat.Prime n)` and
   `4 < (Real.log (Nat.nth Nat.Prime n)) ^ 2`.
2. Every index `n ≥ 4` with `primeGap n ≤ 4` (including all twin and cousin primes) satisfies
   `cramerRatio n < 1` automatically.
3. For every `n ≥ 4`, `primeGap n` is even (since `p_n` and `p_{n+1}` are odd primes), forcing
   every remaining case to have `6 ≤ primeGap n`.

Reduces `cramerRatio n < 1` strictly to even gaps `6 ≤ primeGap n`, split into the finite range
`Nat.nth Nat.Prime n < 10^6` (`H1`) and the asymptotic regime `10^6 ≤ Nat.nth Nat.Prime n` (`H2`).
-/

namespace OMA.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R2

open CramerConjecture

private theorem nth_prime_ge_eleven {n : ℕ} (hn : 4 ≤ n) : 11 ≤ Nat.nth Nat.Prime n := by
  have h4 : Nat.nth Nat.Prime 4 = 11 := Nat.nth_prime_four_eq_eleven
  rw [← h4]
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hn

private theorem two_lt_log_nth_prime {n : ℕ} (hn : 4 ≤ n) :
    (2 : ℝ) < Real.log (Nat.nth Nat.Prime n : ℝ) := by
  have h11 : (11 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by exact_mod_cast nth_prime_ge_eleven hn
  have hexp2 : Real.exp 2 < 11 := by
    rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    have he := Real.exp_one_lt_d9
    have hpos := Real.exp_pos 1
    nlinarith
  have hlt : Real.exp 2 < (Nat.nth Nat.Prime n : ℝ) := lt_of_lt_of_le hexp2 h11
  have hlog := Real.log_lt_log (Real.exp_pos 2) hlt
  rwa [Real.log_exp] at hlog

private theorem cramerRatio_lt_one_of_gap_le_four {n : ℕ} (hn : 4 ≤ n) (hgap : primeGap n ≤ 4) :
    cramerRatio n < 1 := by
  unfold cramerRatio
  have hlog : (2 : ℝ) < Real.log (Nat.nth Nat.Prime n : ℝ) := two_lt_log_nth_prime hn
  have hsq : (4 : ℝ) < (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2 := by nlinarith
  have hgap_r : (primeGap n : ℝ) ≤ 4 := by exact_mod_cast hgap
  exact (div_lt_one (by linarith)).mpr (lt_of_le_of_lt hgap_r hsq)

private theorem primeGap_even {n : ℕ} (hn : 1 ≤ n) : Even (primeGap n) := by
  unfold primeGap
  have hp1 : (Nat.nth Nat.Prime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hp2 : (Nat.nth Nat.Prime (n + 1)).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n + 1)
  have hgt1 : 2 < Nat.nth Nat.Prime n := by
    rw [← Nat.nth_prime_zero_eq_two]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have hgt2 : 2 < Nat.nth Nat.Prime (n + 1) := by
    rw [← Nat.nth_prime_zero_eq_two]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have hodd1 : Nat.nth Nat.Prime n % 2 = 1 := by
    rcases hp1.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hodd2 : Nat.nth Nat.Prime (n + 1) % 2 = 1 := by
    rcases hp2.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hle : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + 1) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  rw [Nat.even_iff]
  omega

/-- Strong Cramér inequality for gaps `≥ 6` below `p_n < 10^6`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → 6 ≤ primeGap n → Even (primeGap n) →
    Nat.nth Nat.Prime n < 10 ^ 6 → cramerRatio n < 1

/-- Strong Cramér inequality for gaps `≥ 6` at large primes `p_n ≥ 10^6`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → 6 ≤ primeGap n → Even (primeGap n) →
    10 ^ 6 ≤ Nat.nth Nat.Prime n → cramerRatio n < 1

theorem main : H1 → H2 → type_of% @CramerConjecture.cramer_conjecture.variants.strict_bound := by
  intro h1 h2 n hn
  by_cases hgap4 : primeGap n ≤ 4
  · exact cramerRatio_lt_one_of_gap_le_four hn hgap4
  · have hev : Even (primeGap n) := primeGap_even (by omega)
    have hge6 : 6 ≤ primeGap n := by
      rcases hev with ⟨k, hk⟩
      omega
    by_cases hsmall : Nat.nth Nat.Prime n < 10 ^ 6
    · exact h1 n hn hge6 hev hsmall
    · exact h2 n hn hge6 hev (not_lt.mp hsmall)

end OMA.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R2
