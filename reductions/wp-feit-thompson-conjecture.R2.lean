import OMAStatements.S_wp_feit_thompson_conjecture

/-!
# Even-Prime Discharges (`p = 2`, `q = 2`) and Order Split (`p < q` vs. `q < p`) for the Feit–Thompson Conjecture (`R1`)

Unconditionally proves the Feit–Thompson non-divisibility whenever `p = 2` (using `q + 1 < 2^q - 1`
for odd primes `q ≥ 3`) or `q = 2` (using parity: `p + 1` is even while `2^p - 1` is odd for odd
primes `p ≥ 3`), and splits distinct odd primes into `p < q` (`H1`, size-comparison regime) and
`q < p` (`H2`, open core).
-/

namespace OMA.R_wp_feit_thompson_conjecture_R2

private lemma two_pow_gt_add_two {n : ℕ} (hn : 3 ≤ n) : n + 2 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

private lemma case_p_eq_two {q : ℕ} (hq : q.Prime) (hne : 2 ≠ q) :
    ¬ ((2 ^ q - 1) / (2 - 1) ∣ (q ^ 2 - 1) / (q - 1)) := by
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hlhs : (2 ^ q - 1) / (2 - 1) = 2 ^ q - 1 := Nat.div_one _
  have hrhs : (q ^ 2 - 1) / (q - 1) = q + 1 := by
    have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
      ring
    rw [hfac, Nat.mul_div_cancel _ (by omega)]
  rw [hlhs, hrhs]
  intro hdvd
  have hle : 2 ^ q - 1 ≤ q + 1 := Nat.le_of_dvd (by omega) hdvd
  have hgt := two_pow_gt_add_two hq3
  omega

private lemma case_q_eq_two {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) :
    ¬ ((p ^ 2 - 1) / (p - 1) ∣ (2 ^ p - 1) / (2 - 1)) := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hlhs : (p ^ 2 - 1) / (p - 1) = p + 1 := by
    have hfac : p ^ 2 - 1 = (p + 1) * (p - 1) := by
      zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]
      ring
    rw [hfac, Nat.mul_div_cancel _ (by omega)]
  have hrhs : (2 ^ p - 1) / (2 - 1) = 2 ^ p - 1 := Nat.div_one _
  rw [hlhs, hrhs]
  intro hdvd
  have hodd_p : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hne
    · exact h
  have h2dvd_lhs : 2 ∣ p + 1 := by omega
  have h2dvd_rhs : 2 ∣ 2 ^ p - 1 := dvd_trans h2dvd_lhs hdvd
  have h2dvd_pow : 2 ∣ 2 ^ p := dvd_pow_self 2 (by omega)
  have h2dvd_one : 2 ∣ 1 := by
    have hsub : 2 ^ p - (2 ^ p - 1) = 1 := by
      have : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
      omega
    rw [← hsub]
    exact Nat.dvd_sub h2dvd_pow h2dvd_rhs
  omega

/-- Size-comparison regime (`3 ≤ p < q`, both prime). -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p < q →
    ¬ ((p ^ q - 1) / (p - 1) ∣ (q ^ p - 1) / (q - 1))

/-- Open Feit–Thompson core (`3 ≤ q < p`, both prime). -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ q → q < p →
    ¬ ((p ^ q - 1) / (p - 1) ∣ (q ^ p - 1) / (q - 1))

theorem main : H1 → H2 → type_of% @OMA.S_wp_feit_thompson_conjecture.main := by
  intro h1 h2 p q hp hq hne
  by_cases hp2 : p = 2
  · subst hp2; exact case_p_eq_two hq hne
  · by_cases hq2 : q = 2
    · subst hq2; exact case_q_eq_two hp hne
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hq3 : 3 ≤ q := by have := hq.two_le; omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h1 p q hp hq hp3 hlt
      · exact h2 p q hp hq hq3 hgt

end OMA.R_wp_feit_thompson_conjecture_R2
