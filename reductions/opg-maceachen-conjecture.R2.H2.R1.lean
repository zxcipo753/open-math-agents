import OMAReductions.R_opg_maceachen_conjecture_R2

/-!
# Small-Prime Vacuity Discharges (`p < 37`) and `p ≡ 1, 5 (mod 6)` Split for MacEachen's Conjecture (`R2.H2`)

Unconditionally discharges every odd prime `p < 37` (`p ∈ {3, 5, 7, 11, 13, 17, 19, 23, 29, 31}`)
by exhibiting a concrete squarefree primorial product (`2, 6, 12, 30`) whose distance to `p`
leaves no prime `r > q` with `r^2 ≤ Nat.dist p m`, contradicting the obstruction hypothesis of
`R2.H2`.

For all remaining primes `37 ≤ p`, proves `p % 6 = 1 ∨ p % 6 = 5` and splits cleanly into:
- `H1`: primes `37 ≤ p` with `p % 6 = 1`;
- `H2`: primes `37 ≤ p` with `p % 6 = 5`.
-/

namespace OMA.R_opg_maceachen_conjecture_R2_H2_R1

private lemma primorial_two : primorial 2 = 2 := by decide
private lemma primorial_three : primorial 3 = 6 := by decide
private lemma primorial_five : primorial 5 = 30 := by decide

private lemma contra_from_small_prod {p q m : ℕ} (S : Finset ℕ)
    (hS : ∀ k ∈ S, Nat.Prime k) (hq : q ∈ S) (hqp : q < p)
    (hprod : S.prod primorial = m) (hne : p ≠ m) (hlt : m < 2 * p)
    (hno : ∀ r : ℕ, r.Prime → q < r → ¬ r ^ 2 ≤ Nat.dist p m)
    (hobs : ∀ S : Finset ℕ, (∀ k ∈ S, Nat.Prime k) → ∀ q ∈ S, q < p →
      p ≠ S.prod primorial → S.prod primorial < 2 * p →
      ∃ r : ℕ, r.Prime ∧ q < r ∧ r ^ 2 ≤ Nat.dist p (S.prod primorial) ∧
        (S.prod primorial < p → r ∣ Nat.dist p (S.prod primorial))) : False := by
  have hne' : p ≠ S.prod primorial := by rwa [hprod]
  have hlt' : S.prod primorial < 2 * p := by rwa [hprod]
  obtain ⟨r, hr, hqr, hsq, _⟩ := hobs S hS q hq hqp hne' hlt'
  rw [hprod] at hsq
  exact hno r hr hqr hsq

private lemma odd_prime_lt_37 : ∀ p ∈ Finset.range 37, p.Prime → p % 2 = 1 →
    p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 := by
  decide

private lemma not_sq_le_of_lt {q r d : ℕ} (hqr : q < r) (hd : d < (q + 1) ^ 2) : ¬ r ^ 2 ≤ d := by
  have h1 : q + 1 ≤ r := hqr
  have h2 : (q + 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left h1 2
  omega

private lemma prime_mod_six_one_or_five {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : p % 2 ≠ 0 := by
    intro h0
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  omega

/-- Primes `37 ≤ p` with `p ≡ 1 (mod 6)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 37 ≤ p → p % 6 = 1 →
    (∀ S : Finset ℕ, (∀ k ∈ S, Nat.Prime k) → ∀ q ∈ S, q < p →
      p ≠ S.prod primorial → S.prod primorial < 2 * p →
      ∃ r : ℕ, r.Prime ∧ q < r ∧ r ^ 2 ≤ Nat.dist p (S.prod primorial) ∧
        (S.prod primorial < p → r ∣ Nat.dist p (S.prod primorial))) →
    ∃ S : Finset ℕ, (∀ k ∈ S, Nat.Prime k) ∧ ∃ q ∈ S, q < p ∧
      p < S.prod primorial ∧ S.prod primorial < 2 * p ∧
      ∀ r : ℕ, r.Prime → q < r → r ^ 2 ≤ S.prod primorial - p →
        ¬ r ∣ S.prod primorial - p

/-- Primes `37 ≤ p` with `p ≡ 5 (mod 6)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 37 ≤ p → p % 6 = 5 →
    (∀ S : Finset ℕ, (∀ k ∈ S, Nat.Prime k) → ∀ q ∈ S, q < p →
      p ≠ S.prod primorial → S.prod primorial < 2 * p →
      ∃ r : ℕ, r.Prime ∧ q < r ∧ r ^ 2 ≤ Nat.dist p (S.prod primorial) ∧
        (S.prod primorial < p → r ∣ Nat.dist p (S.prod primorial))) →
    ∃ S : Finset ℕ, (∀ k ∈ S, Nat.Prime k) ∧ ∃ q ∈ S, q < p ∧
      p < S.prod primorial ∧ S.prod primorial < 2 * p ∧
      ∀ r : ℕ, r.Prime → q < r → r ^ 2 ≤ S.prod primorial - p →
        ¬ r ∣ S.prod primorial - p

theorem main : H1 → H2 → OMA.R_opg_maceachen_conjecture_R2.H2 := by
  intro h1 h2 p hp hodd hobs
  have hprod2 : ({2} : Finset ℕ).prod primorial = 2 := by
    simp
  have hprod3 : ({3} : Finset ℕ).prod primorial = 6 := by
    simp [primorial_three]
  have hprod23 : ({2, 3} : Finset ℕ).prod primorial = 12 := by
    rw [Finset.prod_pair (by decide : (2 : ℕ) ≠ 3), primorial_two, primorial_three]
    rfl
  have hprod5 : ({5} : Finset ℕ).prod primorial = 30 := by
    simp [primorial_five]
  have hS2 : ∀ k ∈ ({2} : Finset ℕ), Nat.Prime k := by
    intro k hk; simp at hk; subst hk; decide
  have hS3 : ∀ k ∈ ({3} : Finset ℕ), Nat.Prime k := by
    intro k hk; simp at hk; subst hk; decide
  have hS23 : ∀ k ∈ ({2, 3} : Finset ℕ), Nat.Prime k := by
    intro k hk; simp at hk; rcases hk with rfl | rfl <;> decide
  have hS5 : ∀ k ∈ ({5} : Finset ℕ), Nat.Prime k := by
    intro k hk; simp at hk; subst hk; decide
  by_cases h37 : 37 ≤ p
  · rcases prime_mod_six_one_or_five hp (by omega) with hm1 | hm5
    · exact h1 p hp h37 hm1 hobs
    · exact h2 p hp h37 hm5 hobs
  · exfalso
    have hcases := odd_prime_lt_37 p (Finset.mem_range.mpr (by omega)) hp (Nat.odd_iff.mp hodd)
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact contra_from_small_prod (q := 2) {2} hS2 (by simp) (by omega) hprod2 (by omega) (by omega)
        (fun r _ hqr => not_sq_le_of_lt hqr (by decide)) hobs
    · exact contra_from_small_prod (q := 3) {3} hS3 (by simp) (by omega) hprod3 (by omega) (by omega)
        (fun r _ hqr => not_sq_le_of_lt hqr (by decide)) hobs
    · exact contra_from_small_prod (q := 3) {3} hS3 (by simp) (by omega) hprod3 (by omega) (by omega)
        (fun r _ hqr => not_sq_le_of_lt hqr (by decide)) hobs
    · exact contra_from_small_prod (q := 3) {2, 3} hS23 (by simp) (by omega) hprod23 (by omega) (by omega)
        (fun r _ hqr => not_sq_le_of_lt hqr (by decide)) hobs
    · exact contra_from_small_prod (q := 3) {2, 3} hS23 (by simp) (by omega) hprod23 (by omega) (by omega)
        (fun r _ hqr => not_sq_le_of_lt hqr (by decide)) hobs
    · exact contra_from_small_prod (q := 3) {2, 3} hS23 (by simp) (by omega) hprod23 (by omega) (by omega)
        (fun r _ hqr => not_sq_le_of_lt hqr (by decide)) hobs
    · exact contra_from_small_prod (q := 3) {2, 3} hS23 (by simp) (by omega) hprod23 (by omega) (by omega)
        (fun r _ hqr => not_sq_le_of_lt hqr (by decide)) hobs
    · exact contra_from_small_prod (q := 3) {2, 3} hS23 (by simp) (by omega) hprod23 (by omega) (by omega)
        (fun r _ hqr => not_sq_le_of_lt hqr (by decide)) hobs
    · exact contra_from_small_prod (q := 5) {5} hS5 (by simp) (by omega) hprod5 (by omega) (by omega)
        (fun r _ hqr => not_sq_le_of_lt hqr (by decide)) hobs
    · exact contra_from_small_prod (q := 5) {5} hS5 (by simp) (by omega) hprod5 (by omega) (by omega)
        (fun r _ hqr => not_sq_le_of_lt hqr (by decide)) hobs

end OMA.R_opg_maceachen_conjecture_R2_H2_R1
