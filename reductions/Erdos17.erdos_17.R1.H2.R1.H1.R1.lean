import OMAReductions.R_Erdos17_erdos_17_R1_H2_R1
import Mathlib

/-!
# A cube-root sieve for short witnesses

Sieve only the upper endpoint. Beyond the cube-root cutoff every
surviving composite is the product of two primes, including the
possibility of a square. A separate bilinear upper estimate can
therefore remove all composites from the lower estimate.
-/

namespace OMA.R_Erdos17_erdos_17_R1_H2_R1_H1_R1

open Finset
open scoped Classical

private lemma twoFactors (x : ℕ) (hx : 2 ≤ x) (h : ¬ x.Prime)
    (rough : x < x.minFac ^ 3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ x < p^3 ∧ x = p*q := by
  let p := x.minFac
  let q := x / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have he : p * q = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hpq : p ≤ q := Nat.minFac_le_div (by omega) h
  refine ⟨p, q, hp, ?_, hpq, rough, he.symm⟩
  by_contra hc
  have hq : 2 ≤ q := hp.two_le.trans hpq
  have hd : q.minFac ∣ x := (Nat.minFac_dvd q).trans
    (show q ∣ x from he ▸ dvd_mul_left q p)
  have hl : p ≤ q.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : q ≠ 1)).two_le hd
  have hsq : p^2 ≤ q :=
    (Nat.pow_le_pow_left hl 2).trans (Nat.minFac_sq_le_self (by omega) hc)
  exact (not_le.mpr rough) (calc
    p ^ 3 = p * p ^ 2 := by ring
    _ ≤ p * q := Nat.mul_le_mul_left _ hsq
    _ = x := he)

/-- Lower estimate with the upper endpoint sifted only through its cube root. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, Even n →
    let s := (Icc 2 n.sqrt).filter fun r => r.Prime ∧ n+r < (n+r).minFac ^ 3
    4 * (n.sqrt : ℝ) * n <
      5 * (s.card : ℝ) * n.totient * Real.log n ^ 2

/-- Upper estimate for shifted products of two large primes. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, Even n →
    let b := (Icc 2 n.sqrt).filter fun r => r.Prime ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ n+r < p^3 ∧ n+r = p*q
    5 * (b.card : ℝ) * n.totient * Real.log n ^ 2 ≤
      4 * (n.sqrt : ℝ) * n

theorem main : H1 → H2 → OMA.R_Erdos17_erdos_17_R1_H2_R1.H1 := by
  rintro ⟨N, lower⟩ ⟨M, upper⟩
  refine ⟨max N M, fun n hn he _ => ?_⟩
  by_contra h
  have lo := lower n (le_trans (le_max_left _ _) hn) he
  have hi := upper n (le_trans (le_max_right _ _) hn) he
  apply (not_le.mpr lo)
  refine le_trans ?_ hi
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro r hr
  obtain ⟨hrange, hrp, rough⟩ := mem_filter.mp hr
  have hx : ¬ (n+r).Prime := fun hp => h ⟨r, hrp, hp, (mem_Icc.mp hrange).2⟩
  exact mem_filter.mpr ⟨hrange, hrp, twoFactors (n+r)
    (hrp.two_le.trans (Nat.le_add_left _ _)) hx rough⟩

end OMA.R_Erdos17_erdos_17_R1_H2_R1_H1_R1
