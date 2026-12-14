import OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R2_H1_R1
import Mathlib

/-!
Count even strips for slopes between one and three halves. The
discrepancy and the odd divisor sum are compared at a dyadic scale.
-/
namespace OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H1_R1_H2_R1

open Finset

/-- Excess of lattice points in even strips, including the row correction. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 128 ≤ p →
    29 * (∑ r ∈ (Ico 1 p).filter (fun r => Even r ∧ 2 * r < p),
      (2 * (((Ico 1 p).filter (fun j => Even ((p+r)*j/p))).card : ℤ) + 2 - p)) ≤
      (p : ℤ) * (4 * Nat.log 2 p + 2 : ℤ)

/-- A lower bound on the odd divisor summatory function. -/
def H2 : Prop :=
  ∀ p : ℕ, 128 ≤ p →
    (p : ℤ) * (10 * Nat.log 2 p + 5 : ℤ) ≤
      29 * ∑ a ∈ (Ico 1 p).filter Odd, ((p / a : ℕ) : ℤ)

lemma strip (p r j : ℕ) (hp : Odd p) (hr : Even r) :
    (-1 : ℤ) ^ (j + r*j%p + 1) =
      1 - 2 * (if Even ((p+r)*j/p) then (1 : ℤ) else 0) := by
  have pos : 0 < p := hp.pos
  have h := Nat.div_add_mod (r*j) p
  have hmod := congrArg (fun n : ℕ => n % 2) h
  change (p * (r*j/p) + r*j%p) % 2 = (r*j) % 2 at hmod
  rw [Nat.add_mod, Nat.mul_mod p, Nat.odd_iff.mp hp, one_mul,
    Nat.even_iff.mp (hr.mul_right j)] at hmod
  rw [add_mul, Nat.mul_add_div pos, pow_succ]
  split
  · next he =>
      have hh := Nat.even_iff.mp he
      have ev : Even (j + r*j%p) := Nat.even_iff.mpr (by omega)
      rw [ev.neg_one_pow]
      norm_num
  · next he =>
      rw [Nat.even_iff] at he
      have od : Odd (j + r*j%p) := Nat.odd_iff.mpr (by omega)
      rw [od.neg_one_pow]
      norm_num

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H1_R1.H2 := by
  intro excess divisor p hp hlarge
  have row (r : ℕ) (hr : r ∈ (Ico 1 p).filter (fun r => Even r ∧ 2*r < p)) :
      (∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (j + r*j%p + 1)) - 1 =
      -(2 * (((Ico 1 p).filter (fun j => Even ((p+r)*j/p))).card : ℤ) + 2 - p) := by
    simp_rw [strip p r _ (hp.odd_of_ne_two (by omega)) (mem_filter.mp hr).2.1]
    rw [sum_sub_distrib, ← mul_sum, ← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]
    omega
  rw [sum_congr rfl row, sum_neg_distrib]
  linarith only [excess p hp hlarge, divisor p hlarge]

end OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H1_R1_H2_R1
