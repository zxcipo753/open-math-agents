import OMAReductions.R_Erdos376_erdos_376_R1_H2_R1
import Mathlib

/-!
# A sparse sequence of scales for the two digit restrictions

In a window of length 7^(34k) one can fit 60k ternary or 41k
quinary digits. Even a loss of 2^k relative to independent densities
on an unbounded subsequence leaves exponential growth after weighting.
-/

namespace OMA.R_Erdos376_erdos_376_R1_H2_R1_H1_R1

open Finset

private def window (b m : ℕ) : Finset ℕ :=
  (range (7 ^ m)).filter fun n => ∀ j : Fin (2*m), n / b ^ (j : ℕ) % b ≤ b / 2

/-- A single base allows the full alphabet on each digit of any fitting block. -/
def H1 : Prop := ∀ b m r : ℕ, 2 ≤ b → b ^ r ≤ 7 ^ m →
  (b / 2 + 1) ^ r ≤ (window b m).card

/-- A lower bound on overlap at arbitrarily large scales, allowing exponential loss. -/
def H2 : Prop := ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
  (window 3 (34*k)).card * (window 5 (34*k)).card ≤
    2^k * 7^(34*k) * (window 3 (34*k) ∩ window 5 (34*k)).card

theorem main : H1 → H2 → OMA.R_Erdos376_erdos_376_R1_H2_R1.H1 := by
  intro digits overlap B
  obtain ⟨k,hk,hm⟩ := overlap B
  let m := 34*k
  have t : 2^(60*k) ≤ (window 3 m).card := by
    apply digits 3 m (60*k) (by decide)
    unfold m
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) k
  have q : 3^(41*k) ≤ (window 5 m).card := by
    apply digits 5 m (41*k) (by decide)
    unfold m
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) k
  have growth : 2^k * (2^k * 7^m) * 7^m ≤ 4^m * (2^(60*k) * 3^(41*k)) := by
    unfold m
    simp only [pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) k
  have bound := (Nat.mul_le_mul t q).trans hm
  let joint := window 3 m ∩ window 5 m
  have result : B * 7^m < 4^m * joint.card := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^k * 7^m))
    calc
      _ = B * (2^k * 7^m) * 7^m := by ring
      _ < 2^k * (2^k * 7^m) * 7^m := by
        exact Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_pos_right (hk.trans_lt Nat.lt_two_pow_self) (by positivity))
          (by positivity)
      _ ≤ _ := growth
      _ ≤ 4^m * (2^k * 7^m * joint.card) := Nat.mul_le_mul_left _ bound
      _ = _ := by ring
  refine ⟨m, ?_⟩
  have eq : joint = (range (7 ^ m)).filter fun n =>
      (∀ j : Fin (2*m), n / 3 ^ (j : ℕ) % 3 ≤ 1) ∧
      (∀ j : Fin (2*m), n / 5 ^ (j : ℕ) % 5 ≤ 2) := by
    ext n
    simp only [joint,window,mem_inter,mem_filter]
    norm_num
    tauto
  rw [eq] at result
  exact result

end OMA.R_Erdos376_erdos_376_R1_H2_R1_H1_R1
