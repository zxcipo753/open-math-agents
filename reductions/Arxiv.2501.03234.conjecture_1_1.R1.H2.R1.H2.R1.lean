import OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1
import Mathlib

/-!
An exact formula for long odd rows. Pairing adjacent crossings leaves a
harmonic main term and a signed sum of normalized division remainders.
-/
namespace OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1_H2_R1

open Finset OMA.R_Arxiv_2501_03234_conjecture_1_1_R1

/-- Compare each left endpoint with its unit interval. -/
def H1 : Prop :=
  ∀ n : ℕ, 100000 ≤ 2*n+1 →
    ((2 * (n : ℝ) + 1) / 2 *
        Real.log ((2 * (n : ℝ) + 1) / (2 * ((Nat.sqrt n : ℝ) + 1) + 1)) -
        ((n : ℝ) - ((Nat.sqrt n : ℝ) + 1))) ≤
      ∑ k ∈ Ico (Nat.sqrt n + 1) n, (((2*n+1 : ℕ) : ℝ) / (2*k+1) - 1)

/-- One-sided cancellation for the sawtooth terms at prime numerators. -/
def H2 : Prop :=
  ∀ n : ℕ, (2*n+1).Prime → 100000 ≤ 2*n+1 →
    ((Nat.sqrt n + 1 : ℕ) : ℝ)^2 - ((2 * (n : ℝ) + 1) / 2 *
        Real.log ((2 * (n : ℝ) + 1) / (2 * ((Nat.sqrt n : ℝ) + 1) + 1)) -
        ((n : ℝ) - ((Nat.sqrt n : ℝ) + 1))) ≤
      ∑ k ∈ Ico (Nat.sqrt n + 1) n,
        2 * (∑ m ∈ Ico 1 (2*k+1),
          (-1 : ℝ)^m * (((m*(2*n+1)-1) % (2*k+1) : ℕ) : ℝ)) / (2*k+1)

lemma crossings (p a k : ℕ) (hp : 0 < p) :
    (a : ℝ) * (∑ m ∈ Ico 1 (2*k+1), (-1 : ℝ)^m * (((m*p-1)/a : ℕ) : ℝ)) +
      (∑ m ∈ Ico 1 (2*k+1), (-1 : ℝ)^m * (((m*p-1)%a : ℕ) : ℝ)) = (k : ℝ) * p := by
  rw [mul_sum, ← sum_add_distrib]
  have eval (m : ℕ) (hm : m ∈ Ico 1 (2*k+1)) :
      (a : ℝ) * ((-1 : ℝ)^m * (((m*p-1)/a : ℕ) : ℝ)) +
        (-1 : ℝ)^m * (((m*p-1)%a : ℕ) : ℝ) = (-1 : ℝ)^m * (m*p-1 : ℝ) := by
    have pos : 1 ≤ m*p := Nat.mul_pos (mem_Ico.mp hm).1 hp
    have h := congrArg (fun t : ℕ => (t : ℝ)) (Nat.div_add_mod (m*p-1) a)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub pos, Nat.cast_one] at h
    rw [mul_left_comm, ← mul_add, h]
  rw [sum_congr rfl eval]
  clear eval
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega, sum_Ico_succ_top (by omega),
      sum_Ico_succ_top (by omega), ih, show 2*k+1+1 = 2*(k+1) by omega,
      pow_succ (-1 : ℝ) (2*k), pow_mul, pow_mul]
    norm_num
    ring

lemma row (p k : ℕ) (hp : 0 < p) (hk : 2*k+1 < p) :
    ((∑ j ∈ Ico 1 p, (-1 : ℤ)^((2*k+1)*j/p) : ℤ) : ℝ) =
      ((p : ℝ)/(2*k+1) - 1) +
      2 * (∑ m ∈ Ico 1 (2*k+1),
        (-1 : ℝ)^m * (((m*p-1) % (2*k+1) : ℕ) : ℝ)) / (2*k+1) := by
  rw [inner_eq p (2*k+1) hp (by omega) hk, show 2*k+1-1 = 2*k by omega, pow_mul]
  have h := crossings p (2*k+1) k hp
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_natCast,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_one_sq, one_pow, mul_one]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
  field_simp
  linarith only [h]

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1.H2 := by
  intro harmonic cancel n hp hn
  have e := sum_congr (s₁ := Ico (Nat.sqrt n + 1) n) rfl
    (fun k hk => row (2*n+1) k (by omega) (by have := (mem_Ico.mp hk).2; omega))
  rw [sum_add_distrib, ← Int.cast_sum] at e
  apply (Int.cast_le (R := ℝ)).mp
  rw [e, Int.cast_pow, Int.cast_natCast]
  linarith only [harmonic n hn, cancel n hp hn]

end OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1_H2_R1
