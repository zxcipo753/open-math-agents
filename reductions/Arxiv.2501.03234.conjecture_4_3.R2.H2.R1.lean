import OMAReductions.R_Arxiv_2501_03234_conjecture_4_3_R2
import Mathlib

/-!
Reflection and transposition convert the signed row tail to a square
with a diagonal term and a bilinear remainder.
-/

namespace OMA.R_Arxiv_2501_03234_conjecture_4_3_R2_H2_R1

open Finset OMA.R_Arxiv_2501_03234_conjecture_4_3_R2

/-- Quadratic discrepancy on the odd diagonal. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 ≤ p →
    -(p : ℤ) ≤ 20 * ∑ i ∈ Ico 96 (p / 2), (-1 : ℤ) ^ ((2*i+1)^2 / p)

/-- Bilinear discrepancy on the punctured odd square. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 ≤ p →
    -36 * (p : ℤ) ≤ 25 * ∑ i ∈ Ico 96 (p / 2),
      ∑ j ∈ (Ico 96 (p / 2)).erase i, (-1 : ℤ) ^ ((2*i+1)*(2*j+1) / p)

lemma reflect (p : ℕ) (hp : p.Prime) (ho : Odd p) (i : ℕ) (hi : i < p/2) :
    ∑ j ∈ Ico 1 p, (-1 : ℤ)^((2*i+1)*j/p) =
      2 * ∑ j ∈ range (p/2), (-1 : ℤ)^((2*i+1)*(2*j+1) / p) := by
  obtain ⟨n, rfl⟩ := ho
  rw [split_rows, show (2*n+1)/2 = n by omega, two_mul (_ : ℤ)]
  congr 1
  rw [← sum_range_reflect (fun j => (-1 : ℤ)^((2*i+1)*(2*j+1) / (2*n+1)))]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have h := refl_aux (2*n+1) (2*j+2) (2*i+1) hp (by omega) (by omega)
    (by omega) (by omega)
  rw [mul_comm _ (2*i+1), mul_comm (2*j+2) (2*i+1),
      show 2*n+1-(2*j+2) = 2*(n-1-j)+1 by omega] at h
  have eq : (2*i+1)*(2*j+2)/(2*n+1) + 2*((2*i+1)*(2*(n-1-j)+1)/(2*n+1)) =
      (2*i+1)*(2*(n-1-j)+1)/(2*n+1) + 2*i := by omega
  have sign (a b : ℕ) : (-1 : ℤ)^(a+2*b) = (-1 : ℤ)^a := by
    rw [pow_add, pow_mul]
    norm_num
  simpa only [sign] using congrArg (fun a => (-1 : ℤ)^a) eq

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_4_3_R2.H2 := by
  intro diag off p hp hlarge
  have ho := hp.odd_of_ne_two (by omega)
  let entry (p i j : ℕ) : ℤ := (-1 : ℤ)^((2*i+1)*(2*j+1) / p)
  let A := range 96
  let B := Ico 96 (p/2)
  let blockSum (U V : Finset ℕ) := ∑ i ∈ U, ∑ j ∈ V, entry p i j
  have decomp (U : Finset ℕ) (hu : ∀ i ∈ U, i < p/2) :
      ∑ i ∈ U, ∑ j ∈ Ico 1 p, (-1 : ℤ)^((2*i+1)*j/p) =
        2 * (blockSum U A + blockSum U B) := by
    unfold blockSum
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [reflect p hp ho i (hu i hi)]
    unfold A B
    rw [sum_range_add_sum_Ico _ (show 96 ≤ p/2 by omega)]
  have head := first_rows_lower p hlarge
  change (31/10 : ℚ)*p < ((∑ i ∈ A, ∑ j ∈ Ico 1 p,
    (-1 : ℤ)^((2*i+1)*j/p) : ℤ) : ℚ) at head
  rw [decomp A (fun i hi => by have := mem_range.mp hi; omega)] at head
  have headZ : 31 * (p : ℤ) < 20 * (blockSum A A + blockSum A B) := by
    push_cast at head
    exact_mod_cast (show (31:ℚ)*p < 20*((blockSum A A : ℚ) + blockSum A B) by linarith)
  have corner : blockSum A A ≤ 9216 := by
    calc
      _ ≤ ∑ _i ∈ A, ∑ _j ∈ A, (1 : ℤ) := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        unfold entry
        rcases neg_one_pow_eq_or ℤ ((2*i+1)*(2*j+1)/p) with h | h <;> omega
      _ = 9216 := by simp [A]
  have sym : blockSum B A = blockSum A B := by
    unfold blockSum
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      unfold entry
      rw [mul_comm (2*j+1)]
  have square : blockSum B B =
      (∑ i ∈ B, ∑ j ∈ B.erase i, entry p i j) + ∑ i ∈ B, (-1 : ℤ)^((2*i+1)^2/p) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [sq]
    exact (sum_erase_add _ (entry p i) hi).symm
  rw [decomp B (fun i hi => (mem_Ico.mp hi).2), sym, square]
  have hd := diag p hp hlarge
  have he := off p hp hlarge
  unfold B at headZ
  unfold B entry
  omega

end OMA.R_Arxiv_2501_03234_conjecture_4_3_R2_H2_R1
