import OMAReductions.R_Arxiv_2501_03234_conjecture_4_3_R1
import Mathlib

/-!
Reflection cancels every even column. In the remaining columns, the first
two quotient bands contribute twice the count below p minus the count
below 2p. Only products above this second cutoff require signed estimates.
-/

namespace OMA.R_Arxiv_2501_03234_conjecture_4_3_R1_H2_R1

open Finset Arxiv.«2501.03234»

/-- A second difference of lattice counts under two hyperbolas. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 ≤ p →
    let D := fun b : ℕ => ∑ j ∈ (Ico 1 p).filter Odd,
      (((Ico 1 p).filter fun h => h*j < b).card : ℤ)
    3 * (p : ℤ) ≤ 4 * (2 * D p - D (2*p))

/-- Signed discrepancy beyond the first two bands, restricted to odd columns. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 ≤ p →
    9 * (p : ℤ) < 4 * ∑ j ∈ (Ico 1 p).filter Odd,
      ∑ h ∈ (Ico 1 p).filter (fun h => 2*p ≤ h*j), (-1 : ℤ)^(h*j/p)

lemma even_column {p j : ℕ} (hp : p.Prime) (hj : j ∈ Ico 1 p) (he : Even j) :
    (∑ h ∈ Ico 1 p, (-1 : ℤ)^(h*j/p)) = 0 := by
  have reflection : (∑ h ∈ Ico 1 p, (-1 : ℤ)^(h*j/p)) =
      ∑ h ∈ Ico 1 p, (-1 : ℤ)^((p-h)*j/p) := by
    rw [sum_Ico_reflect (fun h => (-1 : ℤ)^(h*j/p)) 1 (by omega)]
    congr 1
    ext h
    simp only [mem_Ico]
    omega
  have neg : (∑ h ∈ Ico 1 p, (-1 : ℤ)^((p-h)*j/p)) =
      -(∑ h ∈ Ico 1 p, (-1 : ℤ)^(h*j/p)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro h hh
    rw [mem_Ico] at hj hh
    have nd : ¬ p ∣ h*j := by
      intro d
      rcases hp.dvd_mul.mp d with d | d
      · have := Nat.le_of_dvd hh.1 d; omega
      · have := Nat.le_of_dvd hj.1 d; omega
    have pos : 0 < h*j%p := Nat.pos_of_ne_zero fun e => nd (Nat.dvd_of_mod_eq_zero e)
    have e := Nat.div_add_mod (h*j) p
    have lt := Nat.mod_lt (h*j) hp.pos
    have prod : (p-h)*j + h*j = p*j := by rw [← add_mul, Nat.sub_add_cancel hh.2.le]
    have hjq : h*j/p < j := by
      rw [Nat.div_lt_iff_lt_mul hp.pos, mul_comm j]
      exact Nat.mul_lt_mul_of_pos_right hh.2 hj.1
    have q : (p-h)*j/p = j - (h*j/p+1) := by
      apply Nat.div_eq_of_lt_le
      · rw [mul_comm _ p, Nat.mul_sub, Nat.mul_add, mul_one]
        omega
      · rw [show j-(h*j/p+1)+1 = j-h*j/p by omega, mul_comm _ p, Nat.mul_sub]
        omega
    obtain ⟨k,hk⟩ := he
    have eq : (p-h)*j/p + 2*(h*j/p+1) = h*j/p+1+2*k := by omega
    have sign := congrArg (fun n : ℕ => (-1 : ℤ)^n) eq
    simpa only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, pow_one, mul_neg] using sign
  omega

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_4_3_R1.H2 := by
  intro count tail p hp hl _
  let J := (Ico 1 p).filter Odd
  let D := fun b : ℕ => ∑ j ∈ J, (((Ico 1 p).filter fun h => h*j < b).card : ℤ)
  let T := ∑ j ∈ J, ∑ h ∈ (Ico 1 p).filter (fun h => 2*p ≤ h*j), (-1 : ℤ)^(h*j/p)
  have cols : S p = ∑ j ∈ J, ∑ h ∈ Ico 1 p, (-1 : ℤ)^(h*j/p) := by
    unfold S S' J
    rw [sum_comm, sum_filter]
    apply sum_congr rfl
    intro j hj
    simp only [← Nat.cast_mul, Nat.floor_div_eq_div, pow_add, ← mul_sum]
    split_ifs with odd
    · rw [← pow_add, Even.neg_one_pow (show Even (j+1) by obtain ⟨k,hk⟩ := odd; exact ⟨k+1, by omega⟩), one_mul]
    · rw [even_column hp hj (Nat.not_odd_iff_even.mp odd), mul_zero]
  have bands : S p = 2 * D p - D (2*p) + T := by
    rw [cols]
    unfold D T
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [← sum_boole, sum_filter, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro h _
    by_cases h₀ : h*j < p
    · simp [h₀, show h*j < 2*p by omega, show ¬ 2*p ≤ h*j by omega, Nat.div_eq_of_lt h₀]
    by_cases h₁ : h*j < 2*p
    · have e : h*j/p = 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      simp [h₀, h₁, show ¬ 2*p ≤ h*j by omega, e]
    simp [h₀, h₁, le_of_not_gt h₁]
  have lo : 3 * (p : ℤ) ≤ 4 * (2 * D p - D (2*p)) := count p hp hl
  have hi : 9 * (p : ℤ) < 4 * T := tail p hp hl
  omega

end OMA.R_Arxiv_2501_03234_conjecture_4_3_R1_H2_R1
