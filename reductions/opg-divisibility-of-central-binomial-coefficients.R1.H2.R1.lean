import OMAReductions.R_opg_divisibility_of_central_binomial_coefficients_R1
import Mathlib

/-!
# Four simultaneous digit constraints on geometric shells

Group the ternary and quinary constraints into a single set A on
[N, 1024 N). The other sets B and C use all admissible integers
below 1024 N in bases seven and eleven. Two frequencies enforce
equality of the representatives, with no modular wraparound.

At modulus 1024^k the latter sets have at most 256^k and 216^k
elements. Thus even a bound of 16^k for A leaves exponential slack
in the origin term. A one-sided estimate at the other frequencies
would then force the integral intersection count to vanish.
-/

namespace OMA.R_opg_divisibility_of_central_binomial_coefficients_R1_H2_R1

open Finset

private lemma digit_upper (b a : ℕ) (hb : 1 < b) (ha : 0 < a) (m N : ℕ)
    (hN : N ≤ b ^ m) :
    ((range N).filter fun x => ∀ d ∈ Nat.digits b x, d < a).card ≤ a ^ m := by
  induction m generalizing N with
  | zero =>
    rw [pow_zero] at hN ⊢
    exact (card_filter_le _ _).trans (by rwa [card_range])
  | succ m ih =>
    let S := (range (b ^ m)).filter fun x => ∀ d ∈ Nat.digits b x, d < a
    rw [pow_succ] at hN ⊢
    calc
      _ ≤ (S ×ˢ range a).card := by
        apply card_le_card_of_injOn (fun x : ℕ => (x / b, x % b))
        · intro x hx
          obtain ⟨hx,hd⟩ := mem_filter.mp hx
          have hq : x / b < b ^ m :=
            (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr ((mem_range.mp hx).trans_le hN)
          refine mem_product.mpr ?_
          rcases Nat.eq_zero_or_pos x with rfl | hp
          · simp [S, ha, show 0 < b^m by positivity]
          rw [Nat.digits_def' hb hp, List.forall_mem_cons] at hd
          exact ⟨mem_filter.mpr ⟨mem_range.mpr hq,hd.2⟩, mem_range.mpr hd.1⟩
        · intro x _ y _ he
          obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
          exact (Nat.div_add_mod x b).symm.trans (by rw [h₁,h₂,Nat.div_add_mod])
      _ = S.card * a := by rw [card_product, card_range]
      _ ≤ _ := Nat.mul_le_mul_right a (ih _ le_rfl)

private lemma detector {N : ℕ} [NeZero N] (A : Finset ℕ) (ha : A ⊆ range N)
    (z : ℕ) (hz : z < N) :
    (∑ r : ZMod N, (∑ x ∈ A, ZMod.stdAddChar ((x : ZMod N) * r)) *
      ZMod.stdAddChar (-(z : ZMod N) * r)) = if z ∈ A then (N : ℂ) else 0 := by
  simp_rw [sum_mul, ← AddChar.map_add_eq_mul, ← add_mul, ← sub_eq_add_neg]
  rw [sum_comm]
  suffices h : ∀ x ∈ A, (∑ r : ZMod N, ZMod.stdAddChar (((x : ZMod N) - (z : ZMod N)) * r)) =
      if z = x then (N : ℂ) else 0 by
    rw [sum_congr rfl h, sum_ite_eq]
  intro x hx
  split
  · subst x
    simp [ZMod.card]
  · next hne =>
      have hn : (x : ZMod N) - (z : ZMod N) ≠ 0 := by
        intro he
        have hv := congrArg ZMod.val (sub_eq_zero.mp he)
        rw [ZMod.val_natCast_of_lt (mem_range.mp (ha hx)), ZMod.val_natCast_of_lt hz] at hv
        exact hne hv.symm
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hn)

private lemma diagonal {N : ℕ} [NeZero N] (A B C : Finset ℕ)
    (ha : A ⊆ range N) (hb : B ⊆ range N) (hc : C ⊆ range N) :
    let F := fun (S : Finset ℕ) (r : ZMod N) => ∑ x ∈ S, ZMod.stdAddChar ((x : ZMod N) * r)
    (∑ p : ZMod N × ZMod N, (F A p.1 * F B p.2 * F C (-(p.1+p.2))).re) =
      (N : ℝ)^2 * ((C ∩ A ∩ B).card : ℝ) := by
  intro F
  rw [← Complex.re_sum]
  have he : (∑ p : ZMod N × ZMod N, F A p.1 * F B p.2 * F C (-(p.1+p.2))) =
      (N : ℂ)^2 * ((C ∩ A ∩ B).card : ℂ) := by
    simp only [show ∀ t, F C t = ∑ z ∈ C, ZMod.stdAddChar ((z : ZMod N) * t) from fun _ => rfl,
      mul_sum]
    rw [sum_comm]
    have step (z : ℕ) (hz : z ∈ C) :
        (∑ p : ZMod N × ZMod N, F A p.1 * F B p.2 *
          ZMod.stdAddChar ((z : ZMod N) * -(p.1 + p.2))) =
          if z ∈ A then (if z ∈ B then (N : ℂ)^2 else 0) else 0 := by
      have hv := mem_range.mp (hc hz)
      rw [← univ_product_univ, sum_product]
      calc
        _ = (∑ r : ZMod N, F A r * ZMod.stdAddChar (-(z : ZMod N)*r)) *
            (∑ s : ZMod N, F B s * ZMod.stdAddChar (-(z : ZMod N)*s)) := by
              rw [sum_mul_sum]
              apply sum_congr rfl
              intro r _
              apply sum_congr rfl
              intro s _
              dsimp only
              rw [show (z : ZMod N) * -(r+s) = -↑z*r + -↑z*s by ring,
                AddChar.map_add_eq_mul]
              ring
        _ = _ := by
          unfold F
          rw [detector A ha z hv, detector B hb z hv]
          split_ifs <;> ring
    rw [sum_congr rfl step, sum_ite_mem, sum_ite_mem, sum_const, nsmul_eq_mul, mul_comm]
  rw [he]
  simp [sq]


private lemma origin_bound (m : ℕ) (hm : 5 ≤ m) :
    2 * (16^m * 4^(4*m) * 6^(3*m)) < (1024^m : ℕ)^2 := by
  rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow, ← pow_mul, mul_comm m, pow_mul]
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
    rw [pow_succ, pow_succ, ← mul_assoc]
    exact Nat.mul_lt_mul_of_lt_of_le ih (by norm_num) (by norm_num)

/-- A two-base counting bound with exponent 2/5. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ k ≥ L,
    let N := 1024 ^ (k+1)
    let A := (Ico (1024^k) N).filter fun x =>
      (∀ d ∈ Nat.digits 3 x, d ≤ 1) ∧ (∀ d ∈ Nat.digits 5 x, d ≤ 2)
    A.card ≤ 16^(k+1)

/-- Only the signed contribution off the origin needs an upper bound.
The loss allowed is half of one diagonal point. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ k ≥ L,
    let N := 1024 ^ (k+1)
    let A := (Ico (1024^k) N).filter fun x =>
      (∀ d ∈ Nat.digits 3 x, d ≤ 1) ∧ (∀ d ∈ Nat.digits 5 x, d ≤ 2)
    let B := (range N).filter fun x => ∀ d ∈ Nat.digits 7 x, d < 4
    let C := (range N).filter fun x => ∀ d ∈ Nat.digits 11 x, d < 6
    let F := fun (S : Finset ℕ) (r : ZMod N) => ∑ x ∈ S, ZMod.stdAddChar ((x : ZMod N) * r)
    (∑ p ∈ (univ : Finset (ZMod N × ZMod N)).erase 0,
      (F A p.1 * F B p.2 * F C (-(p.1+p.2))).re) ≤ (N : ℝ)^2 / 2

theorem main : H1 → H2 → OMA.R_opg_divisibility_of_central_binomial_coefficients_R1.H2 := by
  rintro ⟨L, hp⟩ ⟨J, ht⟩
  apply (Set.finite_Iio (1024 ^ (L+J+5) : ℕ)).subset
  rintro n ⟨hn,h3,h5,h7,h11⟩
  change n < 1024 ^ (L+J+5)
  by_contra! hlarge
  let k := Nat.log 1024 n
  have hk : L+J+5 ≤ k := Nat.le_log_of_pow_le (by decide) hlarge
  let N := 1024 ^ (k+1)
  let A := (Ico (1024^k) N).filter fun x =>
    (∀ d ∈ Nat.digits 3 x, d ≤ 1) ∧ (∀ d ∈ Nat.digits 5 x, d ≤ 2)
  let B := (range N).filter fun x => ∀ d ∈ Nat.digits 7 x, d < 4
  let C := (range N).filter fun x => ∀ d ∈ Nat.digits 11 x, d < 6
  let F := fun (S : Finset ℕ) (r : ZMod N) => ∑ x ∈ S, ZMod.stdAddChar ((x : ZMod N) * r)
  let T := fun p : ZMod N × ZMod N => (F A p.1 * F B p.2 * F C (-(p.1+p.2))).re
  have htop : n < N := Nat.lt_pow_succ_log_self (by decide) n
  have hmem : n ∈ C ∩ A ∩ B := by
    have ha : n ∈ A := mem_filter.mpr
      ⟨mem_Ico.mpr ⟨Nat.pow_log_le_self 1024 hn.ne', htop⟩, h3, h5⟩
    have hb : n ∈ B := mem_filter.mpr
      ⟨mem_range.mpr htop, fun d hd => Nat.lt_succ_of_le (h7 d hd)⟩
    have hc : n ∈ C := mem_filter.mpr
      ⟨mem_range.mpr htop, fun d hd => Nat.lt_succ_of_le (h11 d hd)⟩
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨hc,ha⟩,hb⟩
  have ha : A.card ≤ 16^(k+1) := hp k (by omega)
  have hb : B.card ≤ 4^(4*(k+1)) := digit_upper 7 4 (by decide) (by decide) _ _ (by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by decide : 1024 ≤ 7^4) _)
  have hc : C.card ≤ 6^(3*(k+1)) := digit_upper 11 6 (by decide) (by decide) _ _ (by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by decide : 1024 ≤ 11^3) _)
  have hsmall : 2 * (A.card * B.card * C.card) < N^2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc))
      (origin_bound (k+1) (by omega))
  have hz : 2 * T 0 < (N : ℝ)^2 := by
    have he : T 0 = (A.card : ℝ) * B.card * C.card := by simp [T, F]
    rw [he]
    exact_mod_cast hsmall
  have htail : (∑ p ∈ univ.erase 0, T p) ≤ (N : ℝ)^2 / 2 := ht k (by omega)
  have hsub : A ⊆ range N := fun _ h =>
    mem_range.mpr (mem_Ico.mp (mem_filter.mp h).1).2
  have hd : ∑ p, T p = (N : ℝ)^2 * ((C ∩ A ∩ B).card : ℝ) :=
    diagonal A B C hsub (filter_subset _ _) (filter_subset _ _)
  rw [← sum_erase_add _ _ (mem_univ 0)] at hd
  have hone : (1 : ℝ) ≤ ((C ∩ A ∩ B).card : ℝ) := by
    exact_mod_cast (show 1 ≤ (C ∩ A ∩ B).card from card_pos.mpr ⟨n,hmem⟩)
  have hmin := mul_le_mul_of_nonneg_left hone (sq_nonneg (N : ℝ))
  linarith only [hd, hmin, hz, htail]

end OMA.R_opg_divisibility_of_central_binomial_coefficients_R1_H2_R1
