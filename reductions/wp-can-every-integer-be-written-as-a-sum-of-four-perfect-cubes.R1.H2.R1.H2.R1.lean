import OMAReductions.R_wp_can_every_integer_be_written_as_a_sum_of_four_perfect_cubes_R1_H2_R1
import Mathlib

/-!
# A discrete circle method for the odd cubefree branch

Use X = 3^r centered consecutive integers and sample at modulus 81 X^3.
The map f(u) = 3u^3 + 3u^2 + u permutes every residue ring modulo X.
Thus the entire subgroup of frequencies of order dividing X contributes
exactly X^4, independently of the target. On the complement separate
small-denominator arcs from the rest. The two outstanding estimates are
one-sided and pointwise in the target, with no uniformity in its size.
-/

namespace OMA.R_wp_can_every_integer_be_written_as_a_sum_of_four_perfect_cubes_R1_H2_R1_H2_R1

open Finset Filter
open scoped Classical

/-- The contribution near small denominators preserves a positive fraction
of the complete contribution when added to it. -/
def H1 : Prop :=
  let width (r : ℕ) : ℕ := 3 ^ r
  let modulus (r : ℕ) : ℕ := 81 * width r ^ 3
  let f (u : ℤ) : ℤ := 3 * u ^ 3 + 3 * u ^ 2 + u
  let center (r : ℕ) (i : ZMod (width r)) : ℤ :=
    (i.val : ℤ) - (width r / 2 : ℕ)
  let wave (r : ℕ) (k : ZMod (modulus r)) : ℂ :=
    ∑ i : ZMod (width r), ZMod.stdAddChar (k * (f (center r i) : ZMod (modulus r)))
  let term (q : ℤ) (r : ℕ) (k : ZMod (modulus r)) : ℂ :=
    wave r k ^ 4 * ZMod.stdAddChar (k * (↑(-(2 * q + 1)) : ZMod (modulus r)))
  let active (r : ℕ) : Finset (ZMod (modulus r)) :=
    univ.filter fun k => k * (width r : ZMod (modulus r)) ≠ 0
  let near (r : ℕ) (k : ZMod (modulus r)) : Prop :=
    ∃ b ∈ Icc 1 (r ^ 2), ∃ a ∈ range (b + 1),
      k.val * b ≤ a * modulus r + r ^ 2 ∧ a * modulus r ≤ k.val * b + r ^ 2
  ∀ q : ℤ, (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 3 ∣ 18 * q + 13) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℕ in atTop,
      (c - 1) * (width r : ℝ) ^ 4 ≤
        (∑ k ∈ (active r).filter (near r), term q r k).re

/-- The negative part of the signed minor arc sum is little-oh of X^4. -/
def H2 : Prop :=
  let width (r : ℕ) : ℕ := 3 ^ r
  let modulus (r : ℕ) : ℕ := 81 * width r ^ 3
  let f (u : ℤ) : ℤ := 3 * u ^ 3 + 3 * u ^ 2 + u
  let center (r : ℕ) (i : ZMod (width r)) : ℤ :=
    (i.val : ℤ) - (width r / 2 : ℕ)
  let wave (r : ℕ) (k : ZMod (modulus r)) : ℂ :=
    ∑ i : ZMod (width r), ZMod.stdAddChar (k * (f (center r i) : ZMod (modulus r)))
  let term (q : ℤ) (r : ℕ) (k : ZMod (modulus r)) : ℂ :=
    wave r k ^ 4 * ZMod.stdAddChar (k * (↑(-(2 * q + 1)) : ZMod (modulus r)))
  let active (r : ℕ) : Finset (ZMod (modulus r)) :=
    univ.filter fun k => k * (width r : ZMod (modulus r)) ≠ 0
  let near (r : ℕ) (k : ZMod (modulus r)) : Prop :=
    ∃ b ∈ Icc 1 (r ^ 2), ∃ a ∈ range (b + 1),
      k.val * b ≤ a * modulus r + r ^ 2 ∧ a * modulus r ≤ k.val * b + r ^ 2
  ∀ q : ℤ, (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 3 ∣ 18 * q + 13) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop,
      -(ε * (width r : ℝ) ^ 4) ≤
        (∑ k ∈ (active r).filter (fun k => ¬ near r k), term q r k).re

theorem main : H1 → H2 →
    OMA.R_wp_can_every_integer_be_written_as_a_sum_of_four_perfect_cubes_R1_H2_R1.H2 := by
  intro major minor
  let width (r : ℕ) : ℕ := 3 ^ r
  let modulus (r : ℕ) : ℕ := 81 * width r ^ 3
  let f (u : ℤ) : ℤ := 3 * u ^ 3 + 3 * u ^ 2 + u
  let center (r : ℕ) (i : ZMod (width r)) : ℤ :=
    (i.val : ℤ) - (width r / 2 : ℕ)
  let wave (r : ℕ) (k : ZMod (modulus r)) : ℂ :=
    ∑ i : ZMod (width r), ZMod.stdAddChar (k * (f (center r i) : ZMod (modulus r)))
  let term (q : ℤ) (r : ℕ) (k : ZMod (modulus r)) : ℂ :=
    wave r k ^ 4 * ZMod.stdAddChar (k * (↑(-(2 * q + 1)) : ZMod (modulus r)))
  let active (r : ℕ) : Finset (ZMod (modulus r)) :=
    univ.filter fun k => k * (width r : ZMod (modulus r)) ≠ 0
  let near (r : ℕ) (k : ZMod (modulus r)) : Prop :=
    ∃ b ∈ Icc 1 (r ^ 2), ∃ a ∈ range (b + 1),
      k.val * b ≤ a * modulus r + r ^ 2 ∧ a * modulus r ≤ k.val * b + r ^ 2

  have permutes (r : ℕ) :
      Function.Bijective (fun i : ZMod (width r) => (f (center r i) : ZMod (width r))) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro i j hij
    let x := center r i
    let y := center r j
    let d := y ^ 2 + y * x + x ^ 2 + y + x
    have hc : IsCoprime (3 : ℤ) (3 * d + 1) := ⟨-d, 1, by ring⟩
    have hp : IsCoprime (width r : ℤ) (3 * d + 1) := by
      simpa only [width, Nat.cast_pow, Nat.cast_ofNat] using hc.pow_left (m := r)
    have hdiv : (width r : ℤ) ∣ (y - x) * (3 * d + 1) := by
      rw [show (y - x) * (3 * d + 1) = f y - f x by unfold f d; ring]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hij
    have hxy : (↑(center r i) : ZMod (width r)) = ↑(center r j) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (hp.dvd_of_dvd_mul_right hdiv)
    simpa [center, ZMod.natCast_zmod_val] using hxy

  have transfer {r : ℕ} {k : ZMod (modulus r)}
      (hk : k * (width r : ZMod (modulus r)) = 0) {x y : ℤ}
      (h : (x : ZMod (width r)) = ↑y) :
      k * (x : ZMod (modulus r)) = k * (y : ZMod (modulus r)) := by
    obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
    apply Eq.symm
    rw [← sub_eq_zero, ← mul_sub, ← Int.cast_sub, hz, Int.cast_mul, Int.cast_natCast,
      ← mul_assoc, hk, zero_mul]

  have complete_zero (r : ℕ) (k : ZMod (modulus r))
      (hk : k * (width r : ZMod (modulus r)) = 0) (hne : k ≠ 0) : wave r k = 0 := by
    let g (i : ZMod (width r)) := ZMod.stdAddChar (k * (i.val : ZMod (modulus r)))
    let e := Equiv.ofBijective _ (permutes r)
    have hw : wave r k = ∑ i, g i := by
      rw [← e.sum_comp g]
      refine sum_congr rfl fun i _ => ?_
      have h : (↑(f (center r i)) : ZMod (width r)) = ↑((e i).val : ℤ) := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        rfl
      rw [transfer hk h, Int.cast_natCast]
    have hs : ZMod.stdAddChar k * (∑ i, g i) = ∑ i, g i := by
      rw [Finset.mul_sum]
      refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (1 : ZMod (width r))) g)
      refine sum_congr rfl fun i _ => ?_
      have h : (↑(1 + (i.val : ℤ)) : ZMod (width r)) = ↑((i + 1).val : ℤ) := by
        simp [add_comm]
      have ht := transfer hk h
      rw [Int.cast_add, Int.cast_one, Int.cast_natCast, Int.cast_natCast, mul_add, mul_one] at ht
      unfold g
      rw [← AddChar.map_add_eq_mul, ht]
      rfl
    have hn : ZMod.stdAddChar k ≠ 1 := fun h =>
      hne (((ZMod.isPrimitive_stdAddChar _).zmod_char_eq_one_iff _ k).mp h)
    rw [hw]
    exact (mul_eq_zero.mp (show (ZMod.stdAddChar k - 1) * (∑ i, g i) = 0 by
      rw [sub_mul, one_mul, hs, sub_self])).resolve_left (sub_ne_zero.mpr hn)

  have decomposition (q : ℤ) (r : ℕ) :
      (∑ k, term q r k) = (width r : ℂ) ^ 4 +
        ((∑ k ∈ (active r).filter (near r), term q r k) +
         (∑ k ∈ (active r).filter (fun k => ¬ near r k), term q r k)) := by
    rw [sum_filter_add_sum_filter_not]
    have hc : (∑ k : ZMod (modulus r) with k * (width r : ZMod (modulus r)) = 0,
        term q r k) = (width r : ℂ) ^ 4 := by
      rw [sum_eq_single_of_mem 0 (by simp)]
      · simp [term, wave, ZMod.card]
      · intro k hk hne
        simp [term, complete_zero r k (mem_filter.mp hk).2 hne]
    rw [← hc]
    exact (sum_filter_add_sum_filter_not univ
      (fun k : ZMod (modulus r) => k * (width r : ZMod (modulus r)) = 0) (term q r)).symm

  have size_f (r : ℕ) (i : ZMod (width r)) :
      |f (center r i)| ≤ 7 * (width r : ℤ) ^ 3 := by
    have hx : 1 ≤ (width r : ℤ) := by
      exact_mod_cast (show 1 ≤ width r from Nat.one_le_iff_ne_zero.mpr (NeZero.ne _))
    have hi : |center r i| ≤ (width r : ℤ) := by
      have := i.val_lt
      unfold center
      rw [abs_le]
      omega
    have h2 : (width r : ℤ) ^ 2 ≤ (width r : ℤ) ^ 3 :=
      pow_le_pow_right₀ hx (by decide)
    have h1 : (width r : ℤ) ≤ (width r : ℤ) ^ 3 := by
      nlinarith
    unfold f
    refine le_trans (abs_add_le _ _) ?_
    refine le_trans (add_le_add_left (abs_add_le _ _) _) ?_
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (by decide : (0 : ℤ) < 3)]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hi 2
    have hcu := pow_le_pow_left₀ (abs_nonneg _) hi 3
    linarith

  have recover (q : ℤ) (r : ℕ) (hr : (2 * q + 1).natAbs ≤ r)
      (i j l m : ZMod (width r))
      (h : (↑(f (center r i) + f (center r j) + f (center r l) + f (center r m) +
          -(2 * q + 1)) : ZMod (modulus r)) = 0) :
      f (center r i) + f (center r j) + f (center r l) + f (center r m) = 2 * q + 1 := by
    have ht : |2 * q + 1| ≤ (width r : ℤ) ^ 3 := by
      have hlt : (2 * q + 1).natAbs < width r := hr.trans_lt (Nat.lt_pow_self (by decide))
      rw [← Int.natCast_natAbs]
      apply le_trans (Int.ofNat_le.mpr hlt.le)
      have hw : (1 : ℤ) ≤ width r := by omega
      nlinarith [pow_le_pow_right₀ hw (by decide : 2 ≤ 3)]
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    have hn : 0 < (width r : ℤ) ^ 3 := by unfold width; positivity
    have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
      rw [Int.natAbs_natCast]
      apply Int.ofNat_lt.mp
      rw [Int.natCast_natAbs]
      unfold modulus
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      rw [abs_lt]
      have hi := abs_le.mp (size_f r i)
      have hj := abs_le.mp (size_f r j)
      have hl := abs_le.mp (size_f r l)
      have hm := abs_le.mp (size_f r m)
      rw [abs_le] at ht
      constructor <;> linarith)
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact he)

  have extract (q : ℤ) (r : ℕ) (hr : (2 * q + 1).natAbs ≤ r)
      (hpos : 0 < (∑ k, term q r k).re) :
      ∃ u v w t : ℤ, f u + f v + f w + f t = 2 * q + 1 := by
    by_contra h
    apply (ne_of_gt hpos)
    suffices hz : (∑ k, term q r k) = 0 by rw [hz, Complex.zero_re]
    unfold term
    simp only [show ∀ z : ℂ, z ^ 4 = z * z * z * z by intro z; ring, wave,
      Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun l _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun m _ => ?_
    let d := f (center r i) + f (center r j) + f (center r l) + f (center r m) + -(2 * q + 1)
    have hd : (d : ZMod (modulus r)) ≠ 0 := fun he =>
      h ⟨_, _, _, _, recover q r hr i j l m he⟩
    calc
      _ = ∑ k : ZMod (modulus r), ZMod.stdAddChar (k * (d : ZMod (modulus r))) := by
        simp only [d, Int.cast_add, mul_add, AddChar.map_add_eq_mul]
        refine sum_congr rfl fun _ _ => ?_
        ac_rfl
      _ = 0 := by rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), if_neg hd, Nat.cast_zero]

  intro q hq
  obtain ⟨c, hc, hm⟩ := major q hq
  obtain ⟨r, ha, hb, hr⟩ :=
    (hm.and ((minor q hq (c / 2) (by positivity)).and
      (eventually_ge_atTop (2 * q + 1).natAbs))).exists
  have hp : 0 < (∑ k, term q r k).re := by
    rw [decomposition, Complex.add_re, Complex.add_re]
    have hw : 0 < (width r : ℝ) := by unfold width; positivity
    have hre : ((width r : ℂ) ^ 4).re = (width r : ℝ) ^ 4 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hre]
    nlinarith [mul_pos hc (pow_pos hw 4)]
  obtain ⟨u, v, w, t, he⟩ := extract q r hr hp
  refine ⟨u, v, w, t, ?_⟩
  unfold f at he
  linear_combination he

end OMA.R_wp_can_every_integer_be_written_as_a_sum_of_four_perfect_cubes_R1_H2_R1_H2_R1
