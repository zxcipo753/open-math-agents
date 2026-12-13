import OMAReductions.R_GaussCircleProblem_error_isBigO_R1
import Mathlib

/-!
# Vertical sections and sparse sampling for the circle discrepancy

For radii between t² and (t + 1)², sample squared radii at multiples of t.
The area of one intervening annulus is πt. Monotonicity thus avoids any
assumption on how the lattice points are distributed within an annulus.
The two estimates concern the smooth chord lengths and their rounding errors.
-/

namespace OMA.R_GaussCircleProblem_error_isBigO_R1_H2_R1

open Finset Filter
open scoped EuclideanGeometry Real
noncomputable section

private def strip (a : ℝ) : Finset ℤ := Icc (-⌊a⌋) ⌊a⌋

private lemma in_strip {x : ℤ} {a : ℝ} (ha : 0 ≤ a) :
    x ∈ strip a ↔ (x : ℝ) ^ 2 ≤ a ^ 2 := by
  rw [strip, mem_Icc, neg_le, Int.le_floor, Int.le_floor, Int.cast_neg,
    neg_le, ← abs_le, sq_le_sq, abs_of_nonneg ha]

private def column (r : ℝ) (x : ℤ) : Finset (ℤ × ℤ) :=
  (strip √(r ^ 2 - (x : ℝ) ^ 2)).image (fun y => (x, y))

private def disk (r : ℝ) : Finset (ℤ × ℤ) := (strip r).biUnion (column r)

private lemma mem_disk {r : ℝ} (hr : 0 ≤ r) (x y : ℤ) :
    (x, y) ∈ disk r ↔ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≤ r ^ 2 := by
  simp only [disk, mem_biUnion, column, mem_image, Prod.mk.injEq,
    exists_eq_right_right, in_strip hr, in_strip (Real.sqrt_nonneg _)]
  constructor
  · rintro ⟨hx, hy⟩
    rw [Real.sq_sqrt (sub_nonneg.mpr hx)] at hy
    linarith
  · intro h
    have hx : (x : ℝ) ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg (y : ℝ)]
    exact ⟨hx, by rw [Real.sq_sqrt (sub_nonneg.mpr hx)]; linarith⟩

private lemma count_eq {r : ℝ} (hr : 0 ≤ r) :
    GaussCircleProblem.N r = (disk r).card := by
  unfold GaussCircleProblem.N
  rw [← Set.ncard_coe_finset]
  congr 1
  ext ⟨x, y⟩
  simp [mem_disk hr, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
    Fin.sum_univ_two, Real.sqrt_le_iff, hr]

private lemma count_mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    GaussCircleProblem.N r ≤ GaussCircleProblem.N s := by
  rw [count_eq hr, count_eq (hr.trans hrs)]
  apply card_le_card
  rintro ⟨x, y⟩ h
  exact (mem_disk (hr.trans hrs) x y).mpr
    (((mem_disk hr x y).mp h).trans (pow_le_pow_left₀ hr hrs 2))

private lemma strip_size {a : ℝ} (ha : 0 ≤ a) :
    ((strip a).card : ℝ) = 2 * (⌊a⌋ : ℝ) + 1 := by
  have hf : 0 ≤ ⌊a⌋ := Int.floor_nonneg.mpr ha
  rw [strip, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  ring

private lemma count_columns {r : ℝ} (hr : 0 ≤ r) :
    (GaussCircleProblem.N r : ℝ) =
      ∑ x ∈ strip r, (2 * (⌊√(r ^ 2 - (x : ℝ) ^ 2)⌋ : ℝ) + 1) := by
  have hd : (↑(strip r) : Set ℤ).PairwiseDisjoint (column r) := by
    intro x _ y _ hxy
    apply disjoint_left.mpr
    intro z hx hy
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    obtain ⟨v, _, hv⟩ := mem_image.mp hy
    exact hxy (congrArg Prod.fst hv.symm)
  rw [count_eq hr, disk, card_biUnion hd, Nat.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [column, card_image_of_injective _ (fun u v h => congrArg Prod.snd h),
    strip_size (Real.sqrt_nonneg _)]

/-- The area obtained by sampling vertical chord lengths at integral abscissas. -/
private def chordSum (r : ℝ) : ℝ :=
  ∑ x ∈ Icc (-⌊r⌋) ⌊r⌋, 2 * √(r ^ 2 - (x : ℝ) ^ 2)

/-- Centered fractional parts, including the value -1/2 at integral heights. -/
private def sawSum (r : ℝ) : ℝ :=
  ∑ x ∈ Icc (-⌊r⌋) ⌊r⌋, (Int.fract √(r ^ 2 - (x : ℝ) ^ 2) - 1 / 2)

private lemma count_identity {r : ℝ} (hr : 0 ≤ r) :
    (GaussCircleProblem.N r : ℝ) = chordSum r - 2 * sawSum r := by
  rw [count_columns hr, chordSum, sawSum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Int.fract]
  ring

/-- Squared radii in one square-root scale, with room for the right endpoint. -/
private def mesh (t j : ℕ) : Prop :=
  (t : ℝ) ^ 4 ≤ (t : ℝ) * j ∧ (t : ℝ) * j ≤ ((t : ℝ) + 1) ^ 4 + t

private lemma bracket {r : ℝ} (hr : 0 ≤ r) {t : ℕ} (ht : 1 ≤ t)
    (hlo : (t : ℝ) ≤ √r) (hhi : √r < (t : ℝ) + 1) :
    ∃ j : ℕ, mesh t j ∧ mesh t (j + 1) ∧
      (t : ℝ) * j ≤ r ^ 2 ∧ r ^ 2 ≤ (t : ℝ) * ((j : ℝ) + 1) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  let j := ⌊r ^ 2 / (t : ℝ)⌋₊
  have hl : (t : ℝ) ^ 4 ≤ r ^ 2 := by
    calc
      _ ≤ (√r) ^ 4 := pow_le_pow_left₀ ht'.le hlo 4
      _ = r ^ 2 := by rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt hr]
  have hu : r ^ 2 ≤ ((t : ℝ) + 1) ^ 4 := by
    calc
      _ = (√r) ^ 4 := by rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt hr]
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hhi.le 4
  have hj : t ^ 3 ≤ j := by
    apply Nat.le_floor
    rw [le_div_iff₀ ht', Nat.cast_pow, ← pow_succ]
    exact hl
  have hm : (t : ℝ) ^ 4 ≤ (t : ℝ) * j := by
    rw [show 4 = 3 + 1 by decide, pow_succ']
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) ht'.le
  have ha : (t : ℝ) * j ≤ r ^ 2 := by
    rw [mul_comm, ← le_div_iff₀ ht']
    exact Nat.floor_le (by positivity)
  have hb : r ^ 2 ≤ (t : ℝ) * ((j : ℝ) + 1) := by
    rw [mul_comm, ← div_le_iff₀ ht']
    exact (Nat.lt_floor_add_one _).le
  refine ⟨j, ⟨hm, by linarith⟩, ?_, ha, hb⟩
  unfold mesh
  push_cast
  constructor <;> linarith

private lemma at_sample {t j : ℕ}
    (hc : |chordSum √((t : ℝ) * j) - π * ((t : ℝ) * j)| ≤ 20 * t)
    {B : ℝ} (hs : |sawSum √((t : ℝ) * j)| ≤ B) :
    |(GaussCircleProblem.N √((t : ℝ) * j) : ℝ) - π * ((t : ℝ) * j)| ≤
      20 * t + 2 * B := by
  rw [count_identity (Real.sqrt_nonneg _)]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hc
  obtain ⟨hsl, hsu⟩ := abs_le.mp hs
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma interpolate {r : ℝ} (hr : 0 ≤ r) {t : ℕ} (ht : 1 ≤ t)
    (hlo : (t : ℝ) ≤ √r) (hhi : √r < (t : ℝ) + 1)
    (hc : ∀ j : ℕ, mesh t j → |chordSum √((t : ℝ) * j) - π * ((t : ℝ) * j)| ≤ 20 * t)
    {B : ℝ} (hs : ∀ j : ℕ, mesh t j → |sawSum √((t : ℝ) * j)| ≤ B) :
    |GaussCircleProblem.E r| ≤ 24 * t + 2 * B := by
  obtain ⟨j, hm, hm', ha, hb⟩ := bracket hr ht hlo hhi
  have hl := (abs_le.mp (at_sample (hc j hm) (hs j hm))).1
  have hu := (abs_le.mp (at_sample (hc _ hm') (hs _ hm'))).2
  push_cast at hu
  have hleft : (GaussCircleProblem.N √((t : ℝ) * j) : ℝ) ≤ GaussCircleProblem.N r :=
    Nat.cast_le.mpr (count_mono (Real.sqrt_nonneg _) (Real.sqrt_le_iff.mpr ⟨hr, ha⟩))
  have hright : (GaussCircleProblem.N r : ℝ) ≤
      GaussCircleProblem.N √((t : ℝ) * ((j : ℝ) + 1)) :=
    Nat.cast_le.mpr (count_mono hr (Real.le_sqrt_of_sq_le hb))
  have he : π * t ≤ 4 * (t : ℝ) :=
    mul_le_mul_of_nonneg_right Real.pi_lt_four.le (by positivity)
  unfold GaussCircleProblem.E
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_left hb Real.pi_pos.le]
  · linarith [mul_le_mul_of_nonneg_left ha Real.pi_pos.le]

private lemma absorb {r u δ : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (h : u ≤ √r)
    (hd : 0 < δ) (hlarge : 6 ≤ u ^ δ) :
    24 * u + 2 * (u * u ^ δ) ≤ r ^ (1 / 2 + δ) := by
  have hsq : u ^ 2 ≤ r := by
    simpa only [Real.sq_sqrt hr.le] using pow_le_pow_left₀ hu h 2
  have hpow : (u ^ δ) ^ 2 ≤ r ^ δ := by
    calc
      _ = (u ^ 2) ^ δ := by rw [sq, ← Real.mul_rpow hu hu, sq]
      _ ≤ _ := Real.rpow_le_rpow (sq_nonneg _) hsq hd.le
  have hconst : 24 + 2 * u ^ δ ≤ (u ^ δ) ^ 2 := by
    nlinarith [sq_nonneg (u ^ δ - 6)]
  rw [Real.rpow_add hr, ← Real.sqrt_eq_rpow]
  calc
    _ = u * (24 + 2 * u ^ δ) := by ring
    _ ≤ u * r ^ δ := mul_le_mul_of_nonneg_left (hconst.trans hpow) hu
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

/-- Quadrature for the smooth chords, with a square-root endpoint error. -/
def H1 : Prop :=
  ∀ t j : ℕ, 1 ≤ t →
    ((t : ℝ) ^ 4 ≤ (t : ℝ) * j ∧ (t : ℝ) * j ≤ ((t : ℝ) + 1) ^ 4 + t) →
    let r := √((t : ℝ) * j)
    |(∑ x ∈ Icc (-⌊r⌋) ⌊r⌋, 2 * √(r ^ 2 - (x : ℝ) ^ 2)) - π * ((t : ℝ) * j)| ≤ 20 * t

/-- Cancellation of the centered rounding errors on the sparse mesh. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∀ j : ℕ,
    ((t : ℝ) ^ 4 ≤ (t : ℝ) * j ∧ (t : ℝ) * j ≤ ((t : ℝ) + 1) ^ 4 + t) →
    let r := √((t : ℝ) * j)
    |∑ x ∈ Icc (-⌊r⌋) ⌊r⌋, (Int.fract √(r ^ 2 - (x : ℝ) ^ 2) - 1 / 2)| ≤
      (t : ℝ) * (t : ℝ) ^ ε

theorem main : H1 → H2 → OMA.R_GaussCircleProblem_error_isBigO_R1.H2 := by
  intro h₁ h₂ k
  let δ : ℝ := 1 / ((k : ℝ) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨T, hT⟩ := h₂ δ hd
  obtain ⟨A, hA⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hd).eventually
    (eventually_ge_atTop (6 : ℝ)))
  obtain ⟨m, hm⟩ := exists_nat_gt A
  let L := max 1 (max m T)
  refine ⟨(L : ℝ) ^ 2, fun r hr => ?_⟩
  let t := ⌊√r⌋₊
  have ht : L ≤ t := Nat.le_floor (Real.le_sqrt_of_sq_le hr)
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : max m T ≤ t := le_trans (le_max_right _ _) ht
  have htT : T ≤ t := le_trans (le_max_right _ _) ht2
  have hr0 : 0 < r := by
    have hL : 0 < L := le_max_left 1 (max m T)
    exact lt_of_lt_of_le (by positivity) hr
  have hlo : (t : ℝ) ≤ √r := Nat.floor_le (Real.sqrt_nonneg _)
  have hhi : √r < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hp : 6 ≤ (t : ℝ) ^ δ :=
    hA t (hm.le.trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) ht2)))
  exact (interpolate hr0.le ht1 hlo hhi (fun j => h₁ t j ht1) (hT t htT)).trans
    (absorb hr0 (by positivity) hlo hd hp)

end
end OMA.R_GaussCircleProblem_error_isBigO_R1_H2_R1
