import OMAReductions.R_opg_divisibility_of_central_binomial_coefficients_R1

/-!
# A frequency decomposition for the three digit restrictions

Use blocks of 25 ternary, 17 quinary and 14 septenary digits. All three
blocks fit in the same cyclic group, and the number of triples of words
exceeds the square of the group order by a factor growing geometrically.
Split the two-frequency sum along the axis where the septenary frequency
vanishes. Each estimate below concerns products of short geometric sums.
Only lower bounds on their real parts after summation are needed.
-/

namespace OMA.R_opg_divisibility_of_central_binomial_coefficients_R1_H1_R1

open Finset

variable {M : ℕ} [NeZero M]

/-- One factor for each place, starting with the units digit. -/
private noncomputable def wave (b r k : ℕ) (t : ZMod M) : ℂ :=
  ∏ i ∈ range k, ∑ d ∈ range r, ZMod.stdAddChar (t * (b : ZMod M) ^ i * (d : ZMod M))

private theorem wave_step (b r k : ℕ) (t : ZMod M) :
    wave b r (k + 1) t =
      (∑ d ∈ range r, ZMod.stdAddChar (t * (d : ZMod M))) * wave b r k (t * (b : ZMod M)) := by
  unfold wave
  rw [prod_range_succ', mul_comm]
  simp only [pow_zero, mul_one, pow_succ', mul_assoc]

private def words (b r : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => (range r ×ˢ words b r k).image fun p => b * p.2 + p.1

private theorem word_spec {b r : ℕ} (hb : 1 < b) (hr : r ≤ b) (k : ℕ)
    {x : ℕ} (hx : x ∈ words b r k) :
    x < b ^ k ∧ ∀ d ∈ Nat.digits b x, d < r := by
  induction k generalizing x with
  | zero =>
    simp [words] at hx
    simp [hx]
  | succ k ih =>
    rw [words] at hx
    obtain ⟨⟨a,y⟩, hm, rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hy⟩ := mem_product.mp hm
    have ha' : a < r := mem_range.mp ha
    have hab := ha'.trans_le hr
    obtain ⟨hlt,hd⟩ := ih hy
    change b * y + a < b ^ (k + 1) ∧ ∀ d ∈ Nat.digits b (b * y + a), d < r
    constructor
    · rw [pow_succ']
      exact lt_of_lt_of_le (Nat.add_lt_add_left hab (b * y))
        (by simpa [Nat.mul_succ] using Nat.mul_le_mul_left b (Nat.succ_le_of_lt hlt))
    · by_cases hz : b * y + a = 0
      · simp [hz]
      rw [Nat.digits_def' hb (Nat.pos_of_ne_zero hz), Nat.mul_add_mod,
        Nat.mod_eq_of_lt hab, Nat.mul_add_div (by omega : 0 < b),
        Nat.div_eq_of_lt hab, add_zero]
      exact List.forall_mem_cons.mpr ⟨ha',hd⟩

private noncomputable def spec (A : Finset ℕ) (t : ZMod M) : ℂ :=
  ∑ x ∈ A, ZMod.stdAddChar (t * (x : ZMod M))

private theorem wave_spec {b r : ℕ} (hb : 1 < b) (hr : r ≤ b)
    (k : ℕ) (t : ZMod M) : wave b r k t = spec (words b r k) t := by
  induction k generalizing t with
  | zero => simp [wave, spec, words, AddChar.map_zero_eq_one]
  | succ k ih =>
    have hinj : Set.InjOn (fun p : ℕ × ℕ => b * p.2 + p.1)
        ↑(range r ×ˢ words b r k) := by
      intro p hp q hq he
      have hp' := (mem_range.mp (mem_product.mp hp).1).trans_le hr
      have hq' := (mem_range.mp (mem_product.mp hq).1).trans_le hr
      change b * p.2 + p.1 = b * q.2 + q.1 at he
      have h := congrArg (· % b) he
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hp', Nat.mod_eq_of_lt hq'] at h
      exact Prod.ext h (Nat.eq_of_mul_eq_mul_left (by omega : 0 < b)
        (Nat.add_right_cancel (h ▸ he)))
    rw [wave_step, ih, words]
    unfold spec
    rw [sum_image hinj, sum_product, sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun y _ => ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring

private theorem spec_zero (A : Finset ℕ) : spec A (0 : ZMod M) = A.card := by
  simp [spec, AddChar.map_zero_eq_one]

private theorem wave_zero (b r k : ℕ) : wave b r k (0 : ZMod M) = (r : ℂ) ^ k := by
  induction k with
  | zero => simp [wave]
  | succ k ih => simp [wave_step, AddChar.map_zero_eq_one, ih, pow_succ']

/-- Summing over the shared frequency imposes equality of the two words. -/
private theorem correlate (A B : Finset ℕ) (hA : ∀ x ∈ A, x < M) (hB : ∀ y ∈ B, y < M)
    (u : ZMod M) :
    ∑ t : ZMod M, spec A (t + u) * spec B (-t) = (M : ℂ) * spec (A ∩ B) u := by
  unfold spec
  simp_rw [sum_mul_sum]
  rw [sum_comm, ← sum_ite_mem, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  have key (y : ℕ) (hy : y ∈ B) :
      ∑ t : ZMod M, ZMod.stdAddChar ((t + u) * (x : ZMod M)) * ZMod.stdAddChar (-t * (y : ZMod M)) =
      if x = y then (M : ℂ) * ZMod.stdAddChar (u * (x : ZMod M)) else 0 := by
    have eq : (x : ZMod M) - (y : ZMod M) = 0 ↔ x = y := by
      rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff]
      exact ⟨fun h => h.eq_of_lt_of_lt (hA x hx) (hB y hy), fun h => h ▸ Nat.ModEq.refl _⟩
    simp_rw [← AddChar.map_add_eq_mul, show ∀ t : ZMod M,
      (t + u) * (x : ZMod M) + -t * (y : ZMod M) = t * ((x : ZMod M) - (y : ZMod M)) + u * (x : ZMod M) from fun t => by ring,
      AddChar.map_add_eq_mul]
    rw [← sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M), ZMod.card]
    by_cases h : x = y <;> simp [eq, h]
  rw [sum_congr rfl key, sum_ite_eq]
  split <;> simp

/-- The ternary and quinary frequencies sum to the imposed offset. -/
private noncomputable def pairWave (n : ℕ) (u t : ZMod ((3 ^ 25) ^ n)) : ℂ :=
  wave 3 2 (25 * n) (t + u) * wave 5 3 (17 * n) (-t)

/-- Sum in the first frequency with the second held fixed. -/
private noncomputable def sliceSum (n : ℕ) (u : ZMod ((3 ^ 25) ^ n)) : ℂ :=
  (∑ t, pairWave n u t) * wave 7 4 (14 * n) (-u)

private def common (n : ℕ) :=
  (words 3 2 (25 * n) ∩ words 5 3 (17 * n)) ∩ words 7 4 (14 * n)

private theorem total (n : ℕ) :
    ∑ u, sliceSum n u =
      (((3 ^ 25 : ℕ) ^ n : ℕ) : ℂ) ^ 2 * (common n).card := by
  let N := (3 ^ 25 : ℕ) ^ n
  let A := words 3 2 (25 * n)
  let B := words 5 3 (17 * n)
  let C := words 7 4 (14 * n)
  have ha : ∀ x ∈ A, x < N := by
    intro x hx
    simpa only [N, pow_mul] using
      (word_spec (b := 3) (r := 2) (by decide) (by decide) (25 * n) hx).1
  have hb : ∀ x ∈ B, x < N := by
    intro x hx
    have h := (word_spec (b := 5) (r := 3) (by decide) (by decide) (17 * n) hx).1
    rw [pow_mul] at h
    exact h.trans_le (Nat.pow_le_pow_left (by decide : 5 ^ 17 ≤ 3 ^ 25) n)
  have hc : ∀ x ∈ C, x < N := by
    intro x hx
    have h := (word_spec (b := 7) (r := 4) (by decide) (by decide) (14 * n) hx).1
    rw [pow_mul] at h
    exact h.trans_le (Nat.pow_le_pow_left (by decide : 7 ^ 14 ≤ 3 ^ 25) n)
  have hp (u : ZMod N) :
      ∑ t, pairWave n u t = (N : ℂ) * spec (A ∩ B) u := by
    unfold pairWave
    simp_rw [wave_spec (b := 3) (r := 2) (by decide) (by decide),
      wave_spec (b := 5) (r := 3) (by decide) (by decide)]
    exact correlate A B ha hb u
  have hi : ∀ x ∈ A ∩ B, x < N := fun x hx => ha x (mem_inter.mp hx).1
  have h := correlate (A ∩ B) C hi hc (0 : ZMod N)
  simp only [add_zero, spec_zero] at h
  unfold sliceSum
  simp_rw [hp, wave_spec (b := 7) (r := 4) (by decide) (by decide), mul_assoc]
  rw [← mul_sum, h, sq, mul_assoc]
  rfl

private theorem lower (n : ℕ)
    (h : -((2 : ℝ) ^ 25 * 3 ^ 17) ^ n ≤ 2 * (∑ t ∈ univ.erase 0, pairWave n 0 t).re)
    (g : -((2 : ℝ) ^ 25 * 3 ^ 17 * 4 ^ 14) ^ n ≤
      4 * (∑ u ∈ univ.erase 0, sliceSum n u).re) :
    ((2 : ℝ) ^ 25 * 3 ^ 17 * 4 ^ 14) ^ n ≤
      4 * ((3 ^ 25 : ℝ) ^ 2) ^ n * (common n).card := by
  have ht := total n
  rw [← add_sum_erase _ _ (mem_univ 0)] at ht
  have hz : sliceSum n 0 =
      (((2 : ℂ) ^ 25 * 3 ^ 17) ^ n + ∑ t ∈ univ.erase 0, pairWave n 0 t) *
        ((4 : ℂ) ^ 14) ^ n := by
    unfold sliceSum
    rw [← add_sum_erase _ _ (mem_univ 0)]
    simp only [pairWave, add_zero, neg_zero, wave_zero, pow_mul, mul_pow]
    norm_num
  rw [hz] at ht
  have hreal :
      (Complex.ofReal (((2 : ℝ) ^ 25 * 3 ^ 17) ^ n) + ∑ t ∈ univ.erase 0, pairWave n 0 t) *
        Complex.ofReal (((4 : ℝ) ^ 14) ^ n) + ∑ u ∈ univ.erase 0, sliceSum n u =
      Complex.ofReal ((((3 : ℝ) ^ 25) ^ n) ^ 2 * (common n).card) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_ofNat]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ht
  have ht' := congrArg Complex.re hreal
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at ht'
  rw [← pow_mul ((3 : ℝ) ^ 25) n 2, Nat.mul_comm n 2, pow_mul ((3 : ℝ) ^ 25) 2 n] at ht'
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ ((4 : ℝ) ^ 14) ^ n by positivity)
  rw [mul_pow _ (4 ^ 14 : ℝ)] at g ⊢
  linarith only [ht', hh, g]

/-- On arbitrarily large scales, the nonzero frequencies of the two-base
sum lose at most half the contribution at zero. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ n ≥ K,
    let W (b r k : ℕ) (t : ZMod ((3 ^ 25) ^ n)) :=
      ∏ i ∈ range k, ∑ d ∈ range r,
        ZMod.stdAddChar (t * (b : ZMod ((3 ^ 25) ^ n)) ^ i * (d : ZMod ((3 ^ 25) ^ n)));
    -((2 : ℝ) ^ 25 * 3 ^ 17) ^ n ≤
      2 * (∑ t ∈ univ.erase 0, W 3 2 (25 * n) t * W 5 3 (17 * n) (-t)).re

/-- Away from the axis, cancellation costs at most one quarter of the
three-base zero mode for all sufficiently large scales. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n ≥ K,
    let W (b r k : ℕ) (t : ZMod ((3 ^ 25) ^ n)) :=
      ∏ i ∈ range k, ∑ d ∈ range r,
        ZMod.stdAddChar (t * (b : ZMod ((3 ^ 25) ^ n)) ^ i * (d : ZMod ((3 ^ 25) ^ n)));
    -((2 : ℝ) ^ 25 * 3 ^ 17 * 4 ^ 14) ^ n ≤
      4 * (∑ u ∈ univ.erase 0,
        (∑ t, W 3 2 (25 * n) (t + u) * W 5 3 (17 * n) (-t)) * W 7 4 (14 * n) (-u)).re

theorem main : H1 → H2 → OMA.R_opg_divisibility_of_central_binomial_coefficients_R1.H1 := by
  rintro h1 ⟨K,h2⟩ hfin
  obtain ⟨B,hB⟩ := hfin.bddAbove
  let R : ℝ := (2 ^ 25 * 3 ^ 17 * 4 ^ 14) / ((3 ^ 25) ^ 2)
  have hR : 1 < R := by unfold R; norm_num
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (4 * ((B : ℝ) + 1)) hR
  obtain ⟨n, hn, ha⟩ := h1 (max K m)
  have hl := lower n (by simpa only [pairWave, add_zero, wave] using ha)
    (h2 n (le_trans (le_max_left _ _) hn))
  have hu : (common n).card ≤ B + 1 := by
    rw [← card_range (B + 1)]
    apply card_le_card
    intro x hx
    obtain ⟨hab, hc⟩ := mem_inter.mp hx
    obtain ⟨ha', hb⟩ := mem_inter.mp hab
    rw [mem_range, Nat.lt_succ_iff]
    by_cases hz : x = 0
    · simp [hz]
    have da := (word_spec (b := 3) (r := 2) (by decide) (by decide) (25 * n) ha').2
    have db := (word_spec (b := 5) (r := 3) (by decide) (by decide) (17 * n) hb).2
    have dc := (word_spec (b := 7) (r := 4) (by decide) (by decide) (14 * n) hc).2
    exact hB (a := x) ⟨Nat.pos_of_ne_zero hz, fun d hd => Nat.le_of_lt_succ (da d hd),
      fun d hd => Nat.le_of_lt_succ (db d hd), fun d hd => Nat.le_of_lt_succ (dc d hd)⟩
  have hh := hm.trans_le (pow_le_pow_right₀ hR.le (le_trans (le_max_right _ _) hn))
  unfold R at hh
  rw [div_pow, lt_div_iff₀ (by positivity)] at hh
  have hc : ((common n).card : ℝ) ≤ B + 1 := by exact_mod_cast hu
  exact hh.not_ge (hl.trans (by
    rw [mul_right_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

end OMA.R_opg_divisibility_of_central_binomial_coefficients_R1_H1_R1
