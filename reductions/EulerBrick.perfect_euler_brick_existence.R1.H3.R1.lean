import OMAReductions.R_EulerBrick_perfect_euler_brick_existence_R1
import Mathlib

/-!
# A collision search for rational cuboid parameters

At height c, attach to each i below c the two sets of primes of odd
valuation in c²-i² and c²+i². Within each bucket of equal pairs of sets,
test distinct indices a,b for 2(a²+b²) square.

The change of variables uses the sum of two face diagonals. For edges
1,x,y put z = √(x²+y²) + √(1+y²) and take (a,b,c) proportional to
(x+1, |x-1|, z). The inverse construction makes two face squares
automatic. The difference product gives the last edge and the sum
product gives the space diagonal. The converse below shows that,
given the elementary valuation criterion H1, the search H2 is exact.
-/

namespace OMA.R_EulerBrick_perfect_euler_brick_existence_R1_H3_R1

private lemma parameter {x : ℚ} (hx : 0 < x) (h : IsSquare (x^2 + 1)) :
    ∃ t : ℚ, 1 < t ∧ (t^2 - 1) / (2*t) = x := by
  obtain ⟨u, hu⟩ := IsSquare.exists_sq _ h
  have he : |u| ^ 2 = x^2 + 1 := by rw [sq_abs, hu]
  have ht : 1 < x + |u| := by nlinarith [abs_nonneg u]
  refine ⟨x + |u|, ht, (div_eq_iff (by positivity)).mpr ?_⟩
  linarith only [he]

private lemma reconstruct {a b c : ℚ} (hb : 0 ≤ b) (ha : b < a) (hc : a < c)
    (hx : IsSquare (2 * (a^2 + b^2)))
    (hm : IsSquare ((c^2 - a^2) * (c^2 - b^2)))
    (hp : IsSquare ((c^2 + a^2) * (c^2 + b^2))) :
    OMA.R_EulerBrick_perfect_euler_brick_existence_R1.H3 := by
  have ha0 : 0 < a := hb.trans_lt ha
  have hc0 : 0 < c := ha0.trans hc
  have hd : 0 < a - b := sub_pos.mpr ha
  let x := (a+b)/(a-b)
  have hxs : IsSquare (x^2 + 1) := by
    rw [show x^2 + 1 = 2 * (a^2 + b^2) / (a-b)^2 by
      dsimp [x]; field_simp; ring]
    exact hx.div (IsSquare.sq _)
  obtain ⟨t, ht, et⟩ := parameter (show 0 < x by unfold x; positivity) hxs
  obtain ⟨w, hw⟩ := IsSquare.exists_sq _ hm
  have hw0 : 0 < w^2 := by
    rw [← hw]
    exact mul_pos (by nlinarith) (by nlinarith)
  let y := |w| / (c*(a-b))
  have hy : 0 < y := div_pos (abs_pos.mpr (by intro h; simp [h] at hw0)) (by positivity)
  have ey : y^2 = ((c^2 - a^2) * (c^2 - b^2)) / (c*(a-b))^2 := by
    rw [div_pow, sq_abs, ← hw]
  have hys : IsSquare (y^2 + 1) := by
    rw [ey, show (c^2-a^2)*(c^2-b^2)/(c*(a-b))^2 + 1 =
      ((c^2-a*b)/(c*(a-b)))^2 by field_simp; ring]
    exact IsSquare.sq _
  obtain ⟨s, hs, es⟩ := parameter hy hys
  refine ⟨t, s, ht, hs, ?_, ?_⟩
  · rw [et, es, ey]
    convert IsSquare.sq ((c^2+a*b)/(c*(a-b))) using 1 <;> try rfl
    unfold x
    field_simp
    ring
  · rw [et, es, ey]
    convert hp.div (IsSquare.sq (c*(a-b))) using 1 <;> try rfl
    unfold x
    field_simp
    ring

private lemma clearThree (x y z : ℚ) :
    ∃ (a b c : ℕ) (d : ℚ), 0 < d ∧
      (a : ℚ) = d * |x| ∧ (b : ℚ) = d * |y| ∧ (c : ℚ) = d * |z| := by
  have key (q : ℚ) : (q.num.natAbs : ℚ) = q.den * |q| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, ← Rat.den_mul_eq_num, abs_mul,
      abs_of_pos (show (0 : ℚ) < q.den by exact_mod_cast q.den_pos)]
  refine ⟨x.num.natAbs * y.den * z.den, x.den * y.num.natAbs * z.den,
    x.den * y.den * z.num.natAbs, (x.den : ℚ) * y.den * z.den, ?_, ?_, ?_, ?_⟩
  · have := x.den_pos
    have := y.den_pos
    have := z.den_pos
    positivity
  all_goals
    simp only [Nat.cast_mul, key]
    ring

private lemma leg {t : ℚ} (ht : 1 < t) :
    0 < (t^2 - 1)/(2*t) ∧ IsSquare (((t^2 - 1)/(2*t))^2 + 1) := by
  have h : 0 < t := by linarith
  refine ⟨div_pos (by nlinarith) (by positivity), (t^2 + 1)/(2*t), ?_⟩
  field_simp
  ring

private lemma products {x y r s : ℚ} (hr : r^2 = x^2+y^2) (hs : s^2 = y^2+1)
    (d : ℚ) :
    IsSquare (((d*(r+s))^2 - (d*(x+1))^2) * ((d*(r+s))^2 - (d*|x-1|)^2)) ∧
    ((d*(r+s))^2 + (d*(x+1))^2) * ((d*(r+s))^2 + (d*|x-1|)^2) =
      (2*d^2*(r+s))^2 * (x^2+y^2+1) := by
  have hdiff : (r+s)^2 * (r-s)^2 = (x^2-1)^2 := by
    rw [← mul_pow, show (r+s)*(r-s) = x^2-1 by linarith]
  have hsum : (r+s)^2 + (r-s)^2 = 2*(x^2+2*y^2+1) := by linarith
  rw [mul_pow d |x-1|, sq_abs]
  constructor
  · refine ⟨2*d^2*(r+s)*y, ?_⟩
    linear_combination d^4 * (r+s)^2 * hsum - d^4 * hdiff
  · linear_combination d^4 * (r+s)^2 * hsum - d^4 * hdiff

/-- Square classes of positive integers via their odd valuations. -/
def H1 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    (IsSquare (m * n) ↔
      m.primeFactors.filter (fun p => Odd (m.factorization p)) =
      n.primeFactors.filter (fun p => Odd (n.factorization p)))

/-- A collision at a common height passing the remaining square test. -/
def H2 : Prop :=
  ∃ a b c : ℕ, b < a ∧ a < c ∧ IsSquare (2 * (a^2 + b^2)) ∧
    (c^2 - a^2).primeFactors.filter (fun p => Odd ((c^2 - a^2).factorization p)) =
      (c^2 - b^2).primeFactors.filter (fun p => Odd ((c^2 - b^2).factorization p)) ∧
    (c^2 + a^2).primeFactors.filter (fun p => Odd ((c^2 + a^2).factorization p)) =
      (c^2 + b^2).primeFactors.filter (fun p => Odd ((c^2 + b^2).factorization p))

/-- Every pair of parameters from the parent yields a collision. -/
theorem converse : H1 → OMA.R_EulerBrick_perfect_euler_brick_existence_R1.H3 → H2 := by
  rintro h ⟨t, u, ht, hu, hr, hp⟩
  let x := (t^2-1)/(2*t)
  let y := (u^2-1)/(2*u)
  obtain ⟨hx, hx1⟩ := leg ht
  obtain ⟨hy, hy1⟩ := leg hu
  change 0 < x at hx
  change 0 < y at hy
  change IsSquare (x^2+1) at hx1
  change IsSquare (y^2+1) at hy1
  change IsSquare (x^2+y^2) at hr
  change IsSquare (x^2+y^2+1) at hp
  obtain ⟨v, hv⟩ := IsSquare.exists_sq _ hr
  obtain ⟨w, hw⟩ := IsSquare.exists_sq _ hy1
  have hrv : |v|^2 = x^2+y^2 := by rw [sq_abs, hv]
  have hsw : |w|^2 = y^2+1 := by rw [sq_abs, hw]
  have hxr : x < |v| := by nlinarith [abs_nonneg v]
  have hws : 1 < |w| := by nlinarith [abs_nonneg w]
  obtain ⟨a,b,c,d,hd,ea,eb,ec⟩ := clearThree (x+1) (x-1) (|v|+|w|)
  rw [abs_of_pos (by linarith : 0 < x+1)] at ea
  rw [abs_of_pos (by linarith : 0 < |v|+|w|)] at ec
  have ha : b < a := by
    have : (b : ℚ) < a := by
      rw [ea, eb]
      exact mul_lt_mul_of_pos_left (abs_lt.mpr ⟨by linarith, by linarith⟩) hd
    exact_mod_cast this
  have hc : a < c := by
    have : (a : ℚ) < c := by
      rw [ea, ec]
      exact mul_lt_mul_of_pos_left (by linarith) hd
    exact_mod_cast this
  have hac : a^2 < c^2 := by gcongr
  have hbc : b^2 < c^2 := by have := ha.trans hc; gcongr
  have hc0 : 0 < c := by omega
  obtain ⟨hm, he⟩ := products hrv hsw d
  refine ⟨a, b, c, ha, hc, ?_, (h _ _ (Nat.sub_pos_of_lt hac) (Nat.sub_pos_of_lt hbc)).mp ?_,
    (h (c^2+a^2) (c^2+b^2) (by positivity) (by positivity)).mp ?_⟩
  · apply Rat.isSquare_natCast_iff.mp
    push_cast
    rw [ea, eb, mul_pow d |x-1|, sq_abs,
      show 2 * ((d*(x+1))^2 + d^2*(x-1)^2) = (2*d)^2 * (x^2+1) by ring]
    exact (IsSquare.sq _).mul hx1
  · apply Rat.isSquare_natCast_iff.mp
    push_cast [Nat.cast_sub hac.le, Nat.cast_sub hbc.le]
    rw [ea, eb, ec]
    exact hm
  · apply Rat.isSquare_natCast_iff.mp
    push_cast
    rw [ea, eb, ec, he]
    exact (IsSquare.sq _).mul hp

theorem main : H1 → H2 → OMA.R_EulerBrick_perfect_euler_brick_existence_R1.H3 := by
  rintro h ⟨a, b, c, ha, hc, hx, hm, hp⟩
  have hac : a^2 < c^2 := by gcongr
  have hbc : b^2 < c^2 := by have := ha.trans hc; gcongr
  have hc0 : 0 < c := by omega
  have sm := (h _ _ (Nat.sub_pos_of_lt hac) (Nat.sub_pos_of_lt hbc)).mpr hm
  have sp := (h (c^2+a^2) (c^2+b^2) (by positivity) (by positivity)).mpr hp
  apply reconstruct (a := a) (b := b) (c := c) (by positivity)
    (by exact_mod_cast ha) (by exact_mod_cast hc)
  · exact_mod_cast Rat.isSquare_natCast_iff.mpr hx
  · have hs := Rat.isSquare_natCast_iff.mpr sm
    push_cast [Nat.cast_sub hac.le, Nat.cast_sub hbc.le] at hs
    exact hs
  · exact_mod_cast Rat.isSquare_natCast_iff.mpr sp

end OMA.R_EulerBrick_perfect_euler_brick_existence_R1_H3_R1
