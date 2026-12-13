import OMAReductions.R_EulerBrick_cuboidThree_R1
import Mathlib

/-!
Normalize the right triangle from a signed square root by its hypotenuse.
Exchanging its legs acts on the rational circle parameter by u ↦ (1-u)/(1+u).
The two remaining square conditions thus test one quartic at two related points.
For the positive sign we can also choose the shortest edge as the third edge.
-/

namespace OMA.R_EulerBrick_cuboidThree_R1_H1_R1

private def turn (u : ℚ) := (1-u)/(1+u)

private lemma circle {x y z : ℚ} (hx : 0 < x) (hxy : x ≤ y)
    (hz : 0 < z) (h : x^2+y^2=z^2) :
    ∃ u : ℚ, 0 < u ∧ u ≤ turn u ∧ turn u < 1 ∧
      x*(1+u^2) = 2*u*z ∧ y*(1+u^2) = (1-u^2)*z ∧
      x*(1+(turn u)^2) = (1-(turn u)^2)*z := by
  have hy := hx.trans_le hxy
  let u := x/(z+y)
  have hu : 0 < u := by unfold u; positivity
  have he : u*(z+y) = x := div_mul_cancel₀ _ (by positivity)
  have hf : u*x = z-y := by
    apply mul_right_cancel₀ (show z+y ≠ 0 by positivity)
    linear_combination x * he + h
  have hx' : x*(1+u^2) = 2*u*z := by linear_combination u * hf - he
  have hy' : y*(1+u^2) = (1-u^2)*z := by linear_combination u * he + hf
  refine ⟨u, hu, ?_, ?_, hx', hy', ?_⟩
  · rw [turn, le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hz
    nlinarith only [hx', hy', mul_le_mul_of_nonneg_right hxy (show 0 ≤ 1+u^2 by positivity)]
  · rw [turn, div_lt_iff₀ (by positivity)]
    linarith
  · unfold turn
    field_simp
    linear_combination 2 * hx'

/-- The positive branch with the shortest edge singled out. -/
def H1 : Prop :=
  ∀ u v : ℚ, 0 < u → u ≤ (1-u)/(1+u) → 0 < v → v < 1/3 →
    v*(1+u^2) ≤ u*(1-v^2) →
    let w := (1-u)/(1+u)
    IsSquare ((u^2+v^2)*(1+u^2*v^2)) →
    ¬ IsSquare ((w^2+v^2)*(1+w^2*v^2))

/-- The negative branch lies above both circle parameters. -/
def H2 : Prop :=
  ∀ u v : ℚ, 0 < u → u ≤ (1-u)/(1+u) → (1-u)/(1+u) < v → v < 1 →
    let w := (1-u)/(1+u)
    IsSquare ((v^2-u^2)*(1-u^2*v^2)) →
    ¬ IsSquare ((v^2-w^2)*(1-w^2*v^2))

/-- On the conic z² + s d² = 1 the parameter v gives z = (1-sv²)/(1+sv²).
Substitution in the other two conics gives the same quartic for either leg. -/
theorem quartic {s a z d u v : ℚ} (hs : s^2=1)
    (hd : a^2+s*d^2=1) (ha : a*(1+u^2)=(1-u^2)*z)
    (hz : z*(1+s*v^2)=1-s*v^2) :
    IsSquare ((u^2+s*v^2)*(s+u^2*v^2)) := by
  let m := (1+u^2)*(1+s*v^2)
  let n := (1-u^2)*(1-s*v^2)
  have h : a*m=n := by
    unfold m n
    linear_combination (1+s*v^2)*ha + (1-u^2)*hz
  have h' : s*(d*m)^2 = m^2-n^2 := by
    linear_combination m^2*hd - (a*m+n)*h
  have k : (d*m)^2 = s*(m^2-n^2) := by
    linear_combination s*h' - (d*m)^2*hs
  refine ⟨d*m/2, ?_⟩
  have e : m^2-n^2 = 4*(u^2+s*v^2)*(1+s*u^2*v^2) := by unfold m n; ring
  rw [e] at k
  linear_combination -k/4 - (u^2+s*v^2)*u^2*v^2*hs

private lemma parameter {s z d : ℚ} (hz : 0 < z) (hd : 0 < d)
    (h : z^2+s*d^2=1) (hlt : d < 1+z) :
    ∃ v : ℚ, 0 < v ∧ v < 1 ∧ v*(1+z)=d ∧ z*(1+s*v^2)=1-s*v^2 ∧ d*(1+s*v^2)=2*v := by
  let v := d/(1+z)
  have he : v*(1+z)=d := div_mul_cancel₀ _ (by positivity)
  have hf : s*v*d=1-z := by
    apply mul_right_cancel₀ (show 1+z ≠ 0 by positivity)
    linear_combination s*d*he + h
  refine ⟨v, by unfold v; positivity, (div_lt_one (by positivity)).mpr hlt, he, ?_, ?_⟩
  · linear_combination s*v*he + hf
  · linear_combination v*hf - he

set_option maxHeartbeats 500000 in
private lemma shortest (hp : H1) {x y d : ℚ} (hd : 0 < d) (hdx : d ≤ x)
    (hxy : x ≤ y) (h : x^2+y^2+d^2=1) (ha : IsSquare (1-x^2))
    (hb : IsSquare (1-y^2)) (hc : IsSquare (1-d^2)) : False := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, hc⟩ := hc
  have hx := hd.trans_le hdx
  have hy := hx.trans_le hxy
  have hz : 0 < |c| := by
    have : c ≠ 0 := by
      intro e
      rw [e] at hc
      nlinarith only [h, hc, sq_pos_of_pos hx, sq_nonneg y]
    exact abs_pos.mpr this
  have hz' : |c|^2+1*d^2=1 := by rw [sq_abs]; nlinarith
  obtain ⟨u, hu, hw, _, ex, ey, ew⟩ := circle hx hxy hz (by linarith)
  obtain ⟨v, hv, _, e, ez, ed⟩ := parameter hz hd hz' (by nlinarith)
  have small : d < 3/5 := by
    nlinarith [(sq_le_sq₀ hd.le hx.le).mpr hdx, (sq_le_sq₀ hx.le hy.le).mpr hxy]
  have large : 4/5 < abs c := by nlinarith
  have bound : v < 1/3 := by nlinarith only [small, large, hv, e]
  have order : v*(1+u^2) ≤ u*(1-v^2) := by
    have k := mul_le_mul_of_nonneg_right hdx (show 0 ≤ (1+u^2)*(1+1*v^2) by positivity)
    linarith only [show 2*(v*(1+u^2)-u*(1-v^2)) ≤ 0 by
      linear_combination k - (1+u^2)*ed + (1+1*v^2)*ex + 2*u*ez]
  apply hp u v hu hw hv bound order
  · simpa only [one_mul] using quartic (by norm_num : (1:ℚ)^2=1)
      (by linear_combination -hb : y^2+1*b^2=1) ey ez
  · simpa only [one_mul, turn] using quartic (by norm_num : (1:ℚ)^2=1)
      (by linear_combination -ha : x^2+1*a^2=1) ew ez

private lemma positive (hp : H1) (x y d : ℚ) (hx : 0 < x) (hy : 0 < y) (hd : 0 < d)
    (h : x^2+y^2+d^2=1) (ha : IsSquare (1-x^2)) (hb : IsSquare (1-y^2))
    (hc : IsSquare (1-d^2)) : False := by
  rcases le_total x y with hxy | hyx
  · rcases le_total d x with hdx | hxd
    · exact shortest hp hd hdx hxy h ha hb hc
    rcases le_total d y with hdy | hyd
    · exact shortest hp hx hxd hdy (by linarith) hc hb ha
    · exact shortest hp hx hxy hyd (by linarith) hb hc ha
  · rcases le_total d y with hdy | hyd
    · exact shortest hp hd hdy hyx (by linarith) hb ha hc
    rcases le_total d x with hdx | hxd
    · exact shortest hp hy hyd hdx (by linarith) hc ha hb
    · exact shortest hp hy hyx hxd (by linarith) ha hc hb

private lemma negative (hn : H2) {x y z a b d : ℚ} (hx : 0 < x) (hxy : x ≤ y)
    (hz : 0 < z) (ha : 0 < a) (hd : 0 < d) (h : x^2+y^2=z^2)
    (ax : x^2+(-1)*a^2=1) (ay : y^2+(-1)*b^2=1) (az : z^2+(-1)*d^2=1) : False := by
  obtain ⟨u, hu, hw, hw', _, ey, ew⟩ := circle hx hxy hz h
  obtain ⟨v, hv, hv', _, ez, _⟩ := parameter hz hd az (by nlinarith)
  have hlarge : 1 < x := by nlinarith [sq_pos_of_pos ha]
  have bound : turn u < v := by
    have k := mul_lt_mul_of_pos_right hlarge (show 0 < (1+(turn u)^2)*(1-v^2) from
      mul_pos (by positivity) (by nlinarith))
    have hh : 0 < 2*(v^2-(turn u)^2) := by
      linear_combination k + (1-v^2)*ew + (1-(turn u)^2)*ez
    nlinarith [hu.trans_le hw]
  have rewrite_test (t : ℚ) : (t^2+(-1)*v^2)*(-1+t^2*v^2) = (v^2-t^2)*(1-t^2*v^2) := by ring
  apply hn u v hu hw bound hv'
  · rw [← rewrite_test]
    exact quartic (by norm_num) ay ey ez
  · rw [← rewrite_test]
    exact quartic (by norm_num) ax ew ez

private def side (t a b c : ℚ) := (t-a^2)*(t+b^2)*(t+c^2)

private lemma distinct_sq {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (h : a ≠ b) :
    a^2 ≠ b^2 := fun e => h ((sq_eq_sq₀ ha.le hb.le).mp e)

/-- A pole leaves a single nonzero summand. A zero leg instead factors the
difference of the other squares, where the geometric progression exclusion enters. -/
private lemma nondegenerate {t a b c : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (he : b*c ≠ a^2)
    (h : side t a b c ^ 2 + side t b a c ^ 2 = side t c a b ^ 2) :
    t+a^2 ≠ 0 ∧ t-a^2 ≠ 0 := by
  constructor
  · intro h0
    have h1 : t-a^2 ≠ 0 := by nlinarith
    have h2 : t+b^2 ≠ 0 := by intro e; apply distinct_sq ha hb hab; linarith
    have h3 : t+c^2 ≠ 0 := by intro e; apply distinct_sq hc ha hca; linarith
    unfold side at h
    rw [h0] at h
    simp [h1,h2,h3] at h
  · intro h0
    have ht : t = a^2 := sub_eq_zero.mp h0
    subst t
    have e : 16*a^6*(c^2-b^2)*(a^2-b*c)*(a^2+b*c) = 0 := by
      unfold side at h
      linear_combination h
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity)
      (sub_ne_zero.mpr (distinct_sq hc hb hbc.symm)))
      (sub_ne_zero.mpr he.symm)) (by positivity)) e

private def leg (t a : ℚ) := |(t-a^2)/(t+a^2)|
private def other (t a r : ℚ) := |2*r*a/(t+a^2)|

private lemma pair {t s a r : ℚ} (hr : 0 < r) (ha : 0 < a) (ht : t=s*r^2)
    (hn : t+a^2 ≠ 0) :
    0 < other t a r ∧ (leg t a)^2+s*(other t a r)^2=1 := by
  refine ⟨abs_pos.mpr (div_ne_zero (by positivity) hn), ?_⟩
  rw [leg, other, sq_abs, sq_abs]
  field_simp
  linear_combination -4*a^2*ht

private lemma exclude_root (hp : H1) (hn : H2) {t s a b c r : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (he : b*c ≠ a^2) (hf : a*c ≠ b^2)
    (hr : 0 ≤ r) (hs : s=1 ∨ s= -1) (ht : t=s*r^2)
    (h : side t a b c ^ 2 + side t b a c ^ 2 = side t c a b ^ 2) : False := by
  have hr' : 0 < r := by
    by_contra! h0
    have hz : t = 0 := by rw [ht, le_antisymm h0 hr, zero_pow (by decide : 2 ≠ 0), mul_zero]
    rw [hz] at h
    unfold side at h
    have e : (a*b*c)^4 = 0 := by linear_combination h
    exact (by positivity : 0 < (a*b*c)^4).ne' e
  obtain ⟨da, na⟩ := nondegenerate ha hb hc hab hbc hca he h
  obtain ⟨db, nb⟩ := nondegenerate (t := t) hb ha hc hab.symm hca.symm hbc.symm hf (by
    unfold side at h ⊢
    linear_combination h)
  have dc : t+c^2 ≠ 0 := by
    intro e
    have nc : t-c^2 ≠ 0 := by nlinarith
    unfold side at h
    rw [e] at h
    simp at h
    exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero nc da) db)) h.symm
  have hx : 0 < leg t a := abs_pos.mpr (div_ne_zero na da)
  have hy : 0 < leg t b := abs_pos.mpr (div_ne_zero nb db)
  have tri : (leg t a)^2+(leg t b)^2=(leg t c)^2 := by
    simp only [leg, sq_abs]
    field_simp
    unfold side at h
    linear_combination h
  obtain ⟨pa, ax⟩ := pair hr' ha ht da
  obtain ⟨pb, ay⟩ := pair hr' hb ht db
  obtain ⟨pd, az⟩ := pair hr' hc ht dc
  rcases hs with rfl | rfl
  · exact positive hp _ _ _ hx hy pd (by linarith)
      ⟨other t a r, by linear_combination -ax⟩
      ⟨other t b r, by linear_combination -ay⟩
      ⟨leg t c, by linear_combination -az⟩
  · have hz : 0 < leg t c := by
      have hz0 : 0 ≤ leg t c := abs_nonneg _
      nlinarith only [tri, hz0, sq_pos_of_pos hx, sq_nonneg (leg t b)]
    rcases le_total (leg t a) (leg t b) with hxy | hyx
    · exact negative hn hx hxy hz pa pd tri ax ay az
    · exact negative hn hy hyx hz pb pd (by rw [add_comm, tri]) ay ax az

theorem main : H1 → H2 → OMA.R_EulerBrick_cuboidThree_R1.H1 := by
  intro hp hn a b c _ ha hb hc hab hbc hca he hf f r
  have lift (t : ℤ) (s : ℚ) (hs : s=1 ∨ s= -1) (ht : (t:ℚ)=s*(r:ℚ)^2) :
      f t ≠ 0 := by
    intro h
    apply exclude_root hp hn (a := a) (b := b) (c := c)
      (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hc)
      (by exact_mod_cast hab) (by exact_mod_cast hbc) (by exact_mod_cast hca)
      (by exact_mod_cast he) (by exact_mod_cast hf) (by positivity) hs ht
    unfold side
    dsimp only [f] at h
    exact_mod_cast sub_eq_zero.mp h
  exact ⟨lift _ 1 (.inl rfl) (by simp), lift _ (-1) (.inr rfl) (by simp)⟩

end OMA.R_EulerBrick_cuboidThree_R1_H1_R1
