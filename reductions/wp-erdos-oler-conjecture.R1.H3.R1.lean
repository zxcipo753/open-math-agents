import OMAReductions.R_wp_erdos_oler_conjecture_R1
import Mathlib

/-!
# Strict triangular windows on an integer grid

In oblique coordinates the squared distance is the form x² + xy + y².
Dilating by two extra mesh units before rounding down absorbs the error
in both coordinates. A strict saving in the side length pays for this
dilation at sufficiently fine mesh.

The ordinary triangular bound forces a putative one-vacancy example to
be saturated. Descent in the side parameter also bounds the population
of every smaller translated triangular window, including windows whose
vertices lie away from the corners of the large triangle.
-/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R1

open OMA.S_wp_erdos_oler_conjecture

/-- The ordinary strict triangular bound, restricted to integer coordinates. -/
def H1 : Prop :=
  let apart (q : ℤ) (p r : ℤ × ℤ) : Prop :=
    q^2 ≤ (p.1 - r.1)^2 + (p.1 - r.1) * (p.2 - r.2) + (p.2 - r.2)^2
  let window (k : ℕ) (q : ℤ) (p : ℤ × ℤ) : Prop :=
    0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 < q * (k - 1 : ℤ)
  let grid (k : ℕ) (q : ℤ) (S : Finset (ℤ × ℤ)) : Prop :=
    (∀ p ∈ S, window k q p) ∧ ∀ p ∈ S, ∀ r ∈ S, p ≠ r → apart q p r
  ∀ (k : ℕ) (q : ℤ) (S : Finset (ℤ × ℤ)), 3 ≤ k → 0 < q → grid k q S →
    S.card < k * (k + 1) / 2

/-- The sharper estimate for saturated sets with all proper window bounds. -/
def H2 : Prop :=
  let apart (q : ℤ) (p r : ℤ × ℤ) : Prop :=
    q^2 ≤ (p.1 - r.1)^2 + (p.1 - r.1) * (p.2 - r.2) + (p.2 - r.2)^2
  let window (k : ℕ) (q : ℤ) (p : ℤ × ℤ) : Prop :=
    0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 < q * (k - 1 : ℤ)
  let grid (k : ℕ) (q : ℤ) (S : Finset (ℤ × ℤ)) : Prop :=
    (∀ p ∈ S, window k q p) ∧ ∀ p ∈ S, ∀ r ∈ S, p ≠ r → apart q p r
  ∀ (k : ℕ) (q : ℤ) (S : Finset (ℤ × ℤ)), 3 ≤ k → 0 < q → grid k q S →
    (∀ p : ℤ × ℤ, window k q p → ∃ r ∈ S, ¬ apart q p r) →
    (∀ j : ℕ, 2 ≤ j → j < k → ∀ t : ℤ × ℤ, ∀ B ⊆ S,
      (∀ p ∈ B, window j q (p - t)) → B.card + 2 ≤ j * (j + 1) / 2) →
    S.card + 2 ≤ k * (k + 1) / 2

section Proof

private def apart (q : ℤ) (p r : ℤ × ℤ) : Prop :=
  q^2 ≤ (p.1 - r.1)^2 + (p.1 - r.1) * (p.2 - r.2) + (p.2 - r.2)^2

private def window (k : ℕ) (q : ℤ) (p : ℤ × ℤ) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 < q * (k - 1 : ℤ)

private def grid (k : ℕ) (q : ℤ) (S : Finset (ℤ × ℤ)) : Prop :=
  (∀ p ∈ S, window k q p) ∧ ∀ p ∈ S, ∀ r ∈ S, p ≠ r → apart q p r

private lemma small {q : ℤ} {p r : ℤ × ℤ}
    (hp : window 2 q p) (hr : window 2 q r) : ¬ apart q p r := by
  simp only [window, Nat.cast_ofNat, show (2 : ℤ) - 1 = 1 by decide, mul_one] at hp hr
  let a := p.1 - r.1
  let b := p.2 - r.2
  have sq (x : ℤ) (hx : -q < x ∧ x < q) : x^2 < q^2 := by
    nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < q + x by omega)]
  have ha := sq a (by unfold a; omega)
  have hb := sq b (by unfold b; omega)
  have hc := sq (a+b) (by unfold a b; omega)
  change ¬ q^2 ≤ a^2 + a*b + b^2
  rcases le_total 0 a with h | h <;>
    rcases le_total 0 b with g | g <;>
    rcases le_total 0 (a+b) with f | f <;> nlinarith

private theorem descent (h₁ : H1) (h₂ : H2) (q : ℤ) (hq : 0 < q)
    (k : ℕ) (hk : 2 ≤ k) (S : Finset (ℤ × ℤ)) (hs : grid k q S) :
    S.card + 2 ≤ k * (k + 1) / 2 := by
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases he : k = 2
    · subst k
      have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun p hp r hr =>
        by_contra fun h => small (hs.1 p hp) (hs.1 r hr) (hs.2 p hp r hr h)
      omega
    have hk' : 3 ≤ k := by omega
    by_contra bad
    apply bad
    apply h₂ k q S hk' hq hs
    · intro p hp
      by_contra! h
      have out : p ∉ S := by
        intro hin
        have := h p hin
        simp at this
        nlinarith
      have hnew : grid k q (insert p S) := by
        constructor
        · intro r hr
          rcases Finset.mem_insert.mp hr with rfl | hr
          · exact hp
          · exact hs.1 r hr
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact h y ((Finset.mem_insert.mp hy).resolve_left (Ne.symm hxy))
        rcases Finset.mem_insert.mp hy with rfl | hy
        · have hrev := h x hxS
          unfold apart at hrev ⊢
          linarith
        exact hs.2 x hxS y hy hxy
      have hsize := h₁ k q _ hk' hq hnew
      rw [Finset.card_insert_of_notMem out] at hsize
      omega
    · intro j hj hjk t B hB hw
      let C := B.image (fun p => p - t)
      have hc : grid j q C := by
        constructor
        · intro p hp
          obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
          exact hw x hx
        intro p hp r hr hn
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hr
        have ha := hs.2 x (hB hx) y (hB hy) (fun e => hn (by rw [e]))
        simpa only [apart, Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right] using ha
      have bound := ih j hjk hj C hc
      rwa [show C.card = B.card from Finset.card_image_of_injective _
        (fun _ _ e => sub_left_injective e)] at bound

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Support inequalities for the three outward normals, evaluated on
the boundary of each disk. -/
private lemma support {a : ℝ} (ha : 0 ≤ a) {p : Plane}
    (hp : Metric.closedBall p 1 ⊆ eqTriangle a) :
    1 ≤ p 1 ∧ p 1 + 2 ≤ Real.sqrt 3 * p 0 ∧
      p 1 + Real.sqrt 3 * p 0 + 2 ≤ Real.sqrt 3 * a := by
  let r := Real.sqrt 3
  have hr : r^2 = 3 := Real.sq_sqrt (by norm_num)
  have hra : 0 ≤ r * a := mul_nonneg (Real.sqrt_nonneg _) ha
  have test (u v : ℝ) (huv : u^2 + v^2 = 1) :
      0 ≤ p 1 + v ∧ p 1 + v ≤ r * (p 0 + u) ∧
        p 1 + v + r * (p 0 + u) ≤ r * a := by
    let T : Set Plane := {z | 0 ≤ z 1 ∧ z 1 ≤ r * z 0 ∧ z 1 + r * z 0 ≤ r * a}
    have hconv : Convex ℝ T := by
      intro x hx y hy s t hs ht hst
      obtain ⟨x₁,x₂,x₃⟩ := hx
      obtain ⟨y₁,y₂,y₃⟩ := hy
      simp only [T, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨add_nonneg (mul_nonneg hs x₁) (mul_nonneg ht y₁), ?_, ?_⟩
      · linarith only [mul_le_mul_of_nonneg_left x₂ hs, mul_le_mul_of_nonneg_left y₂ ht]
      · linarith only [mul_le_mul_of_nonneg_left x₃ hs, mul_le_mul_of_nonneg_left y₃ ht,
          congrArg (fun z => z * (r*a)) hst]
    have sub : eqTriangle a ⊆ T := by
      apply convexHull_min _ hconv
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;>
        simp only [T, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        exact ⟨by linarith only [hra], by linarith only [hra], by linarith only [hra]⟩
    apply @sub (p + (!₂[u,v] : Plane))
    apply hp
    simp only [Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_two,
      Real.dist_eq, sq_abs, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_sub_cancel_left, huv, Real.sqrt_one, le_rfl]
  have h := (test 0 (-1) (by norm_num)).1
  have l := (test (-r/2) (1/2) (by nlinarith only [hr])).2.1
  have u := (test (r/2) (1/2) (by nlinarith only [hr])).2.2
  change 1 ≤ p 1 ∧ p 1 + 2 ≤ r * p 0 ∧ p 1 + r * p 0 + 2 ≤ r * a
  exact ⟨by linarith, by nlinarith only [hr,l], by nlinarith only [hr,u]⟩

private noncomputable def Q (x y : ℝ) := x^2 + x*y + y^2

private lemma Q_nonneg (x y : ℝ) : 0 ≤ Q x y := by
  unfold Q
  nlinarith [sq_nonneg (x+y), sq_nonneg x, sq_nonneg y]

private noncomputable def u (p : Plane) := (Real.sqrt 3 * p 0 - p 1 - 2) / (2 * Real.sqrt 3)
private noncomputable def v (p : Plane) := (p 1 - 1) / Real.sqrt 3

private lemma separation {p r : Plane} (h : 2 ≤ dist p r) :
    1 ≤ Q (u p - u r) (v p - v r) := by
  simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs] at h
  have hh := Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    (by positivity : 0 ≤ (p 0 - r 0)^2 + (p 1 - r 1)^2) |>.mp h
  have iden : Q (u p - u r) (v p - v r) =
      ((p 0 - r 0)^2 + (p 1 - r 1)^2) / 4 := by
    have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    unfold Q u v
    field_simp
    linear_combination -4 * ((p 1 - r 1)^2) * hr
  rw [iden]
  linarith


private noncomputable def snap (q : ℤ) (p : Plane) : ℤ × ℤ :=
  (⌊((q : ℝ)+2) * u p⌋, ⌊((q : ℝ)+2) * v p⌋)

private lemma rounding (x y : ℝ) :
    |(x-y) - ((⌊x⌋ : ℝ) - ⌊y⌋)| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [Int.floor_le x, Int.floor_le y,
    Int.lt_floor_add_one x, Int.lt_floor_add_one y]

/-- Complete the square in the triangular norm. The error has norm
at most the square root of three, less than the reserved two units. -/
private lemma absorb {a b x y s : ℝ} (hs : 0 < s)
    (hl : (s+2)^2 ≤ Q x y) (hx : |x-a| ≤ 1) (hy : |y-b| ≤ 1) :
    s^2 ≤ Q a b := by
  have err : Q (x-a) (y-b) ≤ 3 := by
    have hxx := sq_le_sq.mpr (hx.trans (le_abs_self _))
    have hyy := sq_le_sq.mpr (hy.trans (le_abs_self _))
    unfold Q
    nlinarith [sq_nonneg ((x-a)-(y-b))]
  have cert := Q_nonneg (2*a-s*(x-a)) (2*b-s*(y-b))
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (s+2) by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*s by positivity)
  have h₂ := mul_le_mul_of_nonneg_left err (show 0 ≤ s*(s+2) by positivity)
  unfold Q at *
  linarith only [cert, h₁, h₂, hs, sq_nonneg s]

private lemma apart_snap {q : ℤ} (hq : 0 < q) {p r : Plane} (h : 2 ≤ dist p r) :
    apart q (snap q p) (snap q r) := by
  let t := (q : ℝ) + 2
  have low : t^2 ≤ Q (t*u p - t*u r) (t*v p - t*v r) := by
    have hmul := mul_le_mul_of_nonneg_left (separation h) (sq_nonneg t)
    unfold Q at *
    linarith only [hmul]
  have hh := absorb (s := (q : ℝ)) (by exact_mod_cast hq) low
    (rounding (t*u p) (t*u r)) (rounding (t*v p) (t*v r))
  unfold apart snap
  unfold Q at hh
  dsimp only [t] at hh
  exact_mod_cast hh

private lemma inside {k : ℕ} {q : ℤ} (hq : 0 < q) {a : ℝ} (ha : 0 ≤ a)
    (hfit : ((q : ℝ)+2) * (a/2 - Real.sqrt 3) < (q : ℝ) * (k - 1 : ℝ))
    {p : Plane} (hp : Metric.closedBall p 1 ⊆ eqTriangle a) :
    window k q (snap q p) := by
  obtain ⟨hb,hl,hr⟩ := support ha hp
  have hroot : 0 < Real.sqrt 3 := by positivity
  have hu : 0 ≤ u p := div_nonneg (by linarith) (by positivity)
  have hv : 0 ≤ v p := div_nonneg (by linarith) hroot.le
  have hw : u p + v p ≤ a/2 - Real.sqrt 3 := by
    unfold u v
    field_simp
    nlinarith only [hr, Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  refine ⟨Int.floor_nonneg.mpr (by positivity), Int.floor_nonneg.mpr (by positivity), ?_⟩
  have hh := mul_le_mul_of_nonneg_left hw (show 0 ≤ (q : ℝ)+2 by positivity)
  rw [mul_add] at hh
  have hlt := lt_of_le_of_lt (add_le_add (Int.floor_le _) (Int.floor_le _)) (hh.trans_lt hfit)
  unfold snap
  exact_mod_cast hlt

theorem main : H1 → H2 → OMA.R_wp_erdos_oler_conjecture_R1.H3 := by
  intro h₁ h₂ k hk a ha hpack
  by_contra! h
  let b := a/2 - Real.sqrt 3
  have hgap : 0 < (k - 1 : ℝ) - b := by unfold b; linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (2*b / ((k - 1 : ℝ) - b))
  let q : ℤ := (m : ℤ) + 1
  have hq : 0 < q := by unfold q; omega
  have hfit : ((q : ℝ)+2)*b < (q : ℝ)*(k - 1 : ℝ) := by
    have hbig : 2*b / ((k - 1 : ℝ) - b) < (q : ℝ) := by
      unfold q
      push_cast
      linarith
    linarith only [(div_lt_iff₀ hgap).mp hbig]
  obtain ⟨c,hc,hd⟩ := hpack
  let f := fun i => snap q (c i)
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    have hs : apart q (f i) (f j) := apart_snap hq (hd i j ne)
    rw [e] at hs
    simp [apart] at hs
    nlinarith
  have hgrid : grid k q (Finset.univ.image f) := by
    constructor
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact inside hq ha hfit (hc i)
    intro x hx y hy hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact apart_snap hq (hd i j (fun e => hne (congrArg f e)))
  have hbound := descent h₁ h₂ q hq k (by omega) _ hgrid
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at hbound
  omega

end Proof

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R1
