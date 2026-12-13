import OMAReductions.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
# Reduction `Kaplansky.idempotent_conjecture.R1.H2.R1.H2.R1.H2`

The prime-characteristic core asks that every augmentation-zero idempotent `b` of `K[H]`
(`H` finitely generated, torsion-free, without unique products; `CharP K p`) with
`3 ≤ b.coeff.support.card` and Frobenius-Zalesskii trace vanishes.

This reduction proves two unconditional small-support theorems, valid over any field `K` and any
torsion-free group `G` (augmentation and characteristic play no role):

* **no idempotent of `K[G]` has support of size exactly `3`**;
* **no idempotent of `K[G]` has support of size exactly `4` containing `1`**.

Hence only supports of size `4` avoiding `1` (`H1`) and supports of size at least `5` (`H2`)
remain.

Support `3`, with support `S` and `e = e * e`:
* `1 ∉ S`: every `s ∈ S` has nonzero coefficient in `e * e`, hence `s = u * v` with
  `u, v ∈ S \ {s}`. No element of `S` is the square of another one, so `S = {x, y, z}` with
  `x ∈ {y z, z y}`, `y ∈ {x z, z x}`, `z ∈ {x y, y x}`. Six of the eight patterns give
  `t * t = 1`; the cyclic pattern `x = y z, y = z x, z = x y` (and its mirror) gives
  `y ^ 4 = (y x) (x y) = 1`.
* `S = {1, y, y⁻¹}` or `S = {1, y, y ^ 2}`: `y ^ 2`, resp. `y ^ 4`, is a product of exactly one
  pair from `S` and lies outside `S`.
* `S = {1, y, z}` otherwise: the coefficient at `1` gives `c₁ = c₁ ^ 2`, so `c₁ = 1`, and the
  coefficient at `y` gives `c_y = 2 c_y`.

Support `4` with `1 ∈ S`, `c₁ = e(1)`:
* `c₁ = 1`: then `1 - e` is an idempotent with support `S \ {1}` of size `3`, impossible.
* `c₁ ≠ 1`: if no two nontrivial elements of `S` are mutually inverse, `(1, 1)` is the only pair
  with product `1`, so `c₁ = c₁ ^ 2`, i.e. `c₁ = 1`. Hence `S = {1, a, a⁻¹, d}`. The element `a ^ 2`
  lies outside `S` unless `d = a ^ 2`, and is a product of a second pair only if `d = a ^ 3` or
  `d ^ 2 = a ^ 2`; so `d ∈ {a ^ 2, a ^ 3}` or `d ^ 2 = a ^ 2`, and likewise
  `d ∈ {a ^ (-2), a ^ (-3)}` or `d ^ 2 = a ^ (-2)`. Each of the nine combinations forces
  `a ^ n = 1` with `n ∈ {4, 5, 6}`, contradicting torsion-freeness.
-/

namespace OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H2_R1_H2_R2

/-- The prime-characteristic core restricted to idempotents with support of size exactly `4`
not containing `1`. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (K : Type) [Field K], CharP K p →
  ∀ (H : Type) [Group H], Group.FG H → Monoid.IsTorsionFree H → ¬ UniqueProds H →
  ∀ b : MonoidAlgebra K H, IsIdempotentElem b →
    (MonoidAlgebra.lift K K H (1 : H →* K) : MonoidAlgebra K H →+* K) b = 0 →
    b.coeff.support.card = 4 → b.coeff 1 = 0 → b = 0

/-- The prime-characteristic core restricted to idempotents with support of size at least `5`. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (K : Type) [Field K], CharP K p →
  ∀ (H : Type) [Group H], Group.FG H → Monoid.IsTorsionFree H → ¬ UniqueProds H →
  ∀ b : MonoidAlgebra K H, IsIdempotentElem b →
    (MonoidAlgebra.lift K K H (1 : H →* K) : MonoidAlgebra K H →+* K) b = 0 →
    5 ≤ b.coeff.support.card → (b.coeff 1) ^ p = b.coeff 1 → b = 0

section

variable {G : Type} [Group G]

private lemma tfz (htf : Monoid.IsTorsionFree G) {g : G} {n : ℤ} (hn : n ≠ 0) (h : g ^ n = 1) :
    g = 1 :=
  htf.eq_one_of_isOfFinOrder (isOfFinOrder_iff_zpow_eq_one.mpr ⟨n, hn, h⟩)

private lemma tf1 (htf : Monoid.IsTorsionFree G) {g : G} {n : ℕ} (hn : 0 < n) (h : g ^ n = 1) :
    g = 1 :=
  htf.eq_one_of_isOfFinOrder (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, h⟩)

private lemma sq_ne (htf : Monoid.IsTorsionFree G) {g : G} (hg : g ≠ 1) : g * g ≠ 1 := by
  intro h
  exact hg (tfz htf (n := 2) (by norm_num) (by rw [zpow_two]; exact h))

/-- `y * y = x` is impossible when every element of `{x, y, z}` is a product of the other two. -/
private lemma no_sq (htf : Monoid.IsTorsionFree G) {x y z : G} (hy1 : y ≠ 1) (hz1 : z ≠ 1)
    (h : y * y = x) (hy : x * x = y ∨ z * z = y ∨ x * z = y ∨ z * x = y)
    (hz : x * x = z ∨ y * y = z ∨ x * y = z ∨ y * x = z) : False := by
  subst h
  rcases hy with h | h | h | h
  · have e := mul_inv_eq_one.mpr h
    group at e
    simp only [← sq, ← pow_succ] at e
    exact hy1 (tf1 htf (by norm_num) e)
  · subst h
    rcases hz with h | h | h | h <;>
    · have e := mul_inv_eq_one.mpr h
      group at e
      simp only [← sq, ← pow_succ] at e
      exact hz1 (tf1 htf (by norm_num) e)
  · have hyz : y * z = 1 := mul_left_cancel (a := y) (by rw [mul_one]; simpa only [mul_assoc] using h)
    have hz' : z = y⁻¹ := eq_inv_of_mul_eq_one_right hyz
    subst hz'
    rcases hz with h | h | h | h <;>
    · have e := mul_inv_eq_one.mpr h
      group at e
      simp only [← sq, ← pow_succ] at e
      exact hy1 (tf1 htf (by norm_num) e)
  · have hzy : z * y = 1 := mul_right_cancel (b := y) (by rw [one_mul]; simpa only [mul_assoc] using h)
    have hz' : z = y⁻¹ := eq_inv_of_mul_eq_one_left hzy
    subst hz'
    rcases hz with h | h | h | h <;>
    · have e := mul_inv_eq_one.mpr h
      group at e
      simp only [← sq, ← pow_succ] at e
      exact hy1 (tf1 htf (by norm_num) e)

/-- The cyclic pattern `y * z = x`, `z * x = y`, `x * y = z` forces `y ^ 4 = 1`. -/
private lemma no_cyc (htf : Monoid.IsTorsionFree G) {x y z : G} (hy1 : y ≠ 1)
    (h1 : y * z = x) (h2 : z * x = y) (h3 : x * y = z) : False := by
  subst h3
  have a1 : y * x = x * y⁻¹ := by
    calc y * x = y * (x * y) * y⁻¹ := by group
      _ = x * y⁻¹ := by rw [h1]
  have a2 : x * y = y * x⁻¹ := by
    calc x * y = x * y * x * x⁻¹ := by group
      _ = y * x⁻¹ := by rw [h2]
  have a3 : x * x = y * y := by
    calc x * x = y * (x * y) * x := by rw [h1]
      _ = y * (x * y * x) := by group
      _ = y * y := by rw [h2]
  have h4 : y ^ 4 = 1 := by
    calc y ^ 4 = y * (y * y) * y := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = y * (x * x) * y := by rw [a3]
      _ = (y * x) * (x * y) := by group
      _ = (x * y⁻¹) * (y * x⁻¹) := by rw [a1, a2]
      _ = 1 := by group
  exact hy1 (tf1 htf (by norm_num) h4)

private lemma cancel_sq_l {x w : G} (h : x * w * w = x) : w * w = 1 :=
  mul_left_cancel (a := x) (by rw [mul_one, ← mul_assoc]; exact h)

private lemma cancel_sq_r {x w : G} (h : w * (w * x) = x) : w * w = 1 :=
  mul_right_cancel (b := x) (by rw [one_mul, mul_assoc]; exact h)

private lemma no_three (htf : Monoid.IsTorsionFree G) {x y z : G} (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (hz1 : z ≠ 1)
    (hx : y * y = x ∨ z * z = x ∨ y * z = x ∨ z * y = x)
    (hy : x * x = y ∨ z * z = y ∨ x * z = y ∨ z * x = y)
    (hz : x * x = z ∨ y * y = z ∨ x * y = z ∨ y * x = z) : False := by
  have s1 : y * y ≠ x := fun h => no_sq htf hy1 hz1 h hy hz
  have s2 : z * z ≠ x := fun h => no_sq htf hz1 hy1 h hz hy
  have s3 : x * x ≠ y := fun h => no_sq htf hx1 hz1 h hx (by tauto)
  have s4 : z * z ≠ y := fun h => no_sq htf hz1 hx1 h (by tauto) hx
  have s5 : x * x ≠ z := fun h => no_sq htf hx1 hy1 h (by tauto) (by tauto)
  have s6 : y * y ≠ z := fun h => no_sq htf hy1 hx1 h (by tauto) (by tauto)
  rcases hx with h1 | h1 | h1 | h1
  · exact s1 h1
  · exact s2 h1
  · rcases hy with h2 | h2 | h2 | h2
    · exact s3 h2
    · exact s4 h2
    · exact sq_ne htf hz1 (cancel_sq_l (by rw [h2]; exact h1))
    · rcases hz with h3 | h3 | h3 | h3
      · exact s5 h3
      · exact s6 h3
      · exact no_cyc htf hy1 h1 h2 h3
      · exact sq_ne htf hy1 (cancel_sq_r (by rw [h3]; exact h1))
  · rcases hy with h2 | h2 | h2 | h2
    · exact s3 h2
    · exact s4 h2
    · rcases hz with h3 | h3 | h3 | h3
      · exact s5 h3
      · exact s6 h3
      · exact sq_ne htf hy1 (cancel_sq_l (by rw [h3]; exact h1))
      · exact no_cyc htf hz1 h1 h3 h2
    · exact sq_ne htf hz1 (cancel_sq_r (by rw [h2]; exact h1))


open scoped Classical in
private lemma coeff_eq_sum_single {K H : Type} [Field K] [Group H] (b : MonoidAlgebra K H) :
    b = ∑ g ∈ b.coeff.support, MonoidAlgebra.single g (b.coeff g) := by
  ext x
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hx : x ∈ b.coeff.support
  · rw [Finset.sum_eq_single x]
    · simp
    · intro g _ hgx
      simp [hgx]
    · intro hnot
      exact absurd hx hnot
  · rw [Finset.sum_eq_zero]
    · exact Finsupp.notMem_support_iff.mp hx
    · intro g hg
      have hne : g ≠ x := fun h => hx (h ▸ hg)
      simp [hne]

open scoped Classical in
private lemma coeff9 {K : Type} [Field K] {b : MonoidAlgebra K G} (hb : IsIdempotentElem b)
    {x y z : G} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hs : b.coeff.support = {x, y, z})
    (w : G) :
    b.coeff w =
      (if x * x = w then b.coeff x * b.coeff x else 0) +
      (if x * y = w then b.coeff x * b.coeff y else 0) +
      (if x * z = w then b.coeff x * b.coeff z else 0) +
      (if y * x = w then b.coeff y * b.coeff x else 0) +
      (if y * y = w then b.coeff y * b.coeff y else 0) +
      (if y * z = w then b.coeff y * b.coeff z else 0) +
      (if z * x = w then b.coeff z * b.coeff x else 0) +
      (if z * y = w then b.coeff z * b.coeff y else 0) +
      (if z * z = w then b.coeff z * b.coeff z else 0) := by
  have hbeq : b = MonoidAlgebra.single x (b.coeff x) + MonoidAlgebra.single y (b.coeff y) +
      MonoidAlgebra.single z (b.coeff z) := by
    conv_lhs => rw [coeff_eq_sum_single b, hs]
    rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz, add_assoc]
  conv_lhs => rw [← hb.eq, hbeq]
  simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_add,
    Finsupp.add_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  ring

private lemma zpow_inj (htf : Monoid.IsTorsionFree G) {y : G} (hy1 : y ≠ 1) (m n : ℤ) :
    y ^ m = y ^ n ↔ m = n := by
  constructor
  · intro h
    by_contra hmn
    have e : y ^ (m - n) = 1 := by rw [zpow_sub, h, mul_inv_cancel]
    exact hy1 (tfz htf (sub_ne_zero.mpr hmn) e)
  · rintro rfl
    rfl

open scoped Classical in
/-- Supports `{1, y, y ^ k}` with `k ∈ {-1, 2}`: a power of `y` outside the support has a
unique representation, contradiction. -/
private lemma cyc_case {K : Type} [Field K] (htf : Monoid.IsTorsionFree G)
    {b : MonoidAlgebra K G} (hb : IsIdempotentElem b) {y : G} (hy1 : y ≠ 1) (k : ℤ)
    (hk : k = -1 ∨ k = 2) (hs : b.coeff.support = {y ^ (0 : ℤ), y ^ (1 : ℤ), y ^ k}) : False := by
  have hinj := zpow_inj htf hy1
  have h01 : y ^ (0 : ℤ) ≠ y ^ (1 : ℤ) := by rw [Ne, hinj]; norm_num
  have h0k : y ^ (0 : ℤ) ≠ y ^ k := by rw [Ne, hinj]; rcases hk with rfl | rfl <;> norm_num
  have h1k : y ^ (1 : ℤ) ≠ y ^ k := by rw [Ne, hinj]; rcases hk with rfl | rfl <;> norm_num
  have hc := coeff9 hb h01 h0k h1k hs
  have hmem : ∀ w, b.coeff w ≠ 0 ↔ w = y ^ (0 : ℤ) ∨ w = y ^ (1 : ℤ) ∨ w = y ^ k := by
    intro w
    rw [← Finsupp.mem_support_iff, hs]
    simp
  have hck : b.coeff (y ^ k) ≠ 0 := (hmem _).2 (Or.inr (Or.inr rfl))
  have hc1 : b.coeff (y ^ (1 : ℤ)) ≠ 0 := (hmem _).2 (Or.inr (Or.inl rfl))
  rcases hk with rfl | rfl
  · have e := hc (y ^ (2 : ℤ))
    simp only [← zpow_add, hinj] at e
    norm_num at e
    have hy' : b.coeff y ≠ 0 := by simpa using hc1
    have := (hmem _).1 (ne_of_eq_of_ne e (mul_ne_zero hy' hy'))
    rcases this with h | h | h <;>
    · rw [← zpow_natCast, hinj] at h
      norm_num at h
  · have e := hc (y ^ (4 : ℤ))
    simp only [← zpow_add, hinj] at e
    norm_num at e
    have hck' : b.coeff (y ^ (2 : ℕ)) ≠ 0 := by simpa using hck
    have := (hmem _).1 (ne_of_eq_of_ne e (mul_ne_zero hck' hck'))
    rcases this with h | h | h <;>
    · rw [← zpow_natCast, hinj] at h
      norm_num at h


open scoped Classical in
/-- Supports containing `1`. -/
private lemma one_case {K : Type} [Field K] (htf : Monoid.IsTorsionFree G)
    {b : MonoidAlgebra K G} (hb : IsIdempotentElem b) {y z : G} (hy1 : y ≠ 1) (hz1 : z ≠ 1)
    (hyz : y ≠ z) (hs : b.coeff.support = {1, y, z}) : False := by
  by_cases hA : y * z = 1
  · have hz' : z = y⁻¹ := eq_inv_of_mul_eq_one_right hA
    subst hz'
    exact cyc_case htf hb hy1 (-1) (Or.inl rfl) (by rw [hs]; simp)
  by_cases hB : y * y = z
  · subst hB
    exact cyc_case htf hb hy1 2 (Or.inr rfl) (by rw [hs]; simp [sq])
  by_cases hB' : z * z = y
  · subst hB'
    exact cyc_case htf hb hz1 2 (Or.inr rfl) (by rw [hs]; ext; simp [sq]; tauto)
  have h01 : (1 : G) ≠ y := Ne.symm hy1
  have h0z : (1 : G) ≠ z := Ne.symm hz1
  have hc := coeff9 hb h01 h0z hyz hs
  have hmem : ∀ w, b.coeff w ≠ 0 ↔ w = 1 ∨ w = y ∨ w = z := by
    intro w
    rw [← Finsupp.mem_support_iff, hs]
    simp
  have hc1 : b.coeff 1 ≠ 0 := (hmem _).2 (Or.inl rfl)
  have hcy : b.coeff y ≠ 0 := (hmem _).2 (Or.inr (Or.inl rfl))
  have hzy : z * y ≠ 1 := fun h => hA (mul_eq_one_comm.mp h)
  have hyy : y * y ≠ 1 := sq_ne htf hy1
  have hzz : z * z ≠ 1 := sq_ne htf hz1
  have e1 := hc 1
  simp [hA, hzy, hyy, hzz, hy1, hz1] at e1
  have e2 := hc y
  simp [hy1, hz1, hyz.symm, h01, hB'] at e2
  have hc1' : b.coeff 1 = 1 := mul_left_cancel₀ hc1 (by rw [mul_one]; exact e1.symm)
  rw [hc1'] at e2
  exact hcy (by linear_combination -e2)

private lemma no_support_three {K : Type} [Field K] (htf : Monoid.IsTorsionFree G)
    {b : MonoidAlgebra K G} (hb : IsIdempotentElem b) (h3 : b.coeff.support.card = 3) :
    False := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, hs⟩ := Finset.card_eq_three.mp h3
  by_cases hx1 : x = 1
  · subst hx1
    exact one_case htf hb (Ne.symm hxy) (Ne.symm hxz) hyz hs
  by_cases hy1 : y = 1
  · subst hy1
    exact one_case htf hb hx1 (Ne.symm hyz) hxz (by rw [hs]; exact Finset.insert_comm _ _ _)
  by_cases hz1 : z = 1
  · subst hz1
    exact one_case htf hb hx1 hy1 hxy (by rw [hs]; ext; simp; tauto)
  have hc := coeff9 hb hxy hxz hyz hs
  have hmem : ∀ w, b.coeff w ≠ 0 ↔ w = x ∨ w = y ∨ w = z := by
    intro w
    rw [← Finsupp.mem_support_iff, hs]
    simp
  apply no_three htf hx1 hy1 hz1
  · by_contra hn
    simp only [not_or] at hn
    apply (hmem x).2 (Or.inl rfl)
    rw [hc x]
    simp [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, hx1, hy1, hz1]
  · by_contra hn
    simp only [not_or] at hn
    apply (hmem y).2 (Or.inr (Or.inl rfl))
    rw [hc y]
    simp [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, hx1, hy1, hz1]
  · by_contra hn
    simp only [not_or] at hn
    apply (hmem z).2 (Or.inr (Or.inr rfl))
    rw [hc z]
    simp [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, hx1, hy1, hz1]



/-- An element that is a product of exactly one pair of support elements and lies outside the
support contradicts idempotency. -/
private lemma uniq_contra {K : Type} [Field K] {b : MonoidAlgebra K G} (hb : IsIdempotentElem b)
    {u v : G} (hu : u ∈ b.coeff.support) (hv : v ∈ b.coeff.support)
    (hw : u * v ∉ b.coeff.support) (h : UniqueMul b.coeff.support b.coeff.support u v) :
    False := by
  have e := MonoidAlgebra.coeff_mul_mul_of_uniqueMul h
  rw [hb.eq, Finsupp.notMem_support_iff.mp hw] at e
  exact mul_ne_zero (Finsupp.mem_support_iff.mp hu) (Finsupp.mem_support_iff.mp hv) e.symm

open scoped Classical in
/-- Support `{1, a, a⁻¹, d}`: the element `a * a` must have a second representation. -/
private lemma sq_case {K : Type} [Field K] (htf : Monoid.IsTorsionFree G)
    {b : MonoidAlgebra K G} (hb : IsIdempotentElem b) {a d : G} (ha : a ≠ 1)
    (hda : d ≠ a) (hs : b.coeff.support = {1, a, a⁻¹, d}) :
    d = a * a ∨ d = a * a * a ∨ d * d = a * a := by
  by_contra hn
  simp only [not_or] at hn
  obtain ⟨h2, h3, hdd⟩ := hn
  have hpow : ∀ n : ℤ, n ≠ 0 → a ^ n ≠ 1 := fun n hn h => ha (tfz htf hn h)
  apply uniq_contra hb (u := a) (v := a) (by rw [hs]; simp) (by rw [hs]; simp)
  · rw [hs]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => sq_ne htf ha h, fun h => ha (mul_left_cancel (h.trans (mul_one a).symm)),
      fun h => ha (tf1 htf (n := 3) (by norm_num) (by rw [pow_succ, pow_two, h, inv_mul_cancel])),
      fun h => h2 h.symm⟩
  · intro p q hp hq h
    rw [hs] at hp hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨rfl, rfl⟩
      | exact (h2 (by simpa using h)).elim
      | exact (hda (mul_left_cancel h)).elim
      | exact (hda (mul_right_cancel h)).elim
      | exact (h3 ((inv_mul_eq_iff_eq_mul.mp h).trans (mul_assoc _ _ _).symm)).elim
      | exact (h3 (mul_inv_eq_iff_eq_mul.mp h)).elim
      | exact (hdd h).elim
      | (have e := mul_inv_eq_one.mpr h
         group at e
         exact (hpow _ (by norm_num) e).elim)

/-- **No idempotent with support of size `4` containing `1`.** -/
private lemma no_support_four_one {K : Type} [Field K] (htf : Monoid.IsTorsionFree G)
    {b : MonoidAlgebra K G} (hb : IsIdempotentElem b) (h4 : b.coeff.support.card = 4)
    (h1 : b.coeff 1 ≠ 0) : False := by
  classical
  have h1S : (1 : G) ∈ b.coeff.support := Finsupp.mem_support_iff.mpr h1
  by_cases hc : b.coeff 1 = 1
  · -- `1 - b` is an idempotent with support of size `3`
    have hsupp : (1 - b).coeff.support = b.coeff.support.erase 1 := by
      ext g
      simp only [Finsupp.mem_support_iff, Finset.mem_erase, MonoidAlgebra.coeff_sub,
        Finsupp.sub_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hg : g = 1
      · subst hg
        simp [hc]
      · simp [Ne.symm hg, hg]
    apply no_support_three htf hb.one_sub
    rw [hsupp, Finset.card_erase_of_mem h1S, h4]
  -- some nontrivial `p` has `p⁻¹` in the support, since the coefficient of `1` is not `c₁ ^ 2`
  have hex : ∃ p ∈ b.coeff.support, p ≠ 1 ∧ p⁻¹ ∈ b.coeff.support := by
    by_contra hn
    apply hc
    have e := MonoidAlgebra.coeff_mul_mul_of_uniqueMul (f := b) (g := b) (a0 := 1) (b0 := 1)
      (by
        intro p q hp hq hpq
        rw [mul_one] at hpq
        have hq' : q = p⁻¹ := eq_inv_of_mul_eq_one_right hpq
        by_cases hp1 : p = 1
        · subst hp1
          exact ⟨rfl, by simpa using hq'⟩
        · exact absurd ⟨p, hp, hp1, hq' ▸ hq⟩ hn)
    rw [hb.eq, mul_one] at e
    exact mul_left_cancel₀ h1 (by rw [mul_one]; exact e.symm)
  obtain ⟨a, haS, ha1, haiS⟩ := hex
  have hai1 : a⁻¹ ≠ 1 := inv_ne_one.mpr ha1
  have haai : a ≠ a⁻¹ := fun h => sq_ne htf ha1 (by nth_rw 2 [h]; exact mul_inv_cancel a)
  set T : Finset G := {1, a, a⁻¹} with hT
  have hTS : T ⊆ b.coeff.support := by
    intro g hg
    simp only [hT, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;> assumption
  have hTc : T.card = 3 := by
    rw [hT, Finset.card_eq_three]
    exact ⟨1, a, a⁻¹, Ne.symm ha1, Ne.symm hai1, haai, rfl⟩
  have hd := Finset.card_sdiff_of_subset hTS
  rw [h4, hTc] at hd
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hd
  have hdS : d ∈ b.coeff.support \ T := by rw [hd]; exact Finset.mem_singleton_self d
  rw [Finset.mem_sdiff] at hdS
  have hdT := hdS.2
  simp only [hT, Finset.mem_insert, Finset.mem_singleton, not_or] at hdT
  obtain ⟨hd1, hda, hdai⟩ := hdT
  have hs : b.coeff.support = {1, a, a⁻¹, d} := by
    rw [← Finset.union_sdiff_of_subset hTS, hd, hT]
    ext g
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hs' : b.coeff.support = {1, a⁻¹, a⁻¹⁻¹, d} := by
    rw [hs, inv_inv]
    ext g
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hA := sq_case htf hb ha1 hda hs
  have hB := sq_case htf hb hai1 hdai hs'
  have hpow : ∀ n : ℤ, n ≠ 0 → a ^ n ≠ 1 := fun n hn h => ha1 (tfz htf hn h)
  rcases hA with hA | hA | hA
  · subst hA
    rcases hB with h | h | h <;>
    · have e := mul_inv_eq_one.mpr h
      group at e
      exact hpow _ (by norm_num) e
  · subst hA
    rcases hB with h | h | h <;>
    · have e := mul_inv_eq_one.mpr h
      group at e
      exact hpow _ (by norm_num) e
  · rcases hB with h | h | h
    · subst h
      have e := mul_inv_eq_one.mpr hA
      group at e
      exact hpow _ (by norm_num) e
    · subst h
      have e := mul_inv_eq_one.mpr hA
      group at e
      exact hpow _ (by norm_num) e
    · have e := mul_inv_eq_one.mpr (hA.symm.trans h)
      group at e
      exact hpow _ (by norm_num) e

end

theorem main : H1 → H2 → OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hp K _ hK H _ hfg htf hnu b hb haug h3 htr
  rcases Nat.lt_or_ge b.coeff.support.card 4 with hlt | hge
  · exact (no_support_three htf hb (by omega)).elim
  · rcases Nat.lt_or_ge b.coeff.support.card 5 with hlt5 | hge5
    · have h4 : b.coeff.support.card = 4 := by omega
      by_cases hc : b.coeff 1 = 0
      · exact h1 p hp K hK H hfg htf hnu b hb haug h4 hc
      · exact (no_support_four_one htf hb h4 hc).elim
    · exact h2 p hp K hK H hfg htf hnu b hb haug hge5 htr

end OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H2_R1_H2_R2
