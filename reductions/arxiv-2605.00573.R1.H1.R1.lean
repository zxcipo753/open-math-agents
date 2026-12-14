import OMAReductions.R_arxiv_2605_00573_R1

/-!
Parametrize the two right triangles sharing the diagonal of one face.
The two remaining face tests become simultaneous square values of
bihomogeneous forms in two reduced slopes.
-/

namespace OMA.R_arxiv_2605_00573_R1_H1_R1

open OMA.S_arxiv_2605_00573 OMA.R_arxiv_2605_00573_R1

/-- A reduced half-angle parameter, with the order of the legs prescribed. -/
def H1 : Prop :=
  ∀ x y d : ℕ, 0 < x → 0 < y → x^2 + y^2 = d^2 →
    ∃ i j : ℕ, 0 < j ∧ j < i ∧ i.Coprime j ∧
      x * w i j = d * u i j ∧ y * w i j = d * v i j

/-- Simultaneous integral square obstruction for the two remaining faces. -/
def H2 : Prop :=
  ∀ i j s t : ℕ, 0 < j → j < i → i.Coprime j → 0 < t → t < s → s.Coprime t →
    IsSquare ((u i j * w s t)^2 + (v i j * u s t)^2) →
    ¬ IsSquare ((u i j * w s t)^2 + (v i j * v s t)^2)

/-- Cancel the common denominator in an integral square test. -/
private lemma cancelSquare (d z : ℕ) (hd : 0 < d) (h : IsSquare (d^2 * z)) :
    IsSquare z := by
  obtain ⟨r, hr⟩ := h
  rw [← sq] at hr
  obtain ⟨k, hk⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show d^2 ∣ r^2 from ⟨z, hr.symm⟩)
  refine ⟨k, Nat.eq_of_mul_eq_mul_left (pow_pos hd 2) ?_⟩
  rw [hr, hk, mul_pow, sq k]

private lemma face {d x y D X Y h : ℕ} (hd : 0 < d)
    (hx : x * D = d * X) (hy : y * D = d * Y) (hh : x^2 + y^2 = h^2) :
    IsSquare (X^2 + Y^2) := by
  apply cancelSquare d _ hd
  refine ⟨h * D, ?_⟩
  rw [mul_add, ← mul_pow, ← mul_pow, ← hx, ← hy, mul_pow, mul_pow, ← add_mul, hh]
  ring

theorem main : H1 → H2 → OMA.R_arxiv_2605_00573_R1.H1 := by
  intro param obstruction a b m n hit r hr
  obtain ⟨hb, ha, hn, hm, _, _, _, _, q, hq⟩ := hit
  let x := u a b * u m n
  let y := v a b * u m n
  let z := u a b * v m n
  let d := Nat.gcd (w a b * u m n) (u a b * v m n) * r
  have hx : 0 < x := Nat.mul_pos (u_pos ha) (u_pos hm)
  have hy : 0 < y := Nat.mul_pos (v_pos hb ha) (u_pos hm)
  have hz : 0 < z := Nat.mul_pos (u_pos ha) (v_pos hn hm)
  have hface : y^2 + z^2 = q^2 := hq.symm
  have hspace : x^2 + q^2 = d^2 := by
    rw [add_comm, ← spaceDiagonalSquared_eq_sq_add_mul_u_sq ha.le hq,
      canonical_decomposition, hr, ← mul_pow]
  have hqpos : 0 < q := by nlinarith
  have hd : 0 < d := by nlinarith
  obtain ⟨i,j,hj,hi,hij,ex,eq⟩ := param x q d hx hqpos hspace
  obtain ⟨s,t,ht,hs,hst,ey,ez⟩ := param y z q hy hz hface
  have lift (l L : ℕ) (hl : l * w s t = q * L) :
      l * (w i j * w s t) = d * (v i j * L) := by
    calc
      _ = (l * w s t) * w i j := by ring
      _ = (q * w i j) * L := by rw [hl]; ring
      _ = _ := by rw [eq]; ring
  have xx : x * (w i j * w s t) = d * (u i j * w s t) := by
    rw [← mul_assoc, ex, mul_assoc]
  apply obstruction i j s t hj hi hij ht hs hst
  · apply face (h := w a b * u m n) hd xx (lift y _ ey)
    dsimp [x,y]
    rw [mul_pow, mul_pow, ← add_mul, pythagorean_u_v_w ha.le, mul_pow]
  · apply face (h := u a b * w m n) hd xx (lift z _ ez)
    dsimp [x,z]
    rw [mul_pow, mul_pow, ← mul_add, pythagorean_u_v_w hm.le, mul_pow]

end OMA.R_arxiv_2605_00573_R1_H1_R1
