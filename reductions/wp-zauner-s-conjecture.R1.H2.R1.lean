import OMAReductions.R_wp_zauner_s_conjecture_R1

/-!
# Zauner's conjecture for `d ≥ 3`: the Hesse SIC, and the frame-potential criterion

Reduces `wp-zauner-s-conjecture.R1.H2`: for every `d ≥ 3` there is a unit vector `φ ∈ ℂ^d`
with `|⟨φ, D_c φ⟩|² = 1/(d+1)` for every nonzero Weyl–Heisenberg displacement `c ∈ (ℤ/d)²`.

Proved in this file:

* **Dimension 3.** The Hesse fiducial `φ = (0, 1, -1)/√2` is a SIC fiducial. Writing the overlap
  as a Fourier coefficient, `⟨φ, D_{j,k} φ⟩ = ∑_m conj φ(m+k) φ(m) ω^{mj}`; for `k ≠ 0` a single
  term survives (modulus `1/2`), and for `k = 0`, `j ≠ 0` the overlap is `(ω^j + ω^{2j})/2 = -1/2`.
* **Weyl–Heisenberg Parseval identity.** For every `φ`,
  `∑_{c ∈ (ℤ/d)²} |⟨φ, D_c φ⟩|² = d ‖φ‖⁴`. The overlaps with fixed shift `k` are the discrete
  Fourier transform of the correlation `m ↦ conj φ(m+k) φ(m)`, so Plancherel on `ℤ/d` (orthogonality
  of the characters `ω^{mj}`) collapses the double sum.
* **Frame-potential criterion** (Renes, Blume-Kohout, Scott and Caves). If `‖φ‖ = 1` and the
  frame potential `∑_c |⟨φ, D_c φ⟩|⁴` is at most `2d/(d+1)`, then `φ` is a SIC fiducial. With
  `x_c = |⟨φ, D_c φ⟩|²` for the `d² - 1` nonzero `c`, Parseval gives `∑ x_c = d - 1`, the bound gives
  `∑ x_c² ≤ (d-1)/(d+1)`, and then `∑ (x_c - 1/(d+1))² = ∑ x_c² - (d-1)/(d+1) ≤ 0` forces every
  `x_c = 1/(d+1)`.

Left open:

* `H1`: dimension 4 (an exact fiducial is known, with entries in a real quadratic extension).
* `H2`: every `d ≥ 5` admits a unit vector whose Weyl–Heisenberg frame potential is at most
  `2d/(d+1)`. This replaces the `d² - 1` overlap equations by a single scalar inequality, i.e. a
  global minimization problem whose minimum value is known in advance (the general lower bound is
  `2d/(d+1)`, attained exactly by SIC fiducials).
-/

namespace OMA.R_wp_zauner_s_conjecture_R1_H2_R1

open Complex OMA.S_wp_zauner_s_conjecture

/-- The displacement written with the standard additive character of `ZMod d`. -/
theorem displace_eq_char (d : ℕ) [NeZero d] (j k : ZMod d) (φ : ZMod d → ℂ) (n : ZMod d) :
    displace d j k φ n = ZMod.stdAddChar (j * (n - k)) * φ (n - k) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rfl

/-- The overlap with a displaced copy is a Fourier coefficient of a correlation. -/
theorem herm_displace (d : ℕ) [NeZero d] (j k : ZMod d) (φ : ZMod d → ℂ) :
    herm d φ (displace d j k φ) =
      ∑ m, starRingEnd ℂ (φ (m + k)) * φ m * ZMod.stdAddChar (m * j) := by
  unfold herm
  refine Fintype.sum_equiv (Equiv.subRight k) _ _ (fun n => ?_)
  simp only [Equiv.subRight_apply, displace_eq_char, sub_add_cancel]
  rw [mul_comm j (n - k)]
  ring

/-- Plancherel for the discrete Fourier transform on `ZMod d`. -/
theorem plancherel (d : ℕ) [NeZero d] (a : ZMod d → ℂ) :
    ∑ j, ‖∑ m, a m * ZMod.stdAddChar (m * j)‖ ^ 2 = d * ∑ m, ‖a m‖ ^ 2 := by
  have key : ∀ j : ZMod d, ((‖∑ m, a m * ZMod.stdAddChar (m * j)‖ : ℂ) ^ 2) =
      ∑ m, ∑ m', a m * starRingEnd ℂ (a m') * ZMod.stdAddChar (j * (m - m')) := by
    intro j
    rw [← mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
    rw [(starRingEnd ℂ).map_mul, ← AddChar.map_neg_eq_conj,
      show j * (m - m') = m * j + -(m' * j) by ring, AddChar.map_add_eq_mul]
    ring
  apply Complex.ofReal_injective
  push_cast
  simp_rw [key]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun m _ => Finset.sum_comm).trans ?_
  have orth : ∀ m m' : ZMod d, ∑ j : ZMod d, a m * starRingEnd ℂ (a m') *
      ZMod.stdAddChar (j * (m - m')) = if m = m' then (d : ℂ) * ((‖a m‖ : ℂ) ^ 2) else 0 := by
    intro m m'
    rw [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar d), ZMod.card]
    split_ifs with h1 h2 h2
    · subst h2; rw [mul_conj']; ring
    · exact absurd (sub_eq_zero.mp h1) h2
    · exact absurd (sub_eq_zero.mpr h2) h1
    · simp
  simp_rw [orth, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]

/-- Weyl–Heisenberg Parseval identity: the squared overlaps of `φ` with all of its
displacements sum to `d ‖φ‖⁴`. -/
theorem wh_parseval (d : ℕ) [NeZero d] (φ : ZMod d → ℂ) :
    ∑ c : ZMod d × ZMod d, ‖herm d φ (displace d c.1 c.2 φ)‖ ^ 2 =
      d * (∑ m, ‖φ m‖ ^ 2) ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [herm_displace, plancherel, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  refine Fintype.sum_equiv (Equiv.addLeft m) _ _ (fun k => ?_)
  simp only [Equiv.coe_addLeft, norm_mul, Complex.norm_conj, mul_pow]
  rw [mul_comm]

/-- A unit vector in the coordinates of the statement has `∑ ‖φ m‖² = 1`. -/
theorem sum_norm_sq_of_unit (d : ℕ) [NeZero d] (φ : ZMod d → ℂ) (hφ : herm d φ φ = 1) :
    ∑ m, ‖φ m‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  push_cast
  rw [← hφ]
  unfold herm
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.conj_mul']

/-- The zero displacement is the identity. -/
theorem displace_zero (d : ℕ) [NeZero d] (φ : ZMod d → ℂ) : displace d 0 0 φ = φ := by
  funext n
  rw [displace_eq_char, zero_mul, AddChar.map_zero_eq_one, sub_zero, one_mul]

/-- If finitely many reals have mean `t` and mean square at most `t²`, all equal `t`. -/
theorem eq_of_sum_sq_le {ι : Type} (s : Finset ι) (x : ι → ℝ) (t : ℝ)
    (h1 : ∑ i ∈ s, x i = s.card * t) (h2 : ∑ i ∈ s, x i ^ 2 ≤ s.card * t ^ 2) :
    ∀ i ∈ s, x i = t := by
  have hexp : ∑ i ∈ s, (x i - t) ^ 2 =
      ∑ i ∈ s, x i ^ 2 - 2 * t * ∑ i ∈ s, x i + s.card * t ^ 2 := by
    have e : ∀ i, (x i - t) ^ 2 = x i ^ 2 - 2 * t * x i + t ^ 2 := fun i => by ring
    simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
  have h3 : ∑ i ∈ s, (x i - t) ^ 2 = 0 := by
    apply le_antisymm _ (Finset.sum_nonneg fun i _ => sq_nonneg _)
    rw [hexp, h1]
    nlinarith
  intro i hi
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i - t))).1 h3 i hi
  have h5 := (pow_eq_zero_iff two_ne_zero).1 h4
  linarith


/-- Frame-potential criterion (Renes–Blume-Kohout–Scott–Caves): a unit vector whose
Weyl–Heisenberg frame potential `∑_c |⟨φ, D_c φ⟩|⁴` is at most `2d/(d+1)` is a SIC fiducial. -/
theorem sic_of_frame_potential (d : ℕ) [NeZero d] (φ : ZMod d → ℂ) (hφ : herm d φ φ = 1)
    (hfp : ∑ c : ZMod d × ZMod d, ‖herm d φ (displace d c.1 c.2 φ)‖ ^ 4 ≤
      2 * (d : ℝ) / ((d : ℝ) + 1)) :
    ∀ c : ZMod d × ZMod d, c ≠ (0, 0) →
      ‖herm d φ (displace d c.1 c.2 φ)‖ ^ 2 = 1 / ((d : ℝ) + 1) := by
  set x : ZMod d × ZMod d → ℝ := fun c => ‖herm d φ (displace d c.1 c.2 φ)‖ ^ 2 with hx
  have hd1 : (1 : ℝ) ≤ d := by
    have := NeZero.pos d
    exact_mod_cast this
  have hdpos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hx0 : x (0, 0) = 1 := by
    simp only [hx, displace_zero, hφ, norm_one, one_pow]
  have hsum : ∑ c, x c = d := by
    rw [hx, wh_parseval, sum_norm_sq_of_unit d φ hφ]
    ring
  have hsq : ∑ c, x c ^ 2 ≤ 2 * (d : ℝ) / ((d : ℝ) + 1) := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun c _ => ?_) hfp
    simp only [hx]
    ring
  set s := (Finset.univ : Finset (ZMod d × ZMod d)).erase (0, 0) with hs
  have hcard : (s.card : ℝ) = (d : ℝ) ^ 2 - 1 := by
    rw [hs, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_prod, ZMod.card, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr
        (mul_ne_zero (NeZero.ne d) (NeZero.ne d)))]
    push_cast
    ring
  have hs1 : ∑ c ∈ s, x c = s.card * (1 / ((d : ℝ) + 1)) := by
    have := Finset.add_sum_erase (Finset.univ : Finset (ZMod d × ZMod d)) x (Finset.mem_univ (0, 0))
    rw [hcard]
    rw [← hs, hx0, hsum] at this
    field_simp
    nlinarith
  have hs2 : ∑ c ∈ s, x c ^ 2 ≤ s.card * (1 / ((d : ℝ) + 1)) ^ 2 := by
    have := Finset.add_sum_erase (Finset.univ : Finset (ZMod d × ZMod d)) (fun c => x c ^ 2)
      (Finset.mem_univ (0, 0))
    rw [← hs, hx0] at this
    rw [hcard]
    have h' : ∑ c ∈ s, x c ^ 2 ≤ 2 * (d : ℝ) / ((d : ℝ) + 1) - 1 := by
      simp only [one_pow] at this
      linarith
    refine h'.trans (le_of_eq ?_)
    field_simp
    ring
  intro c hc
  exact eq_of_sum_sq_le s x _ hs1 hs2 c (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩)


/-- Sums over `ZMod 3` have three terms. -/
theorem sum3 (f : ZMod 3 → ℂ) : ∑ m, f m = f 0 + f 1 + f 2 := Fin.sum_univ_three f

/-- For `j ≠ 0` in `ZMod 3`, `ω^j + ω^(2j) = -1`, from orthogonality of characters. -/
theorem char_sum_three (j : ZMod 3) (hj : j ≠ 0) :
    (ZMod.stdAddChar (1 * j) : ℂ) + ZMod.stdAddChar (2 * j) = -1 := by
  have h := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod 3) ℂ)) j
    (ZMod.isPrimitive_stdAddChar 3)
  rw [if_neg hj, Nat.cast_zero, sum3, zero_mul, AddChar.map_zero_eq_one] at h
  linear_combination h

/-- The Hesse fiducial `(0, 1, -1)/√2`. -/
private noncomputable def phi3 : ZMod 3 → ℂ := fun m =>
  if m = 1 then ((Real.sqrt 2)⁻¹ : ℝ) else if m = 2 then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0

theorem a_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num)]
  push_cast; ring

theorem phi3_vals : phi3 0 = 0 ∧ phi3 1 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ∧
    phi3 2 = -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [phi3]
  · rw [if_neg (by decide), if_neg (by decide)]
  · rw [if_pos trivial]
  · rw [if_neg (by decide), if_pos trivial]

theorem phi3_unit : herm 3 phi3 phi3 = 1 := by
  obtain ⟨h0, h1, h2⟩ := phi3_vals
  unfold herm
  rw [sum3, h0, h1, h2]
  simp only [map_zero, zero_mul, zero_add, map_neg, Complex.conj_ofReal, neg_mul_neg, a_sq]
  norm_num

theorem phi3_sic (c : ZMod 3 × ZMod 3) (hc : c ≠ (0, 0)) :
    ‖herm 3 phi3 (displace 3 c.1 c.2 phi3)‖ ^ 2 = 1 / (((3 : ℕ) : ℝ) + 1) := by
  obtain ⟨h0, h1, h2⟩ := phi3_vals
  obtain ⟨j, k⟩ := c
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := (by decide : ∀ k : ZMod 3, k = 0 ∨ k = 1 ∨ k = 2) k
  have e11 : (1 : ZMod 3) + 1 = 2 := by decide
  have e21 : (2 : ZMod 3) + 1 = 0 := by decide
  have e12 : (1 : ZMod 3) + 2 = 0 := by decide
  have e22 : (2 : ZMod 3) + 2 = 1 := by decide
  rw [herm_displace, sum3]
  rcases hk with rfl | rfl | rfl
  · have hj : j ≠ 0 := fun h => hc (by rw [h])
    simp only [add_zero, h0, h1, h2, map_zero, zero_mul, zero_add, map_neg, Complex.conj_ofReal,
      neg_mul_neg, a_sq]
    rw [← mul_add, char_sum_three j hj]
    norm_num
  · simp only [zero_add, e11, e21, h0, h1, h2, map_zero, zero_mul, mul_zero, add_zero,
      map_neg, Complex.conj_ofReal, neg_mul, a_sq]
    rw [norm_neg, norm_mul, AddChar.norm_apply]
    norm_num
  · simp only [zero_add, e12, e22, h0, h1, h2, map_zero, zero_mul, mul_zero, add_zero,
      zero_add, map_neg, Complex.conj_ofReal, mul_neg, a_sq]
    rw [norm_mul, AddChar.norm_apply]
    norm_num
/-- Dimension 3: the Hesse SIC. -/
theorem sic_three : ∃ φ : ZMod 3 → ℂ, herm 3 φ φ = 1 ∧ ∀ c : ZMod 3 × ZMod 3, c ≠ (0, 0) →
    ‖herm 3 φ (displace 3 c.1 c.2 φ)‖ ^ 2 = 1 / (((3 : ℕ) : ℝ) + 1) :=
  ⟨phi3, phi3_unit, phi3_sic⟩

/-- Dimension 4 (an exact fiducial is known). -/
def H1 : Prop :=
  ∃ φ : ZMod 4 → ℂ, herm 4 φ φ = 1 ∧ ∀ c : ZMod 4 × ZMod 4, c ≠ (0, 0) →
    ‖herm 4 φ (displace 4 c.1 c.2 φ)‖ ^ 2 = 1 / (((4 : ℕ) : ℝ) + 1)

/-- For `d ≥ 5`, some unit vector has Weyl–Heisenberg frame potential at most `2d/(d+1)`. -/
def H2 : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∀ [NeZero d], ∃ φ : ZMod d → ℂ, herm d φ φ = 1 ∧
    ∑ c : ZMod d × ZMod d, ‖herm d φ (displace d c.1 c.2 φ)‖ ^ 4 ≤ 2 * (d : ℝ) / ((d : ℝ) + 1)

theorem main : H1 → H2 → OMA.R_wp_zauner_s_conjecture_R1.H2 := by
  intro h1 h2 d hd _
  rcases (by omega : d = 3 ∨ d = 4 ∨ 5 ≤ d) with rfl | rfl | h5
  · exact sic_three
  · exact h1
  · obtain ⟨φ, hφ, hfp⟩ := h2 d h5
    exact ⟨φ, hφ, sic_of_frame_potential d φ hφ hfp⟩

end OMA.R_wp_zauner_s_conjecture_R1_H2_R1
