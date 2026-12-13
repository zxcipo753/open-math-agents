import FormalConjectures.Wikipedia.Exponentials

/-!
# A conjugation criterion for four exponentials

An algebraic exponential stays algebraic when its argument is replaced by
the sum or difference with its conjugate. If a row ratio is real, these
two operations preserve the ratio. This reduces that case to logarithms
on the coordinate axes.

For two nonreal ratios the two projected matrices have nonzero opposite
determinants. It suffices to separate the corresponding determinant values
on the two axes, without any conditions on the mixed products.
-/

namespace OMA.R_Exponentials_four_exponentials_conjecture_R2

open Complex
open scoped ComplexConjugate

/-- For a fixed real irrational multiplier, all axis logarithms that
remain logarithms of algebraic numbers span at most one rational line. -/
def H1 : Prop :=
  ∀ r : ℂ, conj r = r → (∀ q : ℚ, r ≠ (q : ℂ)) →
    ∀ u v : ℂ, u ≠ 0 → (conj u = u ∨ conj u = -u) → (conj v = v ∨ conj v = -v) →
    IsAlgebraic ℚ (exp u) → IsAlgebraic ℚ (exp (r * u)) →
    IsAlgebraic ℚ (exp v) → IsAlgebraic ℚ (exp (r * v)) →
    ∃ q : ℚ, v = (q : ℂ) * u

/-- A determinant of real logarithms and a determinant of purely imaginary
logarithms can cancel only if they both vanish. -/
def H2 : Prop :=
  ∀ a b c d e f g h : ℂ,
    (∀ z ∈ ({a, b, c, d} : Set ℂ), conj z = z ∧ IsAlgebraic ℚ (exp z)) →
    (∀ z ∈ ({e, f, g, h} : Set ℂ), conj z = -z ∧ IsAlgebraic ℚ (exp z)) →
    a * d - b * c + (e * h - f * g) = 0 → a * d - b * c = 0

lemma axis_projections {z : ℂ} (hz : IsAlgebraic ℚ (exp z)) :
    (conj (z + conj z) = z + conj z ∧ IsAlgebraic ℚ (exp (z + conj z))) ∧
    (conj (z - conj z) = -(z - conj z) ∧ IsAlgebraic ℚ (exp (z - conj z))) := by
  have hc : IsAlgebraic ℚ (exp (conj z)) := by
    rw [exp_conj]
    exact IsAlgebraic.algHom (Complex.conjAe.toAlgHom.restrictScalars ℚ) hz
  refine ⟨⟨by simp [add_comm], ?_⟩, ⟨by simp, ?_⟩⟩
  · rw [exp_add]
    exact hz.mul hc
  · rw [exp_sub, div_eq_mul_inv]
    exact hz.mul hc.inv

lemma real_ratio (hrig : H1) {r u v : ℂ} (hr : conj r = r)
    (hir : ∀ q : ℚ, r ≠ (q : ℂ)) (hu : u ≠ 0)
    (hu₁ : IsAlgebraic ℚ (exp u)) (hu₂ : IsAlgebraic ℚ (exp (r * u)))
    (hv₁ : IsAlgebraic ℚ (exp v)) (hv₂ : IsAlgebraic ℚ (exp (r * v))) :
    ∃ q : ℚ, v = (q : ℂ) * u := by
  obtain ⟨⟨hup, hup'⟩, ⟨hum, hum'⟩⟩ := axis_projections hu₁
  obtain ⟨⟨_, hrp⟩, ⟨_, hrm⟩⟩ := axis_projections hu₂
  rw [map_mul, hr, ← mul_add] at hrp
  rw [map_mul, hr, ← mul_sub] at hrm
  obtain ⟨a, ha, hax, he, her⟩ :
      ∃ a : ℂ, a ≠ 0 ∧ (conj a = a ∨ conj a = -a) ∧
        IsAlgebraic ℚ (exp a) ∧ IsAlgebraic ℚ (exp (r * a)) := by
    by_cases h : u + conj u = 0
    · have hn : u - conj u ≠ 0 := by
        intro heq
        apply hu
        linear_combination h / 2 + heq / 2
      exact ⟨_, hn, Or.inr hum, hum', hrm⟩
    · exact ⟨_, h, Or.inl hup, hup', hrp⟩
  have line : ∀ z : ℂ, IsAlgebraic ℚ (exp z) → IsAlgebraic ℚ (exp (r * z)) →
      ∃ q : ℚ, z = (q : ℂ) * a := by
    intro z hz hzr
    obtain ⟨⟨hp, hp'⟩, ⟨hm, hm'⟩⟩ := axis_projections hz
    obtain ⟨⟨_, hp''⟩, ⟨_, hm''⟩⟩ := axis_projections hzr
    rw [map_mul, hr, ← mul_add] at hp''
    rw [map_mul, hr, ← mul_sub] at hm''
    obtain ⟨p, ep⟩ := hrig r hr hir a _ ha hax (Or.inl hp) he her hp' hp''
    obtain ⟨m, em⟩ := hrig r hr hir a _ ha hax (Or.inr hm) he her hm' hm''
    refine ⟨(p + m) / 2, ?_⟩
    push_cast
    linear_combination ep / 2 + em / 2
  obtain ⟨p, hp⟩ := line u hu₁ hu₂
  obtain ⟨q, hq⟩ := line v hv₁ hv₂
  have hpn : (p : ℂ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hp
    exact hu hp
  refine ⟨q / p, ?_⟩
  rw [hq, hp, Rat.cast_div, ← mul_assoc, div_mul_cancel₀ _ hpn]

lemma ratio_ne_rat {x : Fin 2 → ℂ} (hx : LinearIndependent ℚ x) (q : ℚ) :
    x 1 / x 0 ≠ (q : ℂ) := by
  intro heq
  have h := (div_eq_iff (hx.ne_zero 0)).mp heq
  have hpair : LinearIndependent ℚ ![x 0, x 1] := by
    have he : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
    rwa [he]
  have hzero : (-q) • x 0 + (1 : ℚ) • x 1 = 0 := by
    rw [neg_smul, one_smul, Rat.smul_def, h, neg_add_cancel]
  exact one_ne_zero (hpair.eq_zero_of_pair hzero).2

lemma projected_determinant (hdet : H2) {w r t : ℂ}
    (hw : IsAlgebraic ℚ (exp w)) (hr : IsAlgebraic ℚ (exp (r * w)))
    (ht : IsAlgebraic ℚ (exp (t * w))) (hrt : IsAlgebraic ℚ (exp (r * t * w))) :
    (r - conj r) * (t - conj t) * w * conj w = 0 := by
  have he := hdet (w + conj w) (r * w + conj (r * w)) (t * w + conj (t * w))
    (r * t * w + conj (r * t * w)) (w - conj w) (r * w - conj (r * w))
    (t * w - conj (t * w)) (r * t * w - conj (r * t * w))
  have hd := he (by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (axis_projections hw).1
      · exact (axis_projections hr).1
      · exact (axis_projections ht).1
      · exact (axis_projections hrt).1)
    (by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (axis_projections hw).2
      · exact (axis_projections hr).2
      · exact (axis_projections ht).2
      · exact (axis_projections hrt).2)
    (by simp only [map_mul]; ring)
  simp only [map_mul] at hd
  linear_combination hd

theorem main : H1 → H2 → type_of% @Exponentials.four_exponentials_conjecture := by
  intro hrig hdet x y hx hy
  by_contra! hall
  let r := x 1 / x 0
  let t := y 1 / y 0
  let w := x 0 * y 0
  have hx0 := hx.ne_zero 0
  have hy0 := hy.ne_zero 0
  have hn : w ≠ 0 := mul_ne_zero hx0 hy0
  have hw : IsAlgebraic ℚ (exp w) := not_not.mp (hall 0 0)
  have hr : IsAlgebraic ℚ (exp (r * w)) := by
    rw [show r * w = x 1 * y 0 by unfold r w; field_simp]
    exact not_not.mp (hall 1 0)
  have ht : IsAlgebraic ℚ (exp (t * w)) := by
    rw [show t * w = x 0 * y 1 by unfold t w; field_simp]
    exact not_not.mp (hall 0 1)
  have hrt : IsAlgebraic ℚ (exp (r * t * w)) := by
    rw [show r * t * w = x 1 * y 1 by unfold r t w; field_simp]
    exact not_not.mp (hall 1 1)
  have h := projected_determinant hdet hw hr ht hrt
  have hcn : conj w ≠ 0 := by simpa
  have hprod := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hcn)).resolve_right hn
  rcases mul_eq_zero.mp hprod with hreal | hreal
  · rw [mul_assoc] at hrt
    obtain ⟨q, hq⟩ := real_ratio hrig (sub_eq_zero.mp hreal).symm
      (ratio_ne_rat hx) hn hw hr ht hrt
    exact ratio_ne_rat hy q (mul_right_cancel₀ hn hq)
  · rw [mul_comm r t, mul_assoc] at hrt
    obtain ⟨q, hq⟩ := real_ratio hrig (sub_eq_zero.mp hreal).symm
      (ratio_ne_rat hy) hn hw ht hr hrt
    exact ratio_ne_rat hx q (mul_right_cancel₀ hn hq)

end OMA.R_Exponentials_four_exponentials_conjecture_R2
