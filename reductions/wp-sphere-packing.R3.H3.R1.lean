import OMAReductions.R_wp_sphere_packing_R3

/-!
# Excluded volume in dimension six from one sequence of integer tori

A maximizer for a large cube must lose at least as many sites as we insert
when a translated cluster replaces the sites it excludes. Integrating this
exchange inequality over the allowed translations charges each old site at
most the volume of the excluded region. The ratio of the side lengths tends
to one, so even a fixed additive loss in the cube estimate disappears.

The two inputs concern a periodic integer packing and a specific rounding
map. The scale n+2 leaves room for the rounding error in six coordinates.
The extra strip of width 2n prevents collisions across a periodic seam.
-/

namespace OMA.R_wp_sphere_packing_R3_H3_R1

open MeasureTheory Set Metric Filter OMA.S_wp_sphere_packing
open scoped Classical Topology

private def fits (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 6))) : Prop :=
  IsSpherePacking 6 (P : Set (EuclideanSpace ℝ (Fin 6))) ∧ ∀ p ∈ P, ∀ i, 0 ≤ p i ∧ p i ≤ n

private theorem maximum (n : ℕ) (hb : ∀ P : Finset (EuclideanSpace ℝ (Fin 6)), fits n P →
    (P.card : ℝ) * (8 * Real.sqrt 3) ≤ ((n : ℝ) + 4)^6) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 6)), fits n P ∧ ∀ Q : Finset (EuclideanSpace ℝ (Fin 6)), fits n Q → Q.card ≤ P.card := by
  let sizes := {k : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 6)), fits n P ∧ P.card = k}
  have ne : sizes.Nonempty := ⟨_, ∅, by simp [fits, IsSpherePacking], rfl⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (((n : ℝ) + 4)^6 / (8 * Real.sqrt 3))
  have bd : BddAbove sizes := by
    refine ⟨m, ?_⟩
    rintro _ ⟨P, hp, rfl⟩
    exact Nat.cast_le (α := ℝ) |>.mp (((le_div_iff₀ (by positivity)).mpr (hb P hp)).trans hm.le)
  obtain ⟨P, hp, he⟩ := Nat.sSup_mem ne bd
  exact ⟨P, hp, fun Q hQ => he.symm ▸ (le_csSup bd (show Q.card ∈ sizes from ⟨Q, hQ, rfl⟩))⟩

private def window (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 6)) :=
  WithLp.ofLp ⁻¹' (Icc (fun _ : Fin 6 => a) (fun _ => b))

private lemma window_volume (a b : ℝ) :
    volume (window a b) = ENNReal.ofReal (b - a) ^ 6 := by
  unfold window
  rw [(PiLp.volume_preserving_ofLp (Fin 6)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]
  simp

private lemma exchange {n : ℕ} {P F : Finset (EuclideanSpace ℝ (Fin 6))} (hp : fits n P)
    (hmax : ∀ Q : Finset (EuclideanSpace ℝ (Fin 6)), fits n Q → Q.card ≤ P.card)
    (hf : IsSpherePacking 6 (F : Set (EuclideanSpace ℝ (Fin 6)))) {D : ℝ} (hd : ∀ x ∈ F, ‖x‖ ≤ D)
    (t : (EuclideanSpace ℝ (Fin 6))) (ht : t ∈ window (D - n) (-D)) :
    F.card ≤ (P.filter fun p => t + p ∈ ⋃ x ∈ F, ball x 2).card := by
  let hit := fun p : (EuclideanSpace ℝ (Fin 6)) => t + p ∈ ⋃ x ∈ F, ball x 2
  let A := P.filter fun p => ¬ hit p
  let B := F.image fun x => x - t
  have cross (p) (hp' : p ∈ A) (q) (hq : q ∈ B) : 2 ≤ dist p q := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    by_contra! h
    apply (Finset.mem_filter.mp hp').2
    refine Set.mem_iUnion₂.mpr ⟨x, hx, ?_⟩
    rw [mem_ball, dist_eq_norm]
    rw [dist_eq_norm] at h
    rwa [show t + p - x = p - (x - t) by abel]
  have dis : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun p ha hb => ?_
    have h := cross p ha p hb
    norm_num at h
  have hfit : fits n (A ∪ B) := by
    constructor
    · intro p hpa q hqa hne
      rcases Finset.mem_union.mp hpa with ha | ha <;>
        rcases Finset.mem_union.mp hqa with hb | hb
      · exact hp.1 p (Finset.mem_filter.mp ha).1 q (Finset.mem_filter.mp hb).1 hne
      · exact cross p ha q hb
      · rw [dist_comm]; exact cross q hb p ha
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        rw [dist_sub_right]
        exact hf x hx y hy (by rintro rfl; exact hne rfl)
    · intro p hpa i
      rcases Finset.mem_union.mp hpa with ha | ha
      · exact hp.2 p (Finset.mem_filter.mp ha).1 i
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      have hx' := (PiLp.norm_apply_le x i).trans (hd x hx)
      rw [Real.norm_eq_abs, abs_le] at hx'
      have hlo : D - n ≤ t i := ht.1 i
      have hhi : t i ≤ -D := ht.2 i
      change 0 ≤ x i - t i ∧ x i - t i ≤ (n : ℝ)
      constructor <;> linarith
  have h := hmax _ hfit
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective F
    (show Function.Injective (fun x : (EuclideanSpace ℝ (Fin 6)) => x - t) from fun _ _ e => sub_left_inj.mp e)] at h
  change F.card ≤ (P.filter hit).card
  have he : (P.filter hit).card + A.card = P.card := Finset.card_filter_add_card_filter_not hit
  omega

/-- Integrate the number of displaced sites, extending it to all translations. -/
private lemma average (P : Finset (EuclideanSpace ℝ (Fin 6))) (U W : Set (EuclideanSpace ℝ (Fin 6)))
    (hu : MeasurableSet U) (hw : MeasurableSet W)
    (huf : volume U ≠ ⊤) (hwf : volume W ≠ ⊤) (m : ℕ)
    (h : ∀ t ∈ W, m ≤ (P.filter fun p => t + p ∈ U).card) :
    volume.real W * m ≤ (P.card : ℝ) * volume.real U := by
  let A := fun p : (EuclideanSpace ℝ (Fin 6)) => (fun t : (EuclideanSpace ℝ (Fin 6)) => t + p) ⁻¹' U
  have meas (p : (EuclideanSpace ℝ (Fin 6))) : MeasurableSet (A p) := hu.preimage (measurable_id.add_const p)
  have vol (p : (EuclideanSpace ℝ (Fin 6))) : volume (A p) = volume U := measure_preimage_add_right volume p U
  let g := fun p : (EuclideanSpace ℝ (Fin 6)) => (A p).indicator (1 : (EuclideanSpace ℝ (Fin 6)) → ℝ)
  have ig : ∀ p ∈ P, Integrable (g p) volume := by
    intro p _
    apply (integrable_indicator_iff (meas p)).mpr
    exact integrableOn_const (by rw [vol]; exact huf)
  have iw : Integrable (W.indicator (fun _ => (m : ℝ))) volume :=
    (integrable_indicator_iff hw).mpr (integrableOn_const hwf)
  have hi := integral_mono iw (integrable_finsetSum P ig) (by
    intro t
    have hsum : ∑ p ∈ P, g p t = ((P.filter fun p => t + p ∈ U).card : ℝ) := by
      simp only [g, A, Set.indicator, Set.mem_preimage, Pi.one_apply]
      exact Finset.sum_boole _ _
    change W.indicator (fun _ => (m : ℝ)) t ≤ ∑ p ∈ P, g p t
    rw [hsum]
    by_cases ht : t ∈ W
    · rw [Set.indicator_of_mem ht]
      exact_mod_cast h t ht
    · rw [Set.indicator_of_notMem ht]
      positivity)
  have each (p : (EuclideanSpace ℝ (Fin 6))) : ∫ t, g p t = volume.real U := by
    rw [show g p = (A p).indicator (1 : (EuclideanSpace ℝ (Fin 6)) → ℝ) by rfl, integral_indicator_one (meas p),
      measureReal_def, vol, measureReal_def]
  rw [integral_indicator hw, setIntegral_const, smul_eq_mul, integral_finsetSum P ig] at hi
  simpa only [each, Finset.sum_const, nsmul_eq_mul] using hi

/-- The integer torus bound at period n(n+4) and minimum distance 2n.
The factor 192 is the square of the target volume per site. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → ∀ S : Finset (Fin 6 → ℤ),
    (∀ a ∈ S, ∀ i, 0 ≤ a i ∧ a i < (n : ℤ) * (n + 4)) →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ k : Fin 6 → ℤ,
      4 * (n : ℤ)^2 ≤ ∑ i, (a i - b i + (n : ℤ) * (n + 4) * k i)^2) →
    192 * S.card^2 ≤ (n + 4)^12

/-- Periodic separation after expanding and rounding two points of the cube. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x y : EuclideanSpace ℝ (Fin 6),
    (∀ i, 0 ≤ x i ∧ x i ≤ n) → (∀ i, 0 ≤ y i ∧ y i ≤ n) → 2 ≤ dist x y →
    ∀ k : Fin 6 → ℤ, 4 * (n : ℤ)^2 ≤
      ∑ i, (⌊((n : ℝ) + 2) * x i⌋ - ⌊((n : ℝ) + 2) * y i⌋ +
        (n : ℤ) * (n + 4) * k i)^2

theorem main : H1 → H2 → OMA.R_wp_sphere_packing_R3.H3 := by
  intro h₁ h₂ F hf _ _
  have hb_all :
      ∀ᶠ n : ℕ in atTop, ∀ P : Finset (EuclideanSpace ℝ (Fin 6)), fits n P →
        (P.card : ℝ) * (8 * Real.sqrt 3) ≤ ((n : ℝ) + 4)^6 := by
    obtain ⟨N, hN⟩ := h₁
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn' P hP
    let f : (EuclideanSpace ℝ (Fin 6)) → Fin 6 → ℤ := fun x i => ⌊((n : ℝ) + 2) * x i⌋
    have sep (x) (hx : x ∈ P) (y) (hy : y ∈ P) (hne : x ≠ y) (k : Fin 6 → ℤ) :
        4 * (n : ℤ)^2 ≤ ∑ i, (f x i - f y i + (n : ℤ) * (n + 4) * k i)^2 :=
      h₂ n hn' x y (hP.2 x hx) (hP.2 y hy) (hP.1 x hx y hy hne) k
    have inj : Set.InjOn f (P : Set (EuclideanSpace ℝ (Fin 6))) := by
      intro x hx y hy he
      by_contra hne
      have h := sep x hx y hy hne 0
      simp [he] at h
      have hnpos : 0 < (n : ℤ) := by omega
      nlinarith
    have h := hN n hn hn' (P.image f) (by
      rintro a ha i
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hx0, hxn⟩ := hP.2 x hx i
      refine ⟨Int.floor_nonneg.mpr (by positivity), ?_⟩
      apply Int.floor_lt.mpr
      push_cast
      have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn'
      nlinarith) (by
      intro a ha b hb hab k
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      exact sep x hx y hy (fun e => hab (congrArg f e)) k)
    rw [Finset.card_image_of_injOn inj] at h
    have hr : 192 * (P.card : ℝ)^2 ≤ ((n : ℝ) + 4)^12 := by exact_mod_cast h
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul]
    change (P.card : ℝ)^2 * (8^2 * 3) ≤ ((n : ℝ) + 4)^12
    linarith

  let U := ⋃ x ∈ F, ball x (2 : ℝ)
  have hu : MeasurableSet U :=
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball).measurableSet
  have huf : volume U ≠ ⊤ := OMA.R_wp_sphere_packing_R3.excluded_finite F
  obtain ⟨D, _, hd⟩ := F.finite_toSet.isBounded.exists_pos_norm_le
  let c := 8 * Real.sqrt 3
  have hc : 0 ≤ c := by unfold c; positivity
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 4) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n : ℕ => ((n : ℝ) - 2 * D) / (n + 4 : ℝ)) atTop (𝓝 1) := by
    have aux := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := 2 * D + 4)).div_atTop hn)
    rw [sub_zero] at aux
    refine aux.congr' (Eventually.of_forall fun n => ?_)
    dsimp
    field_simp
    ring
  have lim' := (lim.pow 6).const_mul ((F.card : ℝ) * c)
  rw [one_pow, mul_one] at lim'
  apply le_of_tendsto lim'
  filter_upwards [hb_all, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2 * D))] with n hb hnD
  obtain ⟨P, hp, hmax⟩ := maximum n hb
  have hw : MeasurableSet (window (D - n) (-D)) :=
    measurableSet_Icc.preimage (PiLp.volume_preserving_ofLp (Fin 6)).measurable
  have a := average P U _ hu hw huf (by rw [window_volume]; finiteness) F.card
    (exchange hp hmax hf hd)
  rw [measureReal_def, window_volume, ENNReal.toReal_pow,
    show -D - (D - (n : ℝ)) = n - 2 * D by ring, ENNReal.toReal_ofReal (sub_nonneg.mpr hnD)] at a
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  change _ ≤ volume.real U * _
  calc
    _ = (((n : ℝ) - 2 * D)^6 * F.card) * c := by ring
    _ ≤ (P.card * volume.real U) * c := mul_le_mul_of_nonneg_right a hc
    _ = volume.real U * (P.card * c) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb P hp) measureReal_nonneg

end OMA.R_wp_sphere_packing_R3_H3_R1
