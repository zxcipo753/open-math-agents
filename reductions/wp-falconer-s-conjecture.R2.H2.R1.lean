import OMAReductions.R_wp_falconer_s_conjecture_R2

open MeasureTheory Metric Finset
open scoped ENNReal Classical
namespace OMA.R_wp_falconer_s_conjecture_R2_H2_R1

/-!
# From compactly supported measures to integer annuli

At resolution N, push the measure onto half-open unit cells after dilation
by N. The resulting weights obey a box estimate at every integer radius.
The two remaining questions are a finite rounding problem for weights
and a shell count for unweighted lattice sets of prescribed size.

The shell count uses integer arithmetic. The last step puts a disjoint
interval of length 1/N in an arbitrary open neighborhood of the original
distance set for each occupied shell. No consistency between the samples
at different resolutions is required.
-/

/-- Round a fractional distribution on a finite grid to a sparse subset,
with uniform control of all box counts. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ s B : ℝ, (d : ℝ) / 2 < s → 0 < B →
    ∃ c L : ℝ, 0 < c ∧ 0 < L ∧ ∀ N : ℕ, 0 < N →
      ∀ (A : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℝ),
      (∀ a ∈ A, 0 ≤ w a) → (∑ a ∈ A, w a) = 1 →
      (∀ a : Fin d → ℤ, ∀ k : ℕ, 1 ≤ k →
        (∑ b ∈ A.filter fun b => ∀ i, |b i - a i| ≤ (k : ℤ), w b) ≤ B * ((k : ℝ) / N) ^ s) →
      ∃ P ⊆ A, c * (N : ℝ) ^ s ≤ P.card ∧
        ∀ a : Fin d → ℤ, ∀ k : ℕ, 1 ≤ k →
          ((P.filter fun b => ∀ i, |b i - a i| ≤ (k : ℤ)).card : ℝ) ≤ L * (k : ℝ) ^ s

/-- The number of distinct integer parts of lengths grows linearly in
the side length, for thin sets with bounded local counts. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ R : ℕ, 0 < R → ∀ s c L : ℝ, (d : ℝ) / 2 < s → 0 < c → 0 < L →
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 0 < N →
      ∀ P : Finset (Fin d → ℤ), P.card = ⌈c * (N : ℝ) ^ s⌉₊ →
      (∀ a ∈ P, ∀ i, |a i| ≤ ((R * N : ℕ) : ℤ)) →
      (∀ a : Fin d → ℤ, ∀ k : ℕ, 1 ≤ k →
        ((P.filter fun b => ∀ i, |b i - a i| ≤ (k : ℤ)).card : ℝ) ≤ L * (k : ℝ) ^ s) →
      η * N ≤ (((P ×ˢ P).image fun p => Nat.sqrt (∑ i, (p.1 i - p.2 i).natAbs ^ 2)).card : ℝ)

private abbrev Grid (d : ℕ) := Fin d → ℤ
private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d N : ℕ}

private def box (A : Finset (Grid d)) (a : Grid d) (k : ℕ) : Finset (Grid d) :=
  A.filter fun b => ∀ i, |b i - a i| ≤ (k : ℤ)

private def shell (p : Grid d × Grid d) : ℕ :=
  Nat.sqrt (∑ i, (p.1 i - p.2 i).natAbs ^ 2)

private noncomputable def cell (N : ℕ) (x : Space d) : Grid d := fun i => ⌊(N : ℝ) * x i⌋

private noncomputable def point (a : Grid d) : Space d := WithLp.toLp 2 fun i => (a i : ℝ)

theorem cell_meas (N : ℕ) : Measurable (cell (d := d) N) :=
  measurable_pi_iff.mpr fun i =>
    (measurable_const.mul (PiLp.continuous_apply 2 _ i).measurable).floor

theorem cell_error (N : ℕ) (x : Space d) (i : Fin d) :
    |(N : ℝ) * x i - (cell N x i : ℝ)| ≤ 1 := by
  unfold cell
  rw [abs_le]
  constructor <;> linarith [Int.floor_le ((N : ℝ) * x i), Int.lt_floor_add_one ((N : ℝ) * x i)]

theorem dist_sq (x y : Space d) :
    dist x y ^ 2 = ∑ i, (x i - y i) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Real.dist_eq, sq_abs]

theorem scaled_error (hd : 2 ≤ d) (N : ℕ) (x : Space d) (a : Grid d)
    {k : ℝ} (hk : 0 ≤ k) (h : ∀ i, |(cell N x i : ℝ) - a i| ≤ k) :
    dist ((N : ℝ) • x) (point a) ≤ d * (1 + k) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have aux : dist ((N : ℝ) • x) (point a) ^ 2 ≤ (d : ℝ) * (1 + k)^2 := by
    rw [dist_sq]
    refine le_trans (sum_le_card_nsmul _ _ ((1 + k)^2) ?_) ?_
    · intro i _
      change ((N : ℝ) * x i - (a i : ℝ)) ^ 2 ≤ _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub_le _ (cell N x i : ℝ) _).trans
        (add_le_add (cell_error N x i) (h i))) 2
    · simp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact aux.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))

theorem cell_bound {R : ℕ} (hN : 0 < N) {x : Space d}
    (h : ‖x‖ + 1 ≤ (R : ℝ)) (i : Fin d) : |cell N x i| ≤ ((R * N : ℕ) : ℤ) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  have le : |(cell N x i : ℝ)| ≤ (R : ℝ) * N := by
    have he := abs_le.mp (cell_error N x i)
    rw [abs_le] at hx ⊢
    constructor <;> nlinarith
  exact_mod_cast le

theorem cell_finite {R : ℕ} (hN : 0 < N) {S : Set (Space d)}
    (h : ∀ x ∈ S, ‖x‖ + 1 ≤ (R : ℝ)) : (cell N '' S).Finite := by
  apply (Set.finite_Icc (fun _ : Fin d => -((R*N : ℕ) : ℤ)) (fun _ => ((R*N : ℕ) : ℤ))).subset
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨fun i => (abs_le.mp (cell_bound hN (h x hx) i)).1,
    fun i => (abs_le.mp (cell_bound hN (h x hx) i)).2⟩

private noncomputable def weight (μ : Measure (Space d)) (N : ℕ) (a : Grid d) : ℝ :=
  μ.real (cell N ⁻¹' {a})

theorem total (μ : Measure (Space d)) [IsProbabilityMeasure μ] (N : ℕ)
    (A : Finset (Grid d)) :
    (∑ a ∈ A, weight μ N a) = μ.real (cell N ⁻¹' (A : Set (Grid d))) := by
  have e : cell (d := d) N ⁻¹' (A : Set (Grid d)) = ⋃ a ∈ A, cell N ⁻¹' {a} := by
    ext x
    simp
  have dis : (A : Set (Grid d)).PairwiseDisjoint (fun a => cell (d := d) N ⁻¹' {a}) := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr fun _ ha hb => hab (Eq.trans (Eq.symm ha) hb)
  rw [e, measureReal_biUnion_finset dis (fun _ _ => (cell_meas N) (measurableSet_singleton _))]
  rfl

theorem mass_one (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    {A : Finset (Grid d)} (hA : cell N '' μ.support ⊆ (A : Set (Grid d))) :
    (∑ a ∈ A, weight μ N a) = 1 := by
  have sub : μ.support ⊆ cell N ⁻¹' (A : Set (Grid d)) := fun x hx => hA ⟨x, hx, rfl⟩
  have ae := ae_eq_univ.mpr (measure_mono_null (Set.compl_subset_compl.mpr sub)
    (Measure.measure_compl_support (μ := μ)))
  rw [total, measureReal_def, measure_congr ae, measure_univ, ENNReal.toReal_one]

theorem mass_box (hd : 2 ≤ d) (hN : 0 < N) (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    {s C : ℝ} (hC : 0 < C)
    (growth : ∀ x : Space d, ∀ t : ℝ, 0 < t → μ (ball x t) ≤ ENNReal.ofReal (C * t ^ s))
    (A : Finset (Grid d)) (a : Grid d) (k : ℕ) (hk : 1 ≤ k) :
    (∑ b ∈ box A a k, weight μ N b) ≤ C * (3 * (d : ℝ)) ^ s * ((k : ℝ) / N) ^ s := by
  let t := (3 * (d : ℝ)) * ((k : ℝ) / N)
  let y := (N : ℝ)⁻¹ • point a
  have hn : (0 : ℝ) < N := by positivity
  have hp : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ht : 0 < t := by unfold t; positivity
  have sub : cell N ⁻¹' (box A a k : Set (Grid d)) ⊆ ball y t := by
    intro x hx
    have lo : ∀ i, |(cell N x i : ℝ) - a i| ≤ (k : ℝ) := by
      intro i
      exact_mod_cast (mem_filter.mp hx).2 i
    have e := scaled_error hd N x a (Nat.cast_nonneg k) lo
    have ey : (N : ℝ) • y = point a := smul_inv_smul₀ hn.ne' _
    rw [← ey, dist_smul₀, Real.norm_eq_abs, abs_of_pos hn] at e
    rw [mem_ball]
    apply lt_of_mul_lt_mul_left _ hn.le
    have eq : (N : ℝ) * t = 3 * d * k := by unfold t; field_simp
    rw [eq]
    exact lt_of_le_of_lt e (by nlinarith)
  rw [total]
  refine (measureReal_mono (μ := μ) sub).trans ?_
  rw [measureReal_def]
  have m := ENNReal.toReal_mono ENNReal.ofReal_ne_top (growth y t ht)
  rw [ENNReal.toReal_ofReal (by positivity)] at m
  unfold t at m
  rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc] at m
  exact m

/-- The integer square root gives the exact unit shell of the lattice distance. -/
theorem shell_bounds (a b : Grid d) :
    (shell (a,b) : ℝ) ≤ dist (point a) (point b) ∧
    dist (point a) (point b) < (shell (a,b) : ℝ) + 1 := by
  let m := ∑ i, (a i - b i).natAbs ^ 2
  have e : dist (point a) (point b) ^ 2 = (m : ℝ) := by
    rw [dist_sq]
    unfold m
    simp only [point, WithLp.ofLp_toLp, Nat.cast_sum, Nat.cast_pow, Nat.cast_natAbs,
      Int.cast_abs, Int.cast_sub, sq_abs]
  change (m.sqrt : ℝ) ≤ _ ∧ _ < (m.sqrt : ℝ) + 1
  constructor
  · apply le_of_sq_le_sq _ dist_nonneg
    rw [e, sq]
    exact_mod_cast Nat.sqrt_le m
  · by_contra! h
    have hh := pow_le_pow_left₀ (by positivity) h 2
    rw [e, sq] at hh
    exact (not_le_of_gt (Nat.lt_succ_sqrt m)) (by exact_mod_cast hh)

theorem length_error (hd : 2 ≤ d) (N : ℕ) (x y : Space d) :
    |(N : ℝ) * dist x y - dist (point (cell N x)) (point (cell N y))| ≤ 2 * d := by
  have err (z : Space d) : dist ((N : ℝ) • z) (point (cell N z)) ≤ d := by
    simpa using scaled_error hd N z (cell N z) (le_refl (0 : ℝ)) (by simp)
  have e := dist_dist_dist_le ((N : ℝ) • x) ((N : ℝ) • y)
    (point (cell N x)) (point (cell N y))
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N), Real.dist_eq] at e
  exact e.trans (by linarith [err x, err y])

private def interval (N j : ℕ) := Set.Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N)

theorem intervals_volume (hN : 0 < N) (J : Finset ℕ) :
    volume (⋃ j ∈ J, interval N j) = ENNReal.ofReal ((J.card : ℝ) / N) := by
  have hn : (0 : ℝ) < N := by positivity
  have lt (i j : ℕ) (h : i < j) :
      ((i : ℝ) + 1) / N ≤ (j : ℝ) / N :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) hn.le
  have dis : (↑J : Set ℕ).PairwiseDisjoint (interval N) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hi.2.not_ge ((lt i j h).trans hj.1)
    · exact hj.2.not_ge ((lt j i h).trans hi.1)
  have len (j : ℕ) : volume (interval N j) = ENNReal.ofReal (1 / (N : ℝ)) := by
    rw [interval, Real.volume_Ico]
    congr 1
    ring
  rw [measure_biUnion_finset dis (fun _ _ => measurableSet_Ico)]
  simp only [len, sum_const, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), mul_one_div]

theorem near (hd : 2 ≤ d) (hN : 0 < N) {ε : ℝ} (hf : 2 * d + 1 < (N : ℝ) * ε)
    (x y : Space d) :
    interval N (shell (cell N x, cell N y)) ⊆ ball (dist x y) ε := by
  intro z hz
  have hn : (0 : ℝ) < N := by positivity
  have h₁ := (div_le_iff₀ hn).mp hz.1
  have h₂ := (lt_div_iff₀ hn).mp hz.2
  have h₃ := abs_le.mp (length_error hd N x y)
  have h₄ := shell_bounds (cell N x) (cell N y)
  rw [mem_ball, Real.dist_eq, abs_lt]
  constructor <;> apply lt_of_mul_lt_mul_left _ hn.le <;> linarith

theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R2.H2 := by
  intro select count d hd μ prob compact s C hs hC growth
  let D := {r : ℝ | ∃ x ∈ μ.support, ∃ y ∈ μ.support, dist x y = r}
  have hD : IsCompact D := by
    have eq : D = (fun p : Space d × Space d => dist p.1 p.2) '' (μ.support ×ˢ μ.support) := by
      ext r
      constructor
      · rintro ⟨x,hx,y,hy,rfl⟩
        exact ⟨(x,y), ⟨hx,hy⟩, rfl⟩
      · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
        exact ⟨x,hx,y,hy,rfl⟩
    rw [eq]
    exact (compact.prod compact).image continuous_dist
  obtain ⟨M,hM⟩ := compact.isBounded.exists_norm_le
  obtain ⟨R,hR⟩ := exists_nat_gt (max (M + 1) 0)
  have rp : 0 < R := by exact_mod_cast lt_of_le_of_lt (le_max_right _ _) hR
  have bound : ∀ x ∈ μ.support, ‖x‖ + 1 ≤ (R : ℝ) :=
    fun x hx => by linarith [hM x hx, le_max_left (M + 1) 0]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨c,L,hc,hL,choose⟩ := select d hd s (C * (3 * (d : ℝ)) ^ s) hs (by positivity)
  obtain ⟨η,hη,N₀,estimate⟩ := count d hd R rp s c L hs hc hL
  change 0 < volume D
  by_contra! zero
  obtain ⟨U,sub,ho,small⟩ := Set.exists_isOpen_lt_of_lt (μ := volume) D
    (ENNReal.ofReal η) (zero.trans_lt (ENNReal.ofReal_pos.mpr hη))
  obtain ⟨ε,he,cover⟩ := lebesgue_number_lemma_of_metric (c := fun _ : Unit => U)
    hD (fun _ => ho) (fun _ hx => Set.mem_iUnion.mpr ⟨(), sub hx⟩)
  obtain ⟨N,hN⟩ := exists_nat_gt (max (N₀ : ℝ) ((2 * d + 1) / ε))
  have n0 : N₀ < N := by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hN
  have hn : 0 < N := by omega
  have fine := (div_lt_iff₀ he).mp (lt_of_le_of_lt (le_max_right _ _) hN)
  let A := (cell_finite hn bound).toFinset
  have mem (a : Grid d) : a ∈ A ↔ a ∈ cell N '' μ.support := Set.Finite.mem_toFinset _
  obtain ⟨P,hPA,hsize,localCount⟩ := choose N hn A (weight μ N)
    (fun _ _ => ENNReal.toReal_nonneg) (mass_one μ (fun a ha => (mem a).mpr ha))
    (mass_box hd hn μ hC growth A)
  obtain ⟨Q,hQP,hQ⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hsize)
  have source (a : Grid d) (ha : a ∈ Q) : a ∈ cell N '' μ.support :=
    (mem a).mp (hPA (hQP ha))
  have large := estimate N n0.le hn Q hQ (by
    intro a ha i
    obtain ⟨x,hx,rfl⟩ := source a ha
    exact cell_bound hn (bound x hx) i) (by
    intro a k hk
    exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hQP))) (localCount a k hk))
  let J := (Q ×ˢ Q).image shell
  have inside : (⋃ j ∈ J, interval N j) ⊆ U := by
    intro z hz
    obtain ⟨j,hj,hz⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hj
    obtain ⟨x,hx,rfl⟩ := source a (mem_product.mp hp).1
    obtain ⟨y,hy,rfl⟩ := source b (mem_product.mp hp).2
    obtain ⟨_, hb⟩ := cover (dist x y) ⟨x,hx,y,hy,rfl⟩
    exact hb (near hd hn fine x y hz)
  apply small.not_ge
  refine le_trans ?_ (measure_mono inside)
  rw [intervals_volume hn]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity : (0 : ℝ) < N)).mpr large)

end OMA.R_wp_falconer_s_conjecture_R2_H2_R1
