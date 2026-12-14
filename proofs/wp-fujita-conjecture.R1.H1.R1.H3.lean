import OMAReductions.R_wp_fujita_conjecture_R1_H1_R1

open scoped Topology BigOperators
open Filter MeasureTheory Metric

namespace OMA.P_wp_fujita_conjecture_R1_H1_R1_H3

private noncomputable def torusMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))

private instance isFiniteMeasure_Ioc :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

private instance isFiniteMeasure_torus (n : ℕ) : IsFiniteMeasure (torusMeasure n) := by
  dsimp only [torusMeasure]
  infer_instance

private lemma torusMeasure_univ_toReal (n : ℕ) :
    (torusMeasure n Set.univ).toReal = (2 * Real.pi) ^ n := by
  dsimp only [torusMeasure]
  rw [show (Set.univ : Set (Fin n → ℝ)) = Set.univ.pi (fun _ => Set.univ) by simp,
    Measure.pi_pi]
  simp only [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]

private lemma cauchy_circle_angle {r : ℝ} (hr : 0 < r) {c w : ℂ} (hw : ‖w - c‖ < r)
    {g : ℂ → ℂ} (hcont : ContinuousOn g (closedBall c r))
    (hdiff : ∀ x ∈ ball c r, DifferentiableAt ℂ g x) :
    g w = ((2 * (Real.pi : ℂ))⁻¹) * ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      g (c + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        (1 - (w - c) / ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))⁻¹ := by
  have hmem : w ∈ ball c r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hcauchy := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    Set.countable_empty hmem hcont (fun x hx => hdiff x hx.1)
  rw [← hcauchy, circleIntegral, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  rw [smul_eq_mul, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun
    (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) (2 * Real.pi))) fun θ _ => ?_
  rw [deriv_circleMap, circleMap, circleMap]
  simp only [zero_add, smul_eq_mul]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hexp0 : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hre_norm : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsub_ne : c + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - w ≠ 0 := by
    intro h0
    have heq : w - c = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by linear_combination -h0
    rw [heq, hre_norm] at hw
    exact lt_irrefl r hw
  have h1sub_ne : 1 - (w - c) / ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0 := by
    intro h0
    have heq : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = w - c := by
      have := (sub_eq_zero.mp h0).symm
      rw [div_eq_iff (mul_ne_zero hr0 hexp0), one_mul] at this
      exact this.symm
    rw [← heq, hre_norm] at hw
    exact lt_irrefl r hw
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  field_simp [hr0, hexp0, hsub_ne, h1sub_ne, hpi, hI, h2]
  ring

private lemma cauchy_polydisc : ∀ (n : ℕ) (U : Set (Fin n → ℂ)) (_ : IsOpen U)
    (f : (Fin n → ℂ) → ℂ) (_ : ContinuousOn f U)
    (_ : ∀ z ∈ U, ∀ v : Fin n → ℂ, DifferentiableAt ℂ (fun t : ℂ => f (z + t • v)) 0)
    (z₀ : Fin n → ℂ) (r : ℝ) (_ : 0 < r) (_ : closedBall z₀ r ⊆ U)
    (z : Fin n → ℂ) (_ : z ∈ ball z₀ r),
    f z = ((2 * (Real.pi : ℂ))⁻¹) ^ n * ∫ θ : Fin n → ℝ,
      f (fun j => z₀ j + (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) *
        ∏ j : Fin n, (1 - (z j - z₀ j) / ((r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)))⁻¹
      ∂(torusMeasure n) := by
  intro n
  induction n with
  | zero =>
    intro U _ f _ _ z₀ r _ _ z _
    simp only [pow_zero, one_mul, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rw [show (fun θ : Fin 0 → ℝ => f (fun j => z₀ j + (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I))) =
        fun _ => f z by funext θ; congr 1; funext j; exact Fin.elim0 j]
    rw [MeasureTheory.integral_const, Measure.real, torusMeasure_univ_toReal 0, pow_zero, one_smul]
  | succ n ih =>
    intro U hU f hf_cont hf_diff z₀ r hr hball z hz
    have hz_coord : ∀ j : Fin (n + 1), ‖z j - z₀ j‖ < r := by
      intro j
      have h1 : dist (z j) (z₀ j) ≤ dist z z₀ := dist_le_pi_dist z z₀ j
      have h2 : dist z z₀ < r := Metric.mem_ball.mp hz
      rw [← dist_eq_norm]
      exact lt_of_le_of_lt h1 h2
    -- 1D Cauchy in coordinate 0
    let g0 : ℂ → ℂ := fun t => f (Fin.cons t (Fin.tail z))
    have hmap_mem : ∀ t ∈ closedBall (z₀ 0) r, Fin.cons t (Fin.tail z) ∈ closedBall z₀ r := by
      intro t ht
      rw [Metric.mem_closedBall, dist_pi_le_iff hr.le]
      intro j
      refine Fin.cases ?_ ?_ j
      · simpa [Metric.mem_closedBall] using ht
      · intro i
        simpa [Fin.tail, dist_eq_norm] using (hz_coord i.succ).le
    have hg0_cont : ContinuousOn g0 (closedBall (z₀ 0) r) := by
      refine hf_cont.comp ?_ (fun t ht => hball (hmap_mem t ht))
      refine Continuous.continuousOn ?_
      rw [continuous_pi_iff]
      intro j
      refine Fin.cases ?_ ?_ j
      · exact continuous_id
      · intro i; simpa [Fin.tail] using continuous_const
    have hg0_diff : ∀ t ∈ ball (z₀ 0) r, DifferentiableAt ℂ g0 t := by
      intro t ht
      have hmemU : Fin.cons t (Fin.tail z) ∈ U :=
        hball (hmap_mem t (ball_subset_closedBall ht))
      have hd := hf_diff (Fin.cons t (Fin.tail z)) hmemU (Pi.single 0 1)
      have heq : (fun s : ℂ => g0 (t + s)) = fun s : ℂ => f (Fin.cons t (Fin.tail z) + s • Pi.single 0 1) := by
        funext s
        dsimp only [g0]
        congr 1
        funext j
        refine Fin.cases ?_ ?_ j
        · simp [Pi.single_eq_same]
        · intro i; simp
      have hd' : DifferentiableAt ℂ (fun s : ℂ => g0 (t + s)) 0 := by rwa [heq]
      have hcomp : DifferentiableAt ℂ ((fun s : ℂ => g0 (t + s)) ∘ (fun x : ℂ => x - t)) t :=
        DifferentiableAt.comp (f := fun x : ℂ => x - t) (g := fun s : ℂ => g0 (t + s)) t
          (by simpa using hd') (by fun_prop)
      have hfun : ((fun s : ℂ => g0 (t + s)) ∘ fun x : ℂ => x - t) = g0 := by
        funext x
        simp [add_sub_cancel]
      rwa [hfun] at hcomp
    have hstep0 : f z = ((2 * (Real.pi : ℂ))⁻¹) * ∫ θ₀ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        f (Fin.cons (z₀ 0 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) (Fin.tail z)) *
          (1 - (z 0 - z₀ 0) / ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)))⁻¹ := by
      have h := cauchy_circle_angle hr (hz_coord 0) hg0_cont hg0_diff
      simpa [g0, Fin.cons_self_tail] using h
    -- Apply IH for each θ₀ on the tail coordinates
    have htail_eq : ∀ θ₀ : ℝ,
        f (Fin.cons (z₀ 0 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) (Fin.tail z)) =
        ((2 * (Real.pi : ℂ))⁻¹) ^ n * ∫ θ' : Fin n → ℝ,
          f (Fin.cons (z₀ 0 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))
              (fun j => z₀ j.succ + (r : ℂ) * Complex.exp ((θ' j : ℂ) * Complex.I))) *
            ∏ j : Fin n, (1 - (z j.succ - z₀ j.succ) / ((r : ℂ) * Complex.exp ((θ' j : ℂ) * Complex.I)))⁻¹
          ∂(torusMeasure n) := by
      intro θ₀
      let w₀ : ℂ := z₀ 0 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)
      let ins : (Fin n → ℂ) → (Fin (n + 1) → ℂ) := fun y => Fin.cons w₀ y
      have hins_cont : Continuous ins := by
        rw [continuous_pi_iff]
        intro j
        refine Fin.cases ?_ ?_ j
        · simpa [ins] using continuous_const
        · intro i; simpa [ins] using continuous_apply i
      let U' : Set (Fin n → ℂ) := ins ⁻¹' U
      have hU' : IsOpen U' := hU.preimage hins_cont
      have hball' : closedBall (Fin.tail z₀) r ⊆ U' := by
        intro y hy
        apply hball
        rw [Metric.mem_closedBall, dist_pi_le_iff hr.le]
        intro j
        refine Fin.cases ?_ ?_ j
        · simp [ins, w₀, dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg hr.le,
            Complex.norm_exp_ofReal_mul_I]
        · intro i
          have h1 := (dist_pi_le_iff hr.le).mp (Metric.mem_closedBall.mp hy) i
          simpa [ins, Fin.tail] using h1
      have hcont' : ContinuousOn (f ∘ ins) U' := hf_cont.comp hins_cont.continuousOn (fun _ hx => hx)
      have hdiff' : ∀ y ∈ U', ∀ v : Fin n → ℂ, DifferentiableAt ℂ (fun t : ℂ => (f ∘ ins) (y + t • v)) 0 := by
        intro y hy v
        have heq : (fun t : ℂ => (f ∘ ins) (y + t • v)) =
            fun t : ℂ => f (ins y + t • Fin.cons 0 v) := by
          funext t
          dsimp only [Function.comp, ins]
          congr 1
          funext j
          refine Fin.cases ?_ ?_ j <;> simp
        rw [heq]
        exact hf_diff (ins y) hy (Fin.cons 0 v)
      have hz' : Fin.tail z ∈ ball (Fin.tail z₀) r := by
        rw [Metric.mem_ball, dist_pi_lt_iff hr]
        intro i
        simpa [Fin.tail, dist_eq_norm] using hz_coord i.succ
      exact ih U' hU' (f ∘ ins) hcont' hdiff' (Fin.tail z₀) r hr hball' (Fin.tail z) hz'
    -- Combine the outer integral over θ₀ and inner integral over θ' via Fubini + piFinSuccAbove
    let F : (Fin (n + 1) → ℝ) → ℂ := fun θ =>
      f (fun j => z₀ j + (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) *
        ∏ j : Fin (n + 1), (1 - (z j - z₀ j) / ((r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)))⁻¹
    have hF_cont : Continuous F := by
      have harg_cont : Continuous (fun θ : Fin (n + 1) → ℝ =>
          fun j : Fin (n + 1) => z₀ j + (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) := by
        rw [continuous_pi_iff]
        intro j
        exact continuous_const.add (continuous_const.mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const)))
      have hf_comp : Continuous (fun θ : Fin (n + 1) → ℝ =>
          f (fun j => z₀ j + (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I))) := by
        refine hf_cont.comp_continuous harg_cont fun θ => hball ?_
        rw [Metric.mem_closedBall, dist_pi_le_iff hr.le]
        intro j
        simp [dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I]
      refine hf_comp.mul ?_
      refine continuous_finsetProd _ fun j _ => ?_
      refine Continuous.inv₀ ?_ ?_
      · refine continuous_const.sub (continuous_const.div ?_ ?_)
        · exact continuous_const.mul
            (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const))
        · intro θ
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
      · intro θ h0
        have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
        have hexp0 : Complex.exp ((θ j : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
        have heq : (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I) = z j - z₀ j := by
          have := (sub_eq_zero.mp h0).symm
          rw [div_eq_iff (mul_ne_zero hr0 hexp0), one_mul] at this
          exact this.symm
        have hnorm : ‖z j - z₀ j‖ = r := by
          rw [← heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (hz_coord j).ne hnorm
    -- Continuous function on compact box [0, 2π]^(n+1) is bounded and integrable on torusMeasure (n+1)
    let box : Set (Fin (n + 1) → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) (2 * Real.pi)
    have hbox_comp : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨M, hM⟩ := hbox_comp.exists_bound_of_continuousOn hF_cont.continuousOn
    have hF_ae : ∀ᵐ θ ∂(torusMeasure (n + 1)), θ ∈ box := by
      have hmeas : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
      rw [ae_iff]
      have hsub : boxᶜ ⊆ (Set.univ.pi fun _ : Fin (n + 1) => Set.Ioc (0 : ℝ) (2 * Real.pi))ᶜ := by
        intro θ hθ hmem
        apply hθ
        intro j _
        exact Set.Ioc_subset_Icc_self (hmem j trivial)
      refine measure_mono_null hsub ?_
      have hpi : torusMeasure (n + 1) (Set.univ.pi fun _ : Fin (n + 1) => Set.Ioc (0 : ℝ) (2 * Real.pi)) =
          torusMeasure (n + 1) Set.univ := by
        dsimp only [torusMeasure]
        rw [Measure.pi_pi]
        rw [show (Set.univ : Set (Fin (n + 1) → ℝ)) = Set.univ.pi (fun _ => Set.univ) by simp,
          Measure.pi_pi]
        congr 1; funext j
        rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_self, Measure.restrict_apply_univ]
      rw [measure_compl (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) (measure_ne_top _ _), hpi, tsub_self]
    have hF_int : Integrable F (torusMeasure (n + 1)) := by
      refine Integrable.of_bound hF_cont.aestronglyMeasurable M ?_
      filter_upwards [hF_ae] with θ hθ
      exact hM θ hθ
    -- Now equate the iterated integral with the (n+1)-fold integral via measurePreserving_piFinSuccAbove
    let μ0 : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp : MeasurePreserving e (torusMeasure (n + 1)) (μ0.prod (torusMeasure n)) := by
      simpa [torusMeasure, μ0, e] using
        MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (n + 1) => (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) 0
    have hF_int_prod : Integrable (F ∘ e.symm) (μ0.prod (torusMeasure n)) := by
      exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF_int
    have hcomp_eq : ∫ θ : Fin (n + 1) → ℝ, F θ ∂(torusMeasure (n + 1)) =
        ∫ p : ℝ × (Fin n → ℝ), F (e.symm p) ∂(μ0.prod (torusMeasure n)) := by
      have h1 := hmp.integral_comp e.measurableEmbedding (F ∘ e.symm)
      simpa [Function.comp] using h1
    rw [hstep0]
    simp_rw [htail_eq]
    have hpull :
        ((2 * (Real.pi : ℂ))⁻¹) * ∫ θ₀ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          (((2 * (Real.pi : ℂ))⁻¹) ^ n * ∫ θ' : Fin n → ℝ,
            f (Fin.cons (z₀ 0 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))
                (fun j => z₀ j.succ + (r : ℂ) * Complex.exp ((θ' j : ℂ) * Complex.I))) *
              ∏ j : Fin n, (1 - (z j.succ - z₀ j.succ) / ((r : ℂ) * Complex.exp ((θ' j : ℂ) * Complex.I)))⁻¹
            ∂(torusMeasure n)) *
            (1 - (z 0 - z₀ 0) / ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)))⁻¹
        = ((2 * (Real.pi : ℂ))⁻¹) ^ (n + 1) *
          ∫ θ₀ : ℝ, ∫ θ' : Fin n → ℝ, F (e.symm (θ₀, θ')) ∂(torusMeasure n) ∂μ0 := by
      rw [pow_succ', mul_assoc]
      congr 1
      change ∫ θ₀ : ℝ, _ ∂μ0 = ((2 * (Real.pi : ℂ))⁻¹) ^ n * ∫ θ₀ : ℝ, _ ∂μ0
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ₀ => ?_)
      dsimp only
      rw [mul_assoc, ← MeasureTheory.integral_mul_const]
      congr 1
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ' => ?_)
      have he0 : e.symm (θ₀, θ') 0 = θ₀ := by simp [e]
      have hesucc : ∀ j : Fin n, e.symm (θ₀, θ') j.succ = θ' j := fun j => by simp [e]
      have harg : (fun j : Fin (n + 1) => z₀ j + (r : ℂ) * Complex.exp ((e.symm (θ₀, θ') j : ℂ) * Complex.I)) =
          Fin.cons (z₀ 0 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))
            (fun j => z₀ j.succ + (r : ℂ) * Complex.exp ((θ' j : ℂ) * Complex.I)) := by
        funext j
        refine Fin.cases ?_ ?_ j
        · simp [he0]
        · intro i; simp [hesucc i]
      dsimp only [F]
      rw [harg, Fin.prod_univ_succ]
      simp_rw [he0, hesucc]
      ring
    have : IsFiniteMeasure μ0 := isFiniteMeasure_Ioc
    have hprod : ∫ p : ℝ × (Fin n → ℝ), F (e.symm p) ∂(μ0.prod (torusMeasure n)) =
        ∫ θ₀ : ℝ, ∫ θ' : Fin n → ℝ, F (e.symm (θ₀, θ')) ∂(torusMeasure n) ∂μ0 :=
      MeasureTheory.integral_prod (F ∘ e.symm) hF_int_prod
    rw [hpull, ← hprod, ← hcomp_eq]

-- Multi-index set of total degree k in Fin n → ℕ
private def degSet (n k : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (k + 1)).filter fun α => ∑ j, α j = k

private lemma mem_degSet {n k : ℕ} {α : Fin n → ℕ} :
    α ∈ degSet n k ↔ ∑ j, α j = k := by
  simp only [degSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun j => ?_, h⟩
    have hle : α j ≤ ∑ i, α i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

private lemma card_degSet_le (n k : ℕ) : (degSet n k).card ≤ n ^ k := by
  let countOf : (Fin k → Fin n) → (Fin n → ℕ) := fun f j => (Finset.univ.filter fun m => f m = j).card
  have hsub : degSet n k ⊆ Finset.univ.image countOf := by
    intro α hα
    have hsum : ∑ j, α j = k := mem_degSet.mp hα
    have hcard : Fintype.card (Σ j : Fin n, Fin (α j)) = k := by
      simp [Fintype.card_sigma, hsum]
    let e : (Σ j : Fin n, Fin (α j)) ≃ Fin k := Fintype.equivFinOfCardEq hcard
    rw [Finset.mem_image]
    refine ⟨fun m => (e.symm m).1, Finset.mem_univ _, ?_⟩
    funext j
    dsimp only [countOf]
    have hbij : (Finset.univ.filter fun m : Fin k => (e.symm m).1 = j).card = α j := by
      have h1 : Finset.univ.filter (fun m : Fin k => (e.symm m).1 = j) =
          Finset.univ.image (fun b : Fin (α j) => e ⟨j, b⟩) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hm
          refine ⟨cast (congrArg (fun i => Fin (α i)) hm) (e.symm m).2, ?_⟩
          have hpair : (⟨j, cast (congrArg (fun i => Fin (α i)) hm) (e.symm m).2⟩ : Σ i : Fin n, Fin (α i)) = e.symm m :=
            Sigma.ext hm.symm (cast_heq _ _)
          rw [hpair, Equiv.apply_symm_apply]
        · rintro ⟨b, rfl⟩
          simp
      rw [h1, Finset.card_image_of_injective _ (fun b₁ b₂ h => by
        have := e.injective h
        simpa using this), Finset.card_univ, Fintype.card_fin]
    exact hbij
  calc
    (degSet n k).card ≤ (Finset.univ.image countOf).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin k → Fin n)).card := Finset.card_image_le
    _ = n ^ k := by simp

private lemma sum_degSet_succ {R : Type*} [CommSemiring R] (n k : ℕ) (u : Fin (n + 1) → R) :
    ∑ α ∈ degSet (n + 1) k, ∏ j : Fin (n + 1), u j ^ α j =
      ∑ a ∈ Finset.range (k + 1), u 0 ^ a * ∑ β ∈ degSet n (k - a), ∏ j : Fin n, u j.succ ^ β j := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun α _ => ⟨α 0, fun j => α j.succ⟩) ?_ ?_ ?_ ?_
  · intro α hα
    have hsum : ∑ j, α j = k := mem_degSet.mp hα
    rw [Fin.sum_univ_succ] at hsum
    simp only [Finset.mem_sigma, Finset.mem_range, mem_degSet]
    exact ⟨by omega, by omega⟩
  · intro α₁ _ α₂ _ h
    simp only [Sigma.mk.inj_iff] at h
    rcases h with ⟨h0, htail⟩
    have htail' : (fun j : Fin n => α₁ j.succ) = fun j : Fin n => α₂ j.succ := eq_of_heq htail
    funext j
    refine Fin.cases h0 (fun i => congrFun htail' i) j
  · rintro ⟨a, β⟩ hmem
    simp only [Finset.mem_sigma, Finset.mem_range, mem_degSet] at hmem
    refine ⟨Fin.cons a β, ?_, ?_⟩
    · rw [mem_degSet, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega
    · simp
  · intro α _
    rw [Fin.prod_univ_succ]

private lemma hasSum_degSet_norm (n : ℕ) (u : Fin n → ℝ) (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j < 1) :
    HasSum (fun k : ℕ => ∑ α ∈ degSet n k, ∏ j : Fin n, u j ^ α j) (∏ j : Fin n, (1 - u j)⁻¹) := by
  induction n with
  | zero =>
    have hfun : (fun k : ℕ => ∑ α ∈ degSet 0 k, ∏ j : Fin 0, u j ^ α j) = fun k => if k = 0 then 1 else 0 := by
      funext k
      cases k with
      | zero =>
        have hset : degSet 0 0 = {Fin.elim0} := by
          ext α; simp [mem_degSet, Subsingleton.elim α Fin.elim0]
        simp [hset]
      | succ k =>
        have hset : degSet 0 (k + 1) = ∅ := by
          ext α; simp [mem_degSet]
        simp [hset]
    rw [hfun]
    simpa using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  | succ n ih =>
    have h0 : HasSum (fun m : ℕ => u 0 ^ m) (1 - u 0)⁻¹ :=
      hasSum_geometric_of_lt_one (hu0 0) (hu1 0)
    have htail : HasSum (fun m : ℕ => ∑ β ∈ degSet n m, ∏ j : Fin n, u j.succ ^ β j)
        (∏ j : Fin n, (1 - u j.succ)⁻¹) :=
      ih (fun j => u j.succ) (fun j => hu0 j.succ) (fun j => hu1 j.succ)
    have h0_norm : Summable (fun m : ℕ => ‖u 0 ^ m‖) := by
      have : (fun m : ℕ => ‖u 0 ^ m‖) = fun m : ℕ => u 0 ^ m := by
        funext m; rw [Real.norm_of_nonneg (pow_nonneg (hu0 0) _)]
      rw [this]; exact h0.summable
    have htail_norm : Summable (fun m : ℕ => ‖∑ β ∈ degSet n m, ∏ j : Fin n, u j.succ ^ β j‖) := by
      have : (fun m : ℕ => ‖∑ β ∈ degSet n m, ∏ j : Fin n, u j.succ ^ β j‖) =
          fun m : ℕ => ∑ β ∈ degSet n m, ∏ j : Fin n, u j.succ ^ β j := by
        funext m
        exact Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun j _ => pow_nonneg (hu0 j.succ) _)
      rw [this]; exact htail.summable
    have hmul := hasSum_sum_range_mul_of_summable_norm h0_norm htail_norm
    rw [h0.tsum_eq, htail.tsum_eq] at hmul
    simp_rw [← sum_degSet_succ n _ u] at hmul
    rw [Fin.prod_univ_succ]
    exact hmul

private lemma hasSum_degSet_complex (n : ℕ) (u : Fin n → ℂ) (hu1 : ∀ j, ‖u j‖ < 1) :
    HasSum (fun k : ℕ => ∑ α ∈ degSet n k, ∏ j : Fin n, u j ^ α j) (∏ j : Fin n, (1 - u j)⁻¹) := by
  induction n with
  | zero =>
    have hfun : (fun k : ℕ => ∑ α ∈ degSet 0 k, ∏ j : Fin 0, u j ^ α j) = fun k => if k = 0 then 1 else 0 := by
      funext k
      cases k with
      | zero =>
        have hset : degSet 0 0 = {Fin.elim0} := by
          ext α; simp [mem_degSet, Subsingleton.elim α Fin.elim0]
        simp [hset]
      | succ k =>
        have hset : degSet 0 (k + 1) = ∅ := by
          ext α; simp [mem_degSet]
        simp [hset]
    rw [hfun]
    simpa using hasSum_ite_eq (0 : ℕ) (1 : ℂ)
  | succ n ih =>
    have h0 : HasSum (fun m : ℕ => u 0 ^ m) (1 - u 0)⁻¹ :=
      hasSum_geometric_of_norm_lt_one (hu1 0)
    have htail : HasSum (fun m : ℕ => ∑ β ∈ degSet n m, ∏ j : Fin n, u j.succ ^ β j)
        (∏ j : Fin n, (1 - u j.succ)⁻¹) :=
      ih (fun j => u j.succ) (fun j => hu1 j.succ)
    have h0_norm : Summable (fun m : ℕ => ‖u 0 ^ m‖) := by
      simp_rw [norm_pow]
      exact (hasSum_geometric_of_lt_one (norm_nonneg _) (hu1 0)).summable
    have htail_norm : Summable (fun m : ℕ => ‖∑ β ∈ degSet n m, ∏ j : Fin n, u j.succ ^ β j‖) := by
      have hdom := (hasSum_degSet_norm n (fun j => ‖u j.succ‖) (fun j => norm_nonneg _) (fun j => hu1 j.succ)).summable
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hdom
      calc
        ‖∑ β ∈ degSet n m, ∏ j : Fin n, u j.succ ^ β j‖
            ≤ ∑ β ∈ degSet n m, ‖∏ j : Fin n, u j.succ ^ β j‖ := norm_sum_le _ _
        _ = ∑ β ∈ degSet n m, ∏ j : Fin n, ‖u j.succ‖ ^ β j := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [norm_prod]
          refine Finset.prod_congr rfl fun j _ => norm_pow _ _
    have hmul := hasSum_sum_range_mul_of_summable_norm h0_norm htail_norm
    rw [h0.tsum_eq, htail.tsum_eq] at hmul
    simp_rw [← sum_degSet_succ n _ u] at hmul
    rw [Fin.prod_univ_succ]
    exact hmul

private noncomputable def monoMap {n k : ℕ} (α : Fin n → ℕ) (hα : ∑ j, α j = k) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => Fin n → ℂ) ℂ :=
  let hcard : Fintype.card (Σ j : Fin n, Fin (α j)) = k := by simp [Fintype.card_sigma, hα]
  let e : (Σ j : Fin n, Fin (α j)) ≃ Fin k := Fintype.equivFinOfCardEq hcard
  (ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (1 : ℂ)).compContinuousLinearMap
    fun m : Fin k => ContinuousLinearMap.proj (R := ℂ) (e.symm m).1

private lemma monoMap_apply_const {n k : ℕ} (α : Fin n → ℕ) (hα : ∑ j, α j = k) (h : Fin n → ℂ) :
    monoMap α hα (fun _ => h) = ∏ j : Fin n, h j ^ α j := by
  dsimp only [monoMap]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_one]
  set hcard : Fintype.card (Σ j : Fin n, Fin (α j)) = k := by simp [Fintype.card_sigma, hα]
  set e : (Σ j : Fin n, Fin (α j)) ≃ Fin k := Fintype.equivFinOfCardEq hcard
  rw [e.symm.prod_comp (fun p : (Σ j : Fin n, Fin (α j)) => h p.1)]
  simp [Fintype.prod_sigma]

private lemma norm_monoMap_le {n k : ℕ} (α : Fin n → ℕ) (hα : ∑ j, α j = k) :
    ‖monoMap α hα‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v => ?_
  dsimp only [monoMap]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, mul_one, one_mul, norm_prod]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun m _ => norm_le_pi_norm (v m) _

theorem osgood_lemma (n : ℕ) (U : Set (Fin n → ℂ)) (hU : IsOpen U) (f : (Fin n → ℂ) → ℂ)
    (hf_cont : ContinuousOn f U)
    (hf_diff : ∀ z ∈ U, ∀ v : Fin n → ℂ, DifferentiableAt ℂ (fun t : ℂ => f (z + t • v)) 0) :
    AnalyticOnNhd ℂ f U := by
  intro z₀ hz₀
  obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  set r : ℝ := r0 / 2
  have hr : 0 < r := by positivity
  have hclosed : closedBall z₀ r ⊆ U :=
    Set.Subset.trans (closedBall_subset_ball (by dsimp only [r]; linarith)) hr0_sub
  -- Bound f on closedBall z₀ r
  have hcomp : IsCompact (closedBall z₀ r) := isCompact_closedBall z₀ r
  obtain ⟨M0, hM0⟩ := hcomp.exists_bound_of_continuousOn (hf_cont.mono hclosed)
  set M : ℝ := max M0 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf_bound : ∀ w ∈ closedBall z₀ r, ‖f w‖ ≤ M := fun w hw =>
    (hM0 w hw).trans (le_max_left _ _)
  -- Define Cauchy power series coefficients
  let coeff : (Fin n → ℕ) → ℂ := fun α =>
    ((2 * (Real.pi : ℂ))⁻¹) ^ n * ∫ θ : Fin n → ℝ,
      f (fun j => z₀ j + (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) *
        ∏ j : Fin n, (((r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I))⁻¹) ^ α j
      ∂(torusMeasure n)
  let p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ := fun k =>
    ∑ α ∈ (degSet n k).attach, coeff α.1 • monoMap α.1 (mem_degSet.mp α.2)
  -- Bound each coefficient
  have hcoeff_norm : ∀ (k : ℕ) (α : Fin n → ℕ), ∑ j, α j = k →
      ‖coeff α‖ ≤ M * (r⁻¹) ^ k := by
    intro k α hα
    dsimp only [coeff]
    rw [norm_mul, norm_pow, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have hint_le : ‖∫ θ : Fin n → ℝ,
        f (fun j => z₀ j + (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) *
          ∏ j : Fin n, (((r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I))⁻¹) ^ α j
        ∂(torusMeasure n)‖ ≤ (M * (r⁻¹) ^ k) * (torusMeasure n Set.univ).toReal := by
      refine MeasureTheory.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun θ => ?_)
      rw [norm_mul, norm_prod]
      have hmem : (fun j => z₀ j + (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) ∈ closedBall z₀ r := by
        rw [Metric.mem_closedBall, dist_pi_le_iff hr.le]
        intro j
        simp [dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I]
      have hprod_eq : ∏ j : Fin n, ‖(((r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I))⁻¹) ^ α j‖ = (r⁻¹) ^ k := by
        calc
          ∏ j : Fin n, ‖(((r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I))⁻¹) ^ α j‖
              = ∏ j : Fin n, (r⁻¹) ^ α j := by
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [norm_pow, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          _ = (r⁻¹) ^ (∑ j : Fin n, α j) := Finset.prod_pow_eq_pow_sum _ _ _
          _ = (r⁻¹) ^ k := by rw [hα]
      rw [hprod_eq]
      exact mul_le_mul_of_nonneg_right (hf_bound _ hmem) (by positivity)
    rw [torusMeasure_univ_toReal] at hint_le
    calc
      ((2 * Real.pi)⁻¹) ^ n * ‖∫ θ : Fin n → ℝ, _ ∂(torusMeasure n)‖
          ≤ ((2 * Real.pi)⁻¹) ^ n * ((M * (r⁻¹) ^ k) * (2 * Real.pi) ^ n) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = M * (r⁻¹) ^ k := by
        have hpi : (2 * Real.pi) ^ n ≠ 0 := by positivity
        rw [inv_pow]
        field_simp [hpi]
  -- Radius of convergence ≥ ρ2 := r / (n + 2)
  let ρ2 : NNReal := ⟨r / ((n : ℝ) + 2), by positivity⟩
  have hρ2_pos : (0 : ENNReal) < (ρ2 : ENNReal) := by
    rw [ENNReal.coe_pos]
    exact NNReal.coe_pos.mp (show 0 < r / ((n : ℝ) + 2) by positivity)
  have hρ2_lt_r : (ρ2 : ℝ) < r := by
    change r / ((n : ℝ) + 2) < r
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hrad : (ρ2 : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_bound M fun k => ?_
    have hp_le : ‖p k‖ ≤ (n : ℝ) ^ k * (M * (r⁻¹) ^ k) := by
      calc
        ‖p k‖ ≤ ∑ α ∈ (degSet n k).attach, ‖coeff α.1 • monoMap α.1 (mem_degSet.mp α.2)‖ := norm_sum_le _ _
        _ ≤ ∑ _α ∈ (degSet n k).attach, (M * (r⁻¹) ^ k) := by
          refine Finset.sum_le_sum fun α _ => ?_
          rw [norm_smul]
          calc
            ‖coeff α.1‖ * ‖monoMap α.1 (mem_degSet.mp α.2)‖
                ≤ (M * (r⁻¹) ^ k) * 1 :=
              mul_le_mul (hcoeff_norm k α.1 (mem_degSet.mp α.2)) (norm_monoMap_le _ _)
                (norm_nonneg _) (by positivity)
            _ = M * (r⁻¹) ^ k := mul_one _
        _ = ((degSet n k).card : ℝ) * (M * (r⁻¹) ^ k) := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ k * (M * (r⁻¹) ^ k) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_degSet_le n k
    calc
      ‖p k‖ * (ρ2 : ℝ) ^ k ≤ ((n : ℝ) ^ k * (M * (r⁻¹) ^ k)) * (r / ((n : ℝ) + 2)) ^ k :=
        mul_le_mul_of_nonneg_right hp_le (by positivity)
      _ = M * ((n : ℝ) / ((n : ℝ) + 2)) ^ k := by
        have hr0 : r ≠ 0 := hr.ne'
        have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
        have hmul : (n : ℝ) * r⁻¹ * (r / ((n : ℝ) + 2)) = (n : ℝ) / ((n : ℝ) + 2) := by
          field_simp [hr0, hn2]
        calc
          ((n : ℝ) ^ k * (M * (r⁻¹) ^ k)) * (r / ((n : ℝ) + 2)) ^ k
              = M * ((n : ℝ) * r⁻¹ * (r / ((n : ℝ) + 2))) ^ k := by rw [mul_pow, mul_pow]; ring
          _ = M * ((n : ℝ) / ((n : ℝ) + 2)) ^ k := by rw [hmul]
      _ ≤ M * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
        exact pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; linarith)
      _ = M := mul_one M
  -- Prove HasFPowerSeriesOnBall f p z₀ ρ2
  have hfps : HasFPowerSeriesOnBall f p z₀ (ρ2 : ENNReal) :=
    { r_le := hrad
      r_pos := hρ2_pos
      hasSum := by
        intro h hh
        rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] at hh
        have hh_lt : ‖h‖ < (ρ2 : ℝ) := by
          have : ‖h‖₊ < ρ2 := ENNReal.coe_lt_coe.mp hh
          exact_mod_cast this
        have hh_lt_r : ‖h‖ < r := hh_lt.trans hρ2_lt_r
        have hz_ball : z₀ + h ∈ ball z₀ r := by
          simpa [Metric.mem_ball, dist_eq_norm] using hh_lt_r
        have hcauchy := cauchy_polydisc n U hU f hf_cont hf_diff z₀ r hr hclosed (z₀ + h) hz_ball
        rw [hcauchy]
        -- Rewrite p k (fun _ => h) as integral of k-th homogeneous term
        let term : ℕ → (Fin n → ℝ) → ℂ := fun k θ =>
          f (fun j => z₀ j + (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) *
            ∑ α ∈ degSet n k, ∏ j : Fin n,
              (h j / ((r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I))) ^ α j
        have hpk_eq : ∀ k : ℕ, p k (fun _ => h) =
            ((2 * (Real.pi : ℂ))⁻¹) ^ n * ∫ θ : Fin n → ℝ, term k θ ∂(torusMeasure n) := by
          intro k
          dsimp only [p]
          simp only [sum_apply, smul_apply, smul_eq_mul, monoMap_apply_const]
          dsimp only [coeff]
          have hpull1 : ∑ α ∈ (degSet n k).attach,
              (((2 * (Real.pi : ℂ))⁻¹) ^ n * ∫ θ : Fin n → ℝ,
                f (fun j => z₀ j + (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) *
                  ∏ j : Fin n, (((r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I))⁻¹) ^ α.1 j
                ∂(torusMeasure n)) * ∏ j : Fin n, h j ^ α.1 j =
              ((2 * (Real.pi : ℂ))⁻¹) ^ n * ∑ α ∈ degSet n k,
                ∫ θ : Fin n → ℝ,
                  f (fun j => z₀ j + (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) *
                    ∏ j : Fin n, (h j / ((r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I))) ^ α j
                  ∂(torusMeasure n) := by
            rw [Finset.mul_sum]
            rw [← Finset.sum_attach (degSet n k)]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [mul_assoc, ← MeasureTheory.integral_mul_const]
            congr 1
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
            dsimp only
            rw [mul_assoc, ← Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [← mul_pow, div_eq_inv_mul]
          rw [hpull1]
          congr 1
          have hint_each : ∀ α ∈ degSet n k, Integrable (fun θ : Fin n → ℝ =>
              f (fun j => z₀ j + (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) *
                ∏ j : Fin n, (h j / ((r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I))) ^ α j)
              (torusMeasure n) := by
            intro α _
            have hcont_α : Continuous (fun θ : Fin n → ℝ =>
                f (fun j => z₀ j + (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) *
                  ∏ j : Fin n, (h j / ((r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I))) ^ α j) := by
              have harg_cont : Continuous (fun θ : Fin n → ℝ =>
                  fun j : Fin n => z₀ j + (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) := by
                rw [continuous_pi_iff]
                intro j
                exact continuous_const.add (continuous_const.mul
                  (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const)))
              refine (hf_cont.comp_continuous harg_cont fun θ => hclosed ?_).mul ?_
              · rw [Metric.mem_closedBall, dist_pi_le_iff hr.le]
                intro j
                simp [dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I]
              · refine continuous_finsetProd _ fun j _ => Continuous.pow ?_ _
                refine continuous_const.div ?_ fun θ => mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
                exact continuous_const.mul
                  (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const))
            refine Integrable.of_bound hcont_α.aestronglyMeasurable (M * (‖h‖ / r) ^ k) (Filter.Eventually.of_forall fun θ => ?_)
            rw [norm_mul, norm_prod]
            have hmem : (fun j => z₀ j + (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) ∈ closedBall z₀ r := by
              rw [Metric.mem_closedBall, dist_pi_le_iff hr.le]
              intro j
              simp [dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I]
            have hprod_le : ∏ j : Fin n, ‖(h j / ((r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I))) ^ α j‖ ≤ (‖h‖ / r) ^ k := by
              calc
                ∏ j : Fin n, ‖(h j / ((r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I))) ^ α j‖
                    ≤ ∏ j : Fin n, (‖h‖ / r) ^ α j := by
                  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
                  rw [norm_pow, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
                    Complex.norm_exp_ofReal_mul_I, mul_one]
                  exact pow_le_pow_left₀ (by positivity)
                    (div_le_div_of_nonneg_right (norm_le_pi_norm h j) hr.le) _
                _ = (‖h‖ / r) ^ (∑ j : Fin n, α j) := Finset.prod_pow_eq_pow_sum _ _ _
                _ = (‖h‖ / r) ^ k := by rw [mem_degSet.mp ‹α ∈ degSet n k›]
            exact mul_le_mul (hf_bound _ hmem) hprod_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM_pos.le
          rw [← MeasureTheory.integral_finsetSum _ hint_each]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
          dsimp only [term]
          rw [Finset.mul_sum]
        simp_rw [hpk_eq]
        -- Swap sum and integral via dominated convergence
        have hdom_sum : HasSum (fun k : ℕ => ∫ θ : Fin n → ℝ, term k θ ∂(torusMeasure n))
            (∫ θ : Fin n → ℝ,
              f (fun j => z₀ j + (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) *
                ∏ j : Fin n, (1 - ((z₀ + h) j - z₀ j) / ((r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)))⁻¹
              ∂(torusMeasure n)) := by
          let q : ℝ := ‖h‖ / r
          have hq0 : 0 ≤ q := by positivity
          have hq1 : q < 1 := (div_lt_one hr).mpr hh_lt_r
          let bnd : ℕ → (Fin n → ℝ) → ℝ := fun k _ => M * ((degSet n k).card : ℝ) * q ^ k
          have hbnd_summable : Summable (fun k : ℕ => M * ((degSet n k).card : ℝ) * q ^ k) := by
            have h1 := (hasSum_degSet_norm n (fun _ => q) (fun _ => hq0) (fun _ => hq1)).summable
            have heq : (fun k : ℕ => M * ((degSet n k).card : ℝ) * q ^ k) =
                fun k : ℕ => M * ∑ α ∈ degSet n k, ∏ j : Fin n, q ^ α j := by
              funext k
              have hinner : ∑ α ∈ degSet n k, ∏ j : Fin n, q ^ α j = ((degSet n k).card : ℝ) * q ^ k := by
                calc
                  ∑ α ∈ degSet n k, ∏ j : Fin n, q ^ α j
                      = ∑ α ∈ degSet n k, q ^ (∑ j : Fin n, α j) :=
                    Finset.sum_congr rfl fun α _ => Finset.prod_pow_eq_pow_sum _ _ _
                  _ = ∑ _α ∈ degSet n k, q ^ k :=
                    Finset.sum_congr rfl fun α hα => by rw [mem_degSet.mp hα]
                  _ = ((degSet n k).card : ℝ) * q ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
              rw [hinner, mul_assoc]
            rw [heq]
            exact h1.mul_left M
          refine MeasureTheory.hasSum_integral_of_dominated_convergence bnd ?_ ?_ ?_ ?_ ?_
          · intro k
            have harg_cont : Continuous (fun θ : Fin n → ℝ =>
                fun j : Fin n => z₀ j + (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) := by
              rw [continuous_pi_iff]
              intro j
              exact continuous_const.add (continuous_const.mul
                (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const)))
            have hcont_k : Continuous (term k) := by
              refine (hf_cont.comp_continuous harg_cont fun θ => hclosed ?_).mul ?_
              · rw [Metric.mem_closedBall, dist_pi_le_iff hr.le]
                intro j
                simp [dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I]
              · refine continuous_finsetSum _ fun α _ => continuous_finsetProd _ fun j _ => Continuous.pow ?_ _
                refine continuous_const.div ?_ fun θ => mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
                exact continuous_const.mul
                  (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const))
            exact hcont_k.aestronglyMeasurable
          · intro k
            refine Filter.Eventually.of_forall fun θ => ?_
            dsimp only [term, bnd]
            rw [norm_mul]
            have hmem : (fun j => z₀ j + (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) ∈ closedBall z₀ r := by
              rw [Metric.mem_closedBall, dist_pi_le_iff hr.le]
              intro j
              simp [dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I]
            have hsum_le : ‖∑ α ∈ degSet n k, ∏ j : Fin n,
                (h j / ((r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I))) ^ α j‖ ≤ ((degSet n k).card : ℝ) * q ^ k := by
              calc
                ‖∑ α ∈ degSet n k, ∏ j : Fin n,
                    (h j / ((r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I))) ^ α j‖
                    ≤ ∑ α ∈ degSet n k, ‖∏ j : Fin n,
                        (h j / ((r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I))) ^ α j‖ := norm_sum_le _ _
                _ ≤ ∑ _α ∈ degSet n k, q ^ k := by
                  refine Finset.sum_le_sum fun α hα => ?_
                  rw [norm_prod]
                  calc
                    ∏ j : Fin n, ‖(h j / ((r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I))) ^ α j‖
                        ≤ ∏ j : Fin n, q ^ α j := by
                      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
                      rw [norm_pow, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
                        Complex.norm_exp_ofReal_mul_I, mul_one]
                      exact pow_le_pow_left₀ (by positivity)
                        (div_le_div_of_nonneg_right (norm_le_pi_norm h j) hr.le) _
                    _ = q ^ (∑ j : Fin n, α j) := Finset.prod_pow_eq_pow_sum _ _ _
                    _ = q ^ k := by rw [mem_degSet.mp hα]
                _ = ((degSet n k).card : ℝ) * q ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
            rw [mul_assoc]
            exact mul_le_mul (hf_bound _ hmem) hsum_le (norm_nonneg _) hM_pos.le
          · exact Filter.Eventually.of_forall fun _ => hbnd_summable
          · exact integrable_const (∑' k : ℕ, M * ((degSet n k).card : ℝ) * q ^ k)
          · refine Filter.Eventually.of_forall fun θ => ?_
            have hu : ∀ j : Fin n, ‖h j / ((r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I))‖ < 1 := by
              intro j
              rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
                Complex.norm_exp_ofReal_mul_I, mul_one, div_lt_one hr]
              exact lt_of_le_of_lt (norm_le_pi_norm h j) hh_lt_r
            have hs := hasSum_degSet_complex n (fun j => h j / ((r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I))) hu
            have hmul := hs.mul_left (f (fun j => z₀ j + (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)))
            simpa [term, Pi.add_apply, add_sub_cancel_left] using hmul
        exact hdom_sum.mul_left (((2 * (Real.pi : ℂ))⁻¹) ^ n) }
  exact hfps.analyticAt

end OMA.P_wp_fujita_conjecture_R1_H1_R1_H3

theorem OMA.solution : OMA.R_wp_fujita_conjecture_R1_H1_R1.H3 :=
  OMA.P_wp_fujita_conjecture_R1_H1_R1_H3.osgood_lemma
