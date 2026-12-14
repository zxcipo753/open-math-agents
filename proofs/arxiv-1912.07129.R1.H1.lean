import OMAReductions.R_arxiv_1912_07129_R1

open OMA.S_arxiv_1912_07129
open scoped Manifold

/-- Project the approximant to its odd part, then interpolate inside
the same open error ball at every point of the symmetric set. -/
theorem OMA.solution : OMA.R_arxiv_1912_07129_R1.H1 := by
  intro n m B F ε hB oddF hF nearF _ approx
  obtain ⟨q, hq, err⟩ := approx
  let g := fun x : V n => (2 : ℂ)⁻¹ • (q x - q (-x))
  have dg : Differentiable ℂ g :=
    (hq.sub (hq.comp (differentiable_id.neg))).const_smul ((2 : ℂ)⁻¹)
  have oddg (x : V n) : g (-x) = -g x := by simp [g, ← smul_neg, neg_sub]
  have bound (x : V n) (hx : x ∈ B) : ‖g x - F x‖ < ε := by
    have h := err x hx
    have k := err (-x) (hB hx)
    rw [dist_eq_norm] at h
    rw [dist_eq_norm, oddF] at k
    have e : g x - F x =
        (2 : ℂ)⁻¹ • ((q x - F x) - (q (-x) - -F x)) := by
      unfold g
      module
    rw [e, norm_smul, norm_inv]
    rw [sub_neg_eq_add] at k
    norm_num
    linarith [norm_sub_le (q x - F x) (q (-x) + F x)]
  let P : C(unitInterval × V n, V m) :=
    ⟨fun p => F p.2 + (p.1.val : ℂ) • (g p.2 - F p.2),
      (hF.comp continuous_snd).add
        ((Complex.continuous_ofReal.comp continuous_fst.subtype_val).smul
          ((dg.continuous.comp continuous_snd).sub (hF.comp continuous_snd)))⟩
  refine ⟨P, fun x => ?_, fun s x => ?_, ?_, fun s => ⟨?_, fun x hx => ?_⟩⟩
  · simp [P]
  · simp only [P, ContinuousMap.coe_mk, oddF, oddg]
    module
  · have e : (fun x => P (1,x)) = g := by
      funext x
      simp [P]
    rw [e]
    exact dg
  · obtain ⟨U, ho, hU, dF⟩ := nearF
    exact ⟨U, ho, hU, (dF.differentiableOn.add
      ((dg.differentiableOn.sub dF.differentiableOn).const_smul (s.val : ℂ))).mdifferentiableOn⟩
  · change dist (F x + (s.val : ℂ) • (g x - F x)) (F x) < ε
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg s.property.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) s.property.2) (bound x hx)
