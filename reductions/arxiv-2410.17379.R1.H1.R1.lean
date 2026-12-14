import OMAReductions.R_arxiv_2410_17379_R1

/-!
# A critical value gap for complementary sequences

Keep the modulus and reflection constraints exact. Minimize the sum of
squared correlation errors on this compact phase space. A small positive
minimum would be stationary along every feasible curve, even when the
phase description has redundant coordinates.
-/

namespace OMA.R_arxiv_2410_17379_R1_H1_R1

open Matrix Set

/-- Approximate feasibility at one fixed precision in each dimension. -/
def H1 : Prop :=
  ∀ n : ℕ, 166 ≤ n+1 → n+1 ≤ 300 →
    let c := (Real.sqrt (2 * (n : ℝ) + 1))⁻¹
    let S := {x : (ZMod (n+1) → ℂ) × (ZMod (n+1) → ℂ) |
      (∀ j, star (x.1 (-j)) = x.1 j) ∧ x.1 0 = 0 ∧
      (∀ j, j ≠ 0 → ‖x.1 j‖ = c) ∧ (∀ j, ‖x.2 j‖ = c)}
    let E := fun x : (ZMod (n+1) → ℂ) × (ZMod (n+1) → ℂ) =>
      ∑ j, ‖((circulant x.1).mulVec x.1 +
        (circulant (fun i ↦ star (x.2 (-i)))).mulVec x.2 - (Pi.single 0 1 : ZMod (n+1) → ℂ)) j‖ ^ 2
    ∃ x ∈ S, E x < (10 : ℝ) ^ (-40 : ℤ)

/-- Below the precision threshold every positive error has a nonstationary
phase direction. No lower bound on the slope is required. -/
def H2 : Prop :=
  ∀ n : ℕ, 166 ≤ n+1 → n+1 ≤ 300 →
    let c := (Real.sqrt (2 * (n : ℝ) + 1))⁻¹
    let S := {x : (ZMod (n+1) → ℂ) × (ZMod (n+1) → ℂ) |
      (∀ j, star (x.1 (-j)) = x.1 j) ∧ x.1 0 = 0 ∧
      (∀ j, j ≠ 0 → ‖x.1 j‖ = c) ∧ (∀ j, ‖x.2 j‖ = c)}
    let E := fun x : (ZMod (n+1) → ℂ) × (ZMod (n+1) → ℂ) =>
      ∑ j, ‖((circulant x.1).mulVec x.1 +
        (circulant (fun i ↦ star (x.2 (-i)))).mulVec x.2 - (Pi.single 0 1 : ZMod (n+1) → ℂ)) j‖ ^ 2
    ∀ x ∈ S, 0 < E x → E x < (10 : ℝ) ^ (-40 : ℤ) →
      ∃ (γ : ℝ → (ZMod (n+1) → ℂ) × (ZMod (n+1) → ℂ)) (d : ℝ),
        γ 0 = x ∧ (∀ t, γ t ∈ S) ∧ d ≠ 0 ∧ HasDerivAt (E ∘ γ) d 0

theorem main : H1 → H2 → OMA.R_arxiv_2410_17379_R1.H1 := by
  intro approx gap n lo hi
  let c := (Real.sqrt (2 * (n : ℝ) + 1))⁻¹
  let S := {x : (ZMod (n+1) → ℂ) × (ZMod (n+1) → ℂ) |
      (∀ j, star (x.1 (-j)) = x.1 j) ∧ x.1 0 = 0 ∧
      (∀ j, j ≠ 0 → ‖x.1 j‖ = c) ∧ (∀ j, ‖x.2 j‖ = c)}
  let E := fun x : (ZMod (n+1) → ℂ) × (ZMod (n+1) → ℂ) =>
      ∑ j, ‖((circulant x.1).mulVec x.1 +
        (circulant (fun i ↦ star (x.2 (-i)))).mulVec x.2 - (Pi.single 0 1 : ZMod (n+1) → ℂ)) j‖ ^ 2
  have hc : 0 ≤ c := by unfold c; positivity
  have closed : IsClosed S := by
    simp only [S, ofPred_and, ofPred_forall]
    repeat' first | apply IsClosed.inter | (apply isClosed_iInter; intro) | (apply isClosed_eq <;> fun_prop)
  have compact : IsCompact S := by
    refine (isCompact_closedBall (0 : (ZMod (n+1) → ℂ) × (ZMod (n+1) → ℂ)) c
      ).of_isClosed_subset closed ?_
    rintro x ⟨_, h0, ha, hb⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
      pi_norm_le_iff_of_nonneg hc, pi_norm_le_iff_of_nonneg hc]
    refine ⟨fun j => ?_, fun j => (hb j).le⟩
    by_cases hj : j = 0
    · simpa [hj, h0] using hc
    exact (ha j hj).le
  have cont : Continuous E := by
    simp only [E, Pi.sub_apply, Pi.add_apply, mulVec, dotProduct, circulant_apply]
    fun_prop
  obtain ⟨y, hy, hsmall⟩ := approx n lo hi
  obtain ⟨x, hx, hmin⟩ := compact.exists_isMinOn ⟨y, hy⟩ cont.continuousOn
  have zero : E x = 0 := by
    have nn : 0 ≤ E x := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_contra hn
    obtain ⟨γ, d, hγ, hs, hd, hder⟩ :=
      gap n lo hi x hx (lt_of_le_of_ne nn (Ne.symm hn)) (lt_of_le_of_lt (hmin hy) hsmall)
    have localMin : IsLocalMin (E ∘ γ) 0 := by
      apply Filter.Eventually.of_forall
      intro t
      change E (γ 0) ≤ E (γ t)
      rw [hγ]
      exact hmin (hs t)
    exact hd (localMin.hasDerivAt_eq_zero hder)
  refine ⟨x.1, x.2, c, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, ?_⟩
  apply sub_eq_zero.mp
  funext j
  unfold E at zero
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp zero j
    (Finset.mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)

end OMA.R_arxiv_2410_17379_R1_H1_R1
