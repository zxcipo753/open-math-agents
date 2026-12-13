import OMAReductions.R_wp_birkhoff_R1

/-!
# A single affine symmetry with a dense boundary orbit

The dynamical input asks for an affine automorphism of the table. It need
not preserve billiard trajectories. The second input concerns an arbitrary
compact convex body and one of its affine automorphisms, with no orbit
assumption. In invariant coordinates the entire orbit lies on a circle.
The argument below recovers the filled disk from a one-sided inclusion
of the frontier in that circle.
-/

namespace OMA.R_wp_birkhoff_R1_H2_R1

open Set Metric Filter Topology OMA.S_wp_birkhoff


/-- The required orbit can start at any one boundary point. -/
def H1 : Prop :=
  ∀ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ → (EuclideanSpace ℝ (Fin 2))),
    IsCompact Ω → StrictConvex ℝ Ω → (0 : (EuclideanSpace ℝ (Fin 2))) ∈ interior Ω →
    ‖γ 0‖ = 1 → SmoothBoundary γ (frontier Ω) →
    (∃ δ > 0, ∀ x ∈ interior Ω, infDist x (frontier Ω) < δ →
      ∃ D, IsCaustic Ω γ D ∧ x ∈ frontier D) →
    ∃ (T : (EuclideanSpace ℝ (Fin 2)) ≃ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2))) (p : (EuclideanSpace ℝ (Fin 2))), T '' Ω = Ω ∧ p ∈ frontier Ω ∧
      frontier Ω ⊆ closure (range fun n : ℕ => T^[n] p)

/-- Invariant Euclidean coordinates, scaled using one marked point. -/
def H2 : Prop :=
  ∀ (K : Set (EuclideanSpace ℝ (Fin 2))), IsCompact K → Convex ℝ K → (interior K).Nonempty →
    ∀ T : (EuclideanSpace ℝ (Fin 2)) ≃ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2)), T '' K = K → ∀ p ∈ frontier K,
      ∃ B : (EuclideanSpace ℝ (Fin 2)) ≃ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2)), (0 : (EuclideanSpace ℝ (Fin 2))) ∈ interior (B '' K) ∧
        ‖B p‖ = 1 ∧ ∀ x : (EuclideanSpace ℝ (Fin 2)), ‖B (T x)‖ = ‖B x‖

lemma fill_disk {S : Set (EuclideanSpace ℝ (Fin 2))} (hc : IsCompact S) (hz : (0 : (EuclideanSpace ℝ (Fin 2))) ∈ interior S)
    (hf : ∀ x ∈ frontier S, ‖x‖ = 1) : S = closedBall 0 1 := by
  apply Subset.antisymm
  · obtain ⟨y, hy, hmax⟩ := hc.exists_isMaxOn ⟨0, interior_subset hz⟩ continuous_norm.continuousOn
    intro x hx
    apply mem_closedBall_zero_iff.mpr
    refine (show ‖x‖ ≤ ‖y‖ from hmax hx).trans ?_
    by_contra! h
    have hi : y ∈ interior S := by
      by_contra hn
      exact h.ne' (hf y (by rw [hc.isClosed.frontier_eq]; exact ⟨hy, hn⟩))
    have ht : ContinuousAt (fun t : ℝ => t • y) 1 := by fun_prop
    have he : ∀ᶠ t : ℝ in 𝓝[>] 1, t • y ∈ S :=
      mem_nhdsWithin_of_mem_nhds (ht.preimage_mem_nhds
        (by simpa using mem_interior_iff_mem_nhds.mp hi))
    obtain ⟨t, hty, ht1⟩ := (he.and (eventually_mem_nhdsWithin)).exists
    have ht' : 1 < t := ht1
    have hle : ‖t • y‖ ≤ ‖y‖ := hmax hty
    rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ t)] at hle
    exact (lt_mul_of_one_lt_left (by linarith : 0 < ‖y‖) ht').not_ge hle
  · have hsub : ball (0 : (EuclideanSpace ℝ (Fin 2))) 1 ⊆ interior S ∪ Sᶜ := by
      intro x hx
      by_cases hs : x ∈ S
      · left
        by_contra hn
        exact (mem_ball_zero_iff.mp hx).ne
          (hf x (by rw [hc.isClosed.frontier_eq]; exact ⟨hs, hn⟩))
      · exact Or.inr hs
    rw [← closure_ball 0 one_ne_zero]
    refine closure_minimal ?_ hc.isClosed
    intro x hx
    by_contra hn
    obtain ⟨z, _, hz₁, hz₂⟩ := isPreconnected_ball _ _ isOpen_interior
      hc.isClosed.isOpen_compl hsub ⟨0, mem_ball_self zero_lt_one, hz⟩ ⟨x, hx, hn⟩
    exact hz₂ (interior_subset hz₁)

theorem main : H1 → H2 → OMA.R_wp_birkhoff_R1.H2 := by
  intro horbit hmetric Ω γ hc hv hz hnorm hs hcollar
  obtain ⟨T, p, hT, hp, hd⟩ := horbit Ω γ hc hv hz hnorm hs hcollar
  obtain ⟨B, hzero, hunit, hinv⟩ := hmetric Ω hc hv.convex ⟨0, hz⟩ T hT p hp
  have hsph : frontier Ω ⊆ {x | ‖B x‖ = 1} := by
    refine hd.trans (closure_minimal ?_
      (isClosed_eq B.continuous_of_finiteDimensional.norm continuous_const))
    rintro _ ⟨n, rfl⟩
    change ‖B (T^[n] p)‖ = 1
    induction n with
    | zero => exact hunit
    | succ n ih => rw [Function.iterate_succ_apply', hinv, ih]
  have him : B '' frontier Ω = frontier (B '' Ω) :=
    (AffineEquiv.toContinuousAffineEquiv B).toHomeomorph.image_frontier Ω
  have hball : B '' Ω = closedBall 0 1 := by
    apply fill_disk (hc.image B.continuous_of_finiteDimensional) hzero
    rw [← him]
    rintro _ ⟨x, hx, rfl⟩
    exact hsph hx
  refine ⟨B.symm, ?_⟩
  rw [← hball, image_image]
  simp

end OMA.R_wp_birkhoff_R1_H2_R1
