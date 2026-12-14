import OMAReductions.R_arxiv_1908_03647_R1

/-!
# Minimal permutation supports and transverse spectral perturbations

Minimize support size over all eigenvectors at a fixed spectral value.
A transverse two-parameter perturbation makes the value interior by the
inverse function theorem. This leaves only support descent to consider
at boundary points. The spectral argument uses real derivatives since
the perturbations of a stochastic matrix are real.
-/

namespace OMA.R_arxiv_1908_03647_R1_H2_R1

open OMA.S_arxiv_1908_03647 Set Filter
open scoped Topology

/-- Closed-region realization by a convex combination of orbit vectors,
without any dimension restriction on their affine span. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ z ∈ closure (eigenvalueRegion n), ‖z‖ < 1 →
    ∃ (v : Fin n → ℂ) (S : Finset (Equiv.Perm (Fin n))), v ≠ 0 ∧ S.Nonempty ∧
      z • v ∈ convexHull ℝ (range fun p : S => v ∘ p.val)

/-- A noncollinear realization either compresses, possibly after changing
the vector, or permits a transverse variation of the characteristic
determinant inside the stochastic polytope. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ z : ℂ, ‖z‖ < 1 →
    ∀ (v : Fin n → ℂ) (S : Finset (Equiv.Perm (Fin n))), v ≠ 0 → S.Nonempty →
    z • v ∈ convexHull ℝ (range fun p : S => v ∘ p.val) →
    ¬ Collinear ℝ (range fun p : S => v ∘ p.val) →
    (∃ (u : Fin n → ℂ) (T : Finset (Equiv.Perm (Fin n))), T.card < S.card ∧
      u ≠ 0 ∧ T.Nonempty ∧ z • u ∈ convexHull ℝ (range fun p : T => u ∘ p.val)) ∨
    ∃ (A : ℂ → Matrix (Fin n) (Fin n) ℝ) (L : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ)),
      let F := fun q : ℂ × ℂ =>
        (q.1, (Matrix.scalar (Fin n) q.1 - (A q.2).map Complex.ofReal).det)
      (∀ᶠ t in 𝓝 (0 : ℂ), A t ∈ doublyStochastic ℝ (Fin n)) ∧
        F (z, 0) = (z, 0) ∧ HasStrictFDerivAt F (L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) (z, 0)

theorem main : H1 → H2 → OMA.R_arxiv_1908_03647_R1.H2 := by
  classical
  intro realize descend n hn z hz hnorm
  let P := fun m : ℕ =>
    ∃ (v : Fin n → ℂ) (S : Finset (Equiv.Perm (Fin n))), S.card = m ∧
      v ≠ 0 ∧ S.Nonempty ∧ z • v ∈ convexHull ℝ (range fun p : S => v ∘ p.val)
  have existsSize : ∃ m, P m := by
    obtain ⟨v, S, hv, hs, h⟩ := realize n hn z (frontier_subset_closure hz) hnorm
    exact ⟨S.card, v, S, rfl, hv, hs, h⟩
  obtain ⟨v, S, he, hv, hs, h⟩ := Nat.find_spec existsSize
  refine ⟨v, S, hv, hs, ?_, h⟩
  by_contra hline
  rcases descend n hn z hnorm v S hv hs h hline with
    ⟨u, T, hlt, hu, ht, hm⟩ | ⟨A, L, ha, heq, hd⟩
  · have lb := Nat.find_min' existsSize (show P T.card from ⟨u, T, rfl, hu, ht, hm⟩)
    exact (not_lt_of_ge (he.trans_le lb)) hlt
  let F := fun q : ℂ × ℂ =>
    (q.1, (Matrix.scalar (Fin n) q.1 - (A q.2).map Complex.ofReal).det)
  have maps : Filter.map F (𝓝 (z, 0)) = 𝓝 (z, 0) :=
    hd.map_nhds_eq_of_equiv.trans (congrArg nhds heq)
  have localSpec : ∀ᶠ q : ℂ × ℂ in 𝓝 (z, 0), q.2 = 0 → q.1 ∈ eigenvalueRegion n := by
    rw [← maps, eventually_map]
    filter_upwards [continuous_snd.continuousAt.eventually ha] with q hq
    intro hzq
    refine ⟨A q.2, hq, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr ?_⟩
    change ((A q.2).map Complex.ofReal).charpoly.eval q.1 = 0
    rw [Matrix.eval_charpoly]
    exact hzq
  apply hz.2
  apply mem_interior_iff_mem_nhds.mpr
  have slice : Tendsto (fun w : ℂ => (w, (0 : ℂ))) (𝓝 z) (𝓝 (z, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact (slice.eventually localSpec).mono fun _ hw => hw rfl

end OMA.R_arxiv_1908_03647_R1_H2_R1
