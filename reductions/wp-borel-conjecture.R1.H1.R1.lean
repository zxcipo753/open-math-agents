import OMAReductions.R_wp_borel_conjecture_R1

/-!
A homotopy equivalence transports an essential map into punctured space.
On a lower-dimensional source the last coordinates can be perturbed off zero
in finitely many charts. The first coordinate can then be moved freely to one.
In equal dimensions the equivalence supplies an isomorphism of loop groups.
-/

namespace OMA.R_wp_borel_conjecture_R1_H1_R1

open OMA.S_wp_borel_conjecture ContinuousMap Topology Set Metric
open scoped unitInterval

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Punctured (n : ℕ) := {p : ℝ × E n // p ≠ 0}

private def pole (n : ℕ) : Punctured n := ⟨(1, 0), by simp⟩

/-- Essentiality in top dimension, including the nonorientable case. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N],
    ClosedManifold n N →
      ∃ f : C(N, {p : ℝ × EuclideanSpace ℝ (Fin n) // p ≠ 0}),
        ¬ f.Homotopic (const N ⟨(1, 0), by simp⟩)

/-- Euclidean avoidance by a bounded additive perturbation. -/
def H2 : Prop :=
  ∀ m n : ℕ, m < n → ∀ f : C(EuclideanSpace ℝ (Fin m), EuclideanSpace ℝ (Fin n)), ∀ K : Set (EuclideanSpace ℝ (Fin m)), IsCompact K →
      ∃ u : C(EuclideanSpace ℝ (Fin m), EuclideanSpace ℝ (Fin n)),
        (∀ x ∈ K, ‖u x‖ ≤ 1) ∧ ∀ x ∈ K, f x + u x ≠ 0

/-- Low-dimensional classification with just the abstract group as input. -/
def H3 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → n ≤ 3 → ∀ (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N],
    ClosedManifold n M → ClosedManifold n N → Aspherical M → Aspherical N →
    ∀ (x : M) (y : N), Nonempty (FundamentalGroup M x ≃* FundamentalGroup N y) →
      Nonempty (M ≃ₜ N)

variable {m n : ℕ} {M : Type} [TopologicalSpace M]

private def Avoid (s : Set M) (n : ℕ) : Prop :=
  ∀ f : C(M, E n), ∀ ε : ℝ, 0 < ε →
    ∃ g : C(M, E n), (∀ x, dist (g x) (f x) < ε) ∧ ∀ x ∈ closure s, g x ≠ 0

private lemma avoid_union [CompactSpace M] {s t : Set M}
    (hs : Avoid s n) (ht : Avoid t n) : Avoid (s ∪ t) n := by
  intro f ε hε
  obtain ⟨g, hg, hgs⟩ := hs f (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hmin⟩ := isClosed_closure.isCompact.exists_forall_le'
    g.continuous.norm.continuousOn (fun x hx => norm_pos_iff.mpr (hgs x hx))
  obtain ⟨k, hk, hkt⟩ := ht g (min (ε / 2) δ) (lt_min (half_pos hε) hδ)
  refine ⟨k, fun x => (dist_triangle _ (g x) _).trans_lt ?_, ?_⟩
  · linarith [(lt_min_iff.mp (hk x)).1, hg x]
  · rw [closure_union]
    rintro x (hx | hx)
    · intro he
      have h := (lt_min_iff.mp (hk x)).2
      rw [he, dist_zero_left] at h
      exact (hmin x hx).not_gt h
    · exact hkt x hx

private lemma avoid_chart [CompactSpace M] [T2Space M] (avoid : H2) (hmn : m < n)
    (e : OpenPartialHomeomorph M (E m)) (s : Set M) (hs : closure s ⊆ e.source) :
    Avoid s n := by
  intro f ε hε
  let : CompactSpace (closure s) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let j := (closure s).domRestrict e
  have hj : IsClosedEmbedding j :=
    (e.continuousOn.mono hs).domRestrict.isClosedEmbedding (e.injOn.mono hs).injective
  let δ := ε / 2
  have hd : 0 < δ := half_pos hε
  let F : C(closure s, E n) :=
    ⟨fun x => δ⁻¹ • f x, by fun_prop⟩
  obtain ⟨a, ha⟩ := exists_extension hj F
  obtain ⟨u, hu, hv⟩ := avoid m n hmn a (range j) (isCompact_range hj.continuous)
  let v : C(closure s, E n) := u.comp ⟨j, hj.continuous⟩
  have hb : ∀ x, v x ∈ closedBall (0 : E n) 1 := by
    intro x
    rw [mem_closedBall, dist_zero_right]
    exact hu (j x) (mem_range_self x)
  obtain ⟨w, hw, he⟩ := exists_extension_forall_mem
    (isClosed_closure (s := s)).isClosedEmbedding_subtypeVal v hb
  refine ⟨⟨fun x => f x + δ • w x, by fun_prop⟩,
    fun x => ?_, fun x hx => ?_⟩
  · change dist (f x + δ • w x) (f x) < ε
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hd.le]
    have hx := hw x
    rw [mem_closedBall, dist_zero_right] at hx
    exact (mul_le_of_le_one_right hd.le hx).trans_lt (half_lt_self hε)
  · let y : closure s := ⟨x, hx⟩
    have hy : a (j y) = δ⁻¹ • f x := DFunLike.congr_fun ha y
    have hwx : w x = u (j y) := DFunLike.congr_fun he y
    change f x + δ • w x ≠ 0
    rw [hwx, ← show δ • a (j y) = f x by rw [hy, smul_inv_smul₀ hd.ne'], ← smul_add]
    exact smul_ne_zero hd.ne' (hv (j y) (mem_range_self y))

private lemma avoid_manifold [ChartedSpace (E m) M] [CompactSpace M] [T2Space M]
    (avoid : H2) (hmn : m < n) : Avoid (univ : Set M) n := by
  apply isCompact_univ.induction_on (p := fun s => Avoid s n)
  · exact fun f _ h => ⟨f, by simp [h], by simp⟩
  · intro s t h ht f ε hε
    obtain ⟨g, hg, hgt⟩ := ht f ε hε
    exact ⟨g, hg, fun x hx => hgt x (closure_mono h hx)⟩
  · exact fun _ _ => avoid_union
  · intro x _
    let e := chartAt (E m) x
    obtain ⟨V, hV, hx, hs, _⟩ := exists_open_between_and_isCompact_closure
      (isCompact_singleton (x := x)) e.open_source
      (singleton_subset_iff.mpr (mem_chart_source (E m) x))
    exact ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds (hx (mem_singleton x))),
      avoid_chart avoid hmn e V hs⟩

private lemma straight (f g : C(M, Punctured n))
    (h : ∀ (t : I) (x : M), (f x).val + (t : ℝ) • ((g x).val - (f x).val) ≠ 0) :
    f.Homotopic g := by
  refine ⟨⟨⟨fun p : I × M => ⟨(f p.2).val + (p.1 : ℝ) •
    ((g p.2).val - (f p.2).val), h p.1 p.2⟩, ?_⟩, ?_, ?_⟩⟩
  · fun_prop
  · intro x
    apply Subtype.ext
    simp
  · intro x
    apply Subtype.ext
    simp

private lemma contract [CompactSpace M] (h : Avoid (univ : Set M) n)
    (f : C(M, Punctured n)) : f.Homotopic (const M (pole n)) := by
  let a : C(M, ℝ) := ⟨fun x => (f x).val.1, by fun_prop⟩
  let b : C(M, E n) := ⟨fun x => (f x).val.2, by fun_prop⟩
  have hc : Continuous (fun x => ‖(f x).val‖) := by fun_prop
  obtain ⟨ε, hε, hl⟩ := isCompact_univ.exists_forall_le' hc.continuousOn
    (fun x _ => norm_pos_iff.mpr (f x).property)
  obtain ⟨u, hu, hv⟩ := h b ε hε
  have hn (x : M) : u x ≠ 0 := hv x (subset_closure (mem_univ x))
  let g : C(M, Punctured n) :=
    ⟨fun x => ⟨(a x, u x), fun he => hn x (congrArg Prod.snd he)⟩, by fun_prop⟩
  apply Homotopic.trans (straight f g ?_)
  · apply straight
    intro t x he
    have hs := congrArg Prod.snd he
    change u x + (t : ℝ) • ((0 : E n) - u x) = 0 at hs
    rw [zero_sub, smul_neg, ← sub_eq_add_neg] at hs
    have hz : (1 - (t : ℝ)) • u x = 0 := by rw [sub_smul, one_smul, hs]
    have ht := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (hn x))
    rw [← ht, one_smul, add_sub_cancel] at he
    exact (pole n).property he
  · intro t x he
    have hsmall : ‖(g x).val - (f x).val‖ < ε := by
      change ‖(a x, u x) - (a x, b x)‖ < ε
      simpa [Prod.norm_def, dist_eq_norm, hε] using hu x
    have hlt : ‖(t : ℝ) • ((g x).val - (f x).val)‖ < ε := by
      rw [norm_smul, Real.norm_of_nonneg t.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt hsmall
    rw [eq_neg_of_add_eq_zero_right he, norm_neg] at hlt
    exact (hl x (mem_univ x)).not_gt hlt

private lemma loop_iso {N : Type} [TopologicalSpace N]
    (e : ContinuousMap.HomotopyEquiv M N) (x : M) :
    ∃ y : N, Nonempty (FundamentalGroup M x ≃* FundamentalGroup N y) := by
  let F : CategoryTheory.Equivalence (FundamentalGroupoid M) (FundamentalGroupoid N) :=
    FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  let p := FundamentalGroupoid.mk x
  exact ⟨(F.functor.obj p).as, ⟨MulEquiv.ofBijective (F.functor.mapEnd p)
    (F.fullyFaithfulFunctor.map_bijective p p)⟩⟩

theorem main : H1 → H2 → H3 → OMA.R_wp_borel_conjecture_R1.H1 := by
  rintro essential avoid classify m n M N _ _ _ _ hdim hM hN hm hn ⟨e⟩
  rcases hdim with hlt | ⟨rfl, hlo, hhi⟩
  · let := hM.compact
    let := hM.t2
    obtain ⟨f, hf⟩ := essential n (by omega) N hN
    have hnull := contract (avoid_manifold avoid hlt) (f.comp e.toFun)
    exact False.elim (hf (((Homotopic.refl f).comp e.right_inv.symm).trans
      (hnull.comp (Homotopic.refl e.invFun))))
  · obtain ⟨x⟩ := hM.connected.toNonempty
    obtain ⟨y, hxy⟩ := loop_iso e x
    exact classify m hlo hhi M N hM hN hm hn x y hxy

end OMA.R_wp_borel_conjecture_R1_H1_R1
