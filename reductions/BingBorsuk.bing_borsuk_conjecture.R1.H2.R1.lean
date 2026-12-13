import OMAReductions.R_BingBorsuk_bing_borsuk_conjecture_R1
import Mathlib

/-!
# Separating two compact sets at a time

The two inputs are a compact neighborhood and a countable cover by
quotients of a closed ball. Each quotient map need only separate a single
prescribed pair of disjoint compact sets after an arbitrarily small change
by reparametrization. No simultaneous control of all its fibers is assumed.

We work in the uniform closure of the reparametrizations. Separation is
open by compact projection and dense by transporting the prescribed pair.
Countably many tests detect every double point. Surjectivity persists in
the closure, so a generic map gives a homeomorphism. A second category
argument and a restriction away from the boundary produce the open chart.
-/

namespace OMA.R_BingBorsuk_bing_borsuk_conjecture_R1_H2_R1

open Set Topology TopologicalSpace Metric

/-- Local compactness input at a single point. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∀ (Y : Type) [TopologicalSpace Y] [ConnectedSpace Y] [MetrizableSpace Y]
      [HomogeneousSpace Y] [IsAbsoluteNeighborhoodRetract Y],
      HasLebesgueCoveringDimensionEq Y n →
      ∃ K : Set Y, IsCompact K ∧ (interior K).Nonempty

/-- A countable cover by compact quotients with pairwise separation.
The pieces need not be open, and their parametrizations may identify points. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∀ (Y : Type) [MetricSpace Y] [ConnectedSpace Y] [LocallyCompactSpace Y]
      [HomogeneousSpace Y] [IsAbsoluteNeighborhoodRetract Y],
      HasLebesgueCoveringDimensionEq Y n →
      let D := ↥(closedBall (0 : Fin n → ℝ) 1)
      ∃ P : ℕ → Set Y, (⋃ i, P i) = univ ∧ ∀ i, IsCompact (P i) ∧
        ∃ q : C(D, P i), Function.Surjective q ∧
          ∀ A B : Set D, IsCompact A → IsCompact B → Disjoint A B →
            ∀ ε : ℝ, 0 < ε → ∃ h : D ≃ₜ D,
              (∀ x, dist (q (h x)) (q x) < ε) ∧
              ∀ a ∈ A, ∀ b ∈ B, q (h a) ≠ q (h b)

section Quotient
variable {D Z : Type} [MetricSpace D] [CompactSpace D] [MetricSpace Z]

/-- The bad maps form a projection with compact parameter space. -/
private theorem separation_open {T : Type} [TopologicalSpace T]
    (f : T → C(D, Z)) (hf : Continuous f) {A B : Set D}
    (ha : IsCompact A) (hb : IsCompact B) :
    IsOpen {t | ∀ a ∈ A, ∀ b ∈ B, f t a ≠ f t b} := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp ha
  let : CompactSpace B := isCompact_iff_compactSpace.mp hb
  let bad : Set (T × A × B) := {p | f p.1 p.2.1 = f p.1 p.2.2}
  have hc : IsClosed bad := by
    apply isClosed_eq
    · exact (hf.comp continuous_fst).eval (continuous_subtype_val.comp continuous_snd.fst)
    · exact (hf.comp continuous_fst).eval (continuous_subtype_val.comp continuous_snd.snd)
  convert (isClosedMap_fst_of_compactSpace bad hc).isOpen_compl using 1
  ext t
  constructor
  · rintro h ⟨⟨s,a,b⟩, he, rfl⟩
    exact h a a.property b b.property he
  · intro h a ha' b hb' he
    exact h ⟨(t, ⟨a,ha'⟩, ⟨b,hb'⟩), he, rfl⟩

private theorem onto_closed :
    IsClosed {f : C(D, Z) | Function.Surjective f} := by
  have eq : {f : C(D, Z) | Function.Surjective f} =
      ⋂ z : Z, Prod.fst '' {p : C(D,Z) × D | p.1 p.2 = z} := by
    ext f
    simp [Function.Surjective]
  rw [eq]
  exact isClosed_iInter fun z =>
    isClosedMap_fst_of_compactSpace _ (isClosed_eq continuous_eval continuous_const)

/-- In the orbit closure every compact pair can still be separated densely.
Only the original map has to satisfy the approximation hypothesis. -/
private theorem resolve [CompactSpace Z] [Nonempty D] (q : C(D, Z))
    (hq : Function.Surjective q)
    (move : ∀ A B : Set D, IsCompact A → IsCompact B → Disjoint A B →
      ∀ ε : ℝ, 0 < ε → ∃ h : D ≃ₜ D,
        (∀ x, dist (q (h x)) (q x) < ε) ∧
        ∀ a ∈ A, ∀ b ∈ B, q (h a) ≠ q (h b)) :
    Nonempty (D ≃ₜ Z) := by
  let act : (D ≃ₜ D) → C(D, Z) := fun e => ⟨q ∘ e, q.continuous.comp e.continuous⟩
  let S := closure (range act)
  let : IsClosed S := isClosed_closure
  let : Nonempty S := ⟨⟨act (Homeomorph.refl D), subset_closure (mem_range_self _)⟩⟩
  have dense_pair (A B : Set D) (ha : IsCompact A) (hb : IsCompact B) (hd : Disjoint A B) :
      Dense {f : S | ∀ a ∈ A, ∀ b ∈ B, f.val a ≠ f.val b} := by
    apply Metric.dense_iff.mpr
    intro f ε he
    obtain ⟨_, ⟨e, rfl⟩, he'⟩ := Metric.mem_closure_iff.mp f.property _ (half_pos he)
    have hdis : Disjoint (e '' A) (e '' B) := by
      rw [Set.disjoint_left]
      rintro _ ⟨a, ha', rfl⟩ ⟨b, hb', eq⟩
      exact Set.disjoint_left.mp hd ha' (e.injective eq ▸ hb')
    obtain ⟨h, near, sep⟩ := move _ _ (ha.image e.continuous) (hb.image e.continuous)
      hdis _ (half_pos he)
    refine ⟨⟨act (e.trans h), subset_closure (mem_range_self _)⟩, ?_, ?_⟩
    · change dist (act (e.trans h)) f.val < ε
      have hnear : dist (act (e.trans h)) (act e) < ε / 2 :=
        (ContinuousMap.dist_lt_iff (half_pos he)).mpr fun x => near (e x)
      rw [dist_comm] at he'
      exact (dist_triangle _ (act e) _).trans_lt (by linarith)
    · intro a ha' b hb'
      exact sep _ ⟨a, ha', rfl⟩ _ ⟨b, hb', rfl⟩
  obtain ⟨c, hc⟩ := exists_dense_seq D
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let I := {p : ℕ × ℕ × ℕ // 2 * r p.1 < dist (c p.2.1) (c p.2.2)}
  let A (p : I) := closedBall (c p.val.2.1) (r p.val.1)
  let B (p : I) := closedBall (c p.val.2.2) (r p.val.1)
  let G (p : I) := {f : S | ∀ a ∈ A p, ∀ b ∈ B p, f.val a ≠ f.val b}
  have ho (p : I) : IsOpen (G p) :=
    separation_open Subtype.val continuous_subtype_val
      isClosed_closedBall.isCompact isClosed_closedBall.isCompact
  have hd (p : I) : Dense (G p) := by
    apply dense_pair _ _ isClosed_closedBall.isCompact isClosed_closedBall.isCompact
    rw [Set.disjoint_left]
    intro x hx hy
    have hx' := mem_closedBall.mp hx
    have hy' := mem_closedBall.mp hy
    rw [dist_comm] at hx'
    exact p.property.not_ge ((dist_triangle _ x _).trans (by linarith))
  obtain ⟨f, hf⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  have hinj : Function.Injective f.val := by
    intro x y hxy
    by_contra h
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos (dist_pos.mpr h) (by norm_num : (0:ℝ) < 4))
    change r k < dist x y / 4 at hk
    have hr : 0 < r k := by unfold r; positivity
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hc x _ hr
    obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hc y _ hr
    have hsep : 2 * r k < dist (c i) (c j) := by
      rw [dist_comm] at hj
      linarith [dist_triangle x (c i) y, dist_triangle (c i) (c j) y]
    let p : I := ⟨(k,i,j), hsep⟩
    exact (mem_iInter.mp hf p) x (mem_closedBall.mpr hi.le) y (mem_closedBall.mpr hj.le) hxy
  have hsurj : Function.Surjective f.val := by
    refine closure_minimal (s := range act) ?_ onto_closed f.property
    rintro _ ⟨e, rfl⟩
    exact hq.comp e.surjective
  let e := Equiv.ofBijective f.val ⟨hinj, hsurj⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) f.val.continuous⟩

end Quotient

/-- Pull an ambient open set back to the model ball. Its relative openness
alone is insufficient at boundary points, so first move into the open ball. -/
private theorem chart {n : ℕ} {Y : Type} [TopologicalSpace Y] {P : Set Y}
    (hp : (interior P).Nonempty) (e : ↥(closedBall (0 : Fin n → ℝ) 1) ≃ₜ P) :
    ∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧ Nonempty (U ≃ₜ (Fin n → ℝ)) := by
  let E := Fin n → ℝ
  let D := closedBall (0 : E) 1
  let f : D → Y := fun x => (e x).val
  have ef : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
  have fr : range f = P := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact (e x).property
    · intro hy
      obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
      exact ⟨x, congrArg Subtype.val hx⟩
  obtain ⟨y,hy⟩ := hp
  obtain ⟨x,rfl⟩ := show y ∈ range f from fr.symm ▸ interior_subset hy
  obtain ⟨W,hW,heq⟩ := isOpen_induced_iff.mp (isOpen_interior.preimage ef.continuous :
    IsOpen (f ⁻¹' interior P))
  have hx : x.val ∈ W := show x ∈ Subtype.val ⁻¹' W by rw [heq]; exact hy
  have hd : x.val ∈ closure (ball (0 : E) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact x.property
  obtain ⟨z,hz⟩ := mem_closure_iff_nhds.mp hd W (hW.mem_nhds hx)
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (hW.inter isOpen_ball) z hz
  let V : Set D := Subtype.val ⁻¹' ball z r
  have hV : IsOpen V := isOpen_ball.preimage continuous_subtype_val
  have sub : ball z r ⊆ D := hs.trans (inter_subset_right.trans ball_subset_closedBall)
  have hval : (Subtype.val : D → E) '' V = ball z r :=
    image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact sub)
  have huv : f '' V ⊆ interior P := by
    rintro _ ⟨a,ha,rfl⟩
    change a ∈ f ⁻¹' interior P
    rw [← heq]
    exact (hs ha).1
  obtain ⟨T,hT,hpre⟩ := ef.isInducing.isOpen_iff.mp hV
  have hu : f '' V = T ∩ interior P := by
    rw [← hpre, image_preimage_eq_inter_range, fr] at huv ⊢
    exact Subset.antisymm (subset_inter inter_subset_left huv)
      (inter_subset_inter_right _ interior_subset)
  have hv : V.Nonempty := ⟨⟨z, sub (mem_ball_self hr)⟩, mem_ball_self hr⟩
  refine ⟨f '' V, hu.symm ▸ hT.inter isOpen_interior, hv.image f, ?_⟩
  let b := OpenPartialHomeomorph.univBall z r
  have bt : b.target = ball z r := OpenPartialHomeomorph.univBall_target _ hr
  have bs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  let g : V ≃ₜ ↥(ball z r) :=
    (IsEmbedding.subtypeVal.homeomorphImage V).trans (Homeomorph.setCongr hval)
  exact ⟨(ef.homeomorphImage V).symm.trans (g.trans ((Homeomorph.setCongr bt.symm).trans
    (b.toHomeomorphSourceTarget.symm.trans ((Homeomorph.setCongr bs).trans
      (Homeomorph.Set.univ E)))))⟩

theorem main : H1 → H2 → OMA.R_BingBorsuk_bing_borsuk_conjecture_R1.H2 := by
  intro compact cover n hn Y tY conn metr hom anr dim
  obtain ⟨K,hK,x,hx⟩ := compact n hn Y dim
  let _ : MetricSpace Y := metrizableSpaceMetric Y
  have lc : LocallyCompactSpace Y := by
    refine ⟨fun y V hV => ?_⟩
    obtain ⟨e,he⟩ := HomogeneousSpace.is_transitive x y
    have hy : e '' K ∈ 𝓝 y := by
      rw [← he, ← e.map_nhds_eq]
      exact Filter.image_mem_map (mem_interior_iff_mem_nhds.mp hx)
    obtain ⟨C,hC,hclosed,hsub⟩ := exists_mem_nhds_isClosed_subset (Filter.inter_mem hV hy)
    exact ⟨C,hC,hsub.trans inter_subset_left,
      (hK.image e.continuous).of_isClosed_subset hclosed (hsub.trans inter_subset_right)⟩
  obtain ⟨P,hP,hpieces⟩ := cover n hn Y dim
  obtain ⟨i,hi⟩ := nonempty_interior_of_iUnion_of_closed
    (fun j => (hpieces j).1.isClosed) hP
  obtain ⟨hc,q,hq,move⟩ := hpieces i
  let : CompactSpace (P i) := isCompact_iff_compactSpace.mp hc
  let : Nonempty ↥(closedBall (0 : Fin n → ℝ) 1) := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  obtain ⟨e⟩ := resolve q hq move
  exact chart hi e

end OMA.R_BingBorsuk_bing_borsuk_conjecture_R1_H2_R1

