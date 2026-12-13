import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R1

/-!
# Uniform return times on a ball and propagation of periods

In a chart, a sufficiently deep power of the generator has all its
positive iterates defined on the same closed ball. Multiples of later
prime powers return uniformly there. The first question asks for a
single exact period on that ball. The second concerns only maps whose
period already divides the prime.

The local periods need not come with a common bound. At a frontier
point of an open fixed region, descend the local exponent one step
at a time. This proves that each open fixed region is closed as well,
even on a noncompact manifold.
-/

namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H1_R2

open Set Metric
open OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1

/-- Local periodicity from uniform return of all multiples of a prime power.
Only the iterates starting in the indicated ball have to stay in the domain. -/
def H1 : Prop :=
  ∀ n : ℕ, (n = 2 ∨ n = 3) → ∀ p : ℕ, p.Prime →
    ∀ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
    ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    IsOpen U → ContinuousOn T U → InjOn T U →
    (∀ i : ℕ, MapsTo (T^[i]) (closedBall c r) U) →
    (∀ ε : ℝ, 0 < ε → ∃ j : ℕ, ∀ m : ℕ, ∀ y ∈ closedBall c r,
      dist (T^[p ^ j * m] y) y < ε) →
    ∃ j : ℕ, ∀ y ∈ ball c r, T^[p ^ j] y = y

/-- Prime order unique continuation on a ball. The ball itself need
not be invariant, since the domain contains all its iterates. -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 2 ∨ n = 3) → ∀ p : ℕ, p.Prime →
    ∀ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
    ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    IsOpen U → ContinuousOn T U → InjOn T U →
    (∀ i : ℕ, MapsTo (T^[i]) (ball c r) U) →
    (∀ y ∈ ball c r, T^[p] y = y) →
    (∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ V.Nonempty ∧ V ⊆ ball c r ∧
      ∀ y ∈ V, T y = y) → ∀ y ∈ ball c r, T y = y

variable {n p : ℕ} [Fact p.Prime] {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y]

private def fixed (Y : Type) [AddAction ℤ_[p] Y] (k : ℕ) : Set Y :=
  {x | (p : ℤ_[p]) ^ k +ᵥ x = x}

private theorem fixed_multiples {k : ℕ} {x : Y} (hx : x ∈ fixed (p := p) Y k)
    (z : ℤ_[p]) : (p : ℤ_[p]) ^ k * z +ᵥ x = x := by
  let S := {a : ℤ_[p] | (p : ℤ_[p]) ^ k * a +ᵥ x = x}
  have hc : IsClosed S :=
    isClosed_eq ((continuous_const.mul continuous_id).vadd continuous_const) continuous_const
  have hm : range (Nat.cast : ℕ → ℤ_[p]) ⊆ S := by
    rintro _ ⟨m, rfl⟩
    change (p : ℤ_[p]) ^ k * (m : ℤ_[p]) +ᵥ x = x
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, mul_add, mul_one, add_vadd, show (p : ℤ_[p]) ^ k +ᵥ x = x from hx, ih]
  exact closure_minimal hm hc (PadicInt.denseRange_natCast z)

private theorem fixed_mono : Monotone (fixed (p := p) Y) := by
  intro k l h x hx
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
  change (p : ℤ_[p]) ^ (k + a) +ᵥ x = x
  rw [pow_add]
  exact fixed_multiples hx _

variable (e : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin n)))

private def stepMap (a : ℤ_[p]) (y : EuclideanSpace ℝ (Fin n)) := e (a +ᵥ e.symm y)

private def domain (a : ℤ_[p]) :=
  e.target ∩ e.symm ⁻¹' ((fun x : Y => a +ᵥ x) ⁻¹' e.source)

omit [T2Space Y] in
private theorem chart_map (a : ℤ_[p]) :
    IsOpen (domain e a) ∧ ContinuousOn (stepMap e a) (domain e a) ∧
      InjOn (stepMap e a) (domain e a) := by
  have hc : Continuous (fun x : Y => a +ᵥ x) := continuous_const.vadd continuous_id
  refine ⟨e.symm.isOpen_inter_preimage (e.open_source.preimage hc), ?_, ?_⟩
  · exact e.continuousOn.comp (hc.comp_continuousOn
      (e.continuousOn_invFun.mono inter_subset_left)) (fun _ hy => hy.2)
  · intro y hy z hz heq
    apply e.symm.injOn hy.1 hz.1
    have h : a +ᵥ e.symm y = a +ᵥ e.symm z := e.injOn hy.2 hz.2 heq
    simpa using congrArg (fun x : Y => (-a) +ᵥ x) h

omit [T2Space Y] [ContinuousVAdd ℤ_[p] Y] in
private theorem chart_iterate (a : ℤ_[p]) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ e.target) (h : ∀ i : ℕ, a * (i : ℤ_[p]) +ᵥ e.symm y ∈ e.source)
    (i : ℕ) :
    (stepMap e a)^[i] y = e (a * (i : ℤ_[p]) +ᵥ e.symm y) ∧
    (stepMap e a)^[i] y ∈ domain e a := by
  have hs (j : ℕ) : a * ((j+1 : ℕ) : ℤ_[p]) +ᵥ e.symm y =
      a +ᵥ (a * (j : ℤ_[p]) +ᵥ e.symm y) := by
    rw [Nat.cast_succ, mul_add, mul_one, add_comm, add_vadd]
  have hi : (stepMap e a)^[i] y = e (a * (i : ℤ_[p]) +ᵥ e.symm y) := by
    induction i with
    | zero => simp [e.right_inv hy]
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, hs]
      unfold stepMap
      rw [e.left_inv (h i)]
  refine ⟨hi, ?_⟩
  rw [hi]
  refine ⟨e.map_source (h i), ?_⟩
  change a +ᵥ e.symm (e (a * (i : ℤ_[p]) +ᵥ e.symm y)) ∈ e.source
  rw [e.left_inv (h i), ← hs]
  exact h _

omit [T2Space Y] in
private theorem uniform_return {K : Set Y} (hK : IsCompact K) (hs : K ⊆ e.source)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ j : ℕ, ∀ (z : ℤ_[p]) (x : Y), x ∈ K →
      dist (e (((p : ℤ_[p]) ^ j * z) +ᵥ x)) (e x) < ε := by
  let W : Set (ℤ_[p] × Y) := {q | dist (e (q.1 +ᵥ q.2)) (e q.2) < ε}
  have hsub : ({0} : Set ℤ_[p]) ×ˢ K ⊆ interior W := by
    rintro ⟨a,x⟩ ⟨ha,hx⟩
    change a = 0 at ha
    subst a
    have hc : ContinuousAt (fun q : ℤ_[p] × Y => dist (e (q.1 +ᵥ q.2)) (e q.2)) (0,x) :=
      ((e.continuousAt (by simpa using hs hx : (0 : ℤ_[p]) +ᵥ x ∈ e.source)).comp
        (f := fun q : ℤ_[p] × Y => q.1 +ᵥ q.2) continuous_vadd.continuousAt).dist
        ((e.continuousAt (hs hx)).comp (f := fun q : ℤ_[p] × Y => q.2) continuous_snd.continuousAt)
    exact mem_interior_iff_mem_nhds.mpr
      (hc.preimage_mem_nhds (gt_mem_nhds (by simpa using hε)))
  obtain ⟨V, B, hv, _, h0, hB, hVB⟩ :=
    generalized_tube_lemma isCompact_singleton hK isOpen_interior hsub
  obtain ⟨j,hj⟩ := exists_pow_vadd_compact_subset p (isCompact_singleton (x := (0 : ℤ_[p]))) hv h0
  refine ⟨j, fun z x hx => ?_⟩
  have hz : (p : ℤ_[p]) ^ j * z ∈ V := by
    simpa using hj z 0 (Set.mem_singleton _)
  change ((p : ℤ_[p]) ^ j * z,x) ∈ W
  exact interior_subset (hVB (show ((p : ℤ_[p]) ^ j * z,x) ∈ V ×ˢ B from ⟨hz, hB hx⟩))

omit [T2Space Y] in
private theorem local_period (h1 : H1) (hn : n = 2 ∨ n = 3) {x : Y} (hx : x ∈ e.source) :
    ∃ k, x ∈ interior (fixed (p := p) Y k) := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source hx))
  let K := e.symm '' closedBall (e x) r
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_invFun.mono hb)
  have hKs : K ⊆ e.source := image_subset_iff.mpr (fun _ hy => e.map_target (hb hy))
  obtain ⟨k,hk⟩ := exists_pow_vadd_compact_subset p hK e.open_source hKs
  let a := (p : ℤ_[p]) ^ k
  have hi (y) (hy : y ∈ closedBall (e x) r) :=
    chart_iterate e a (hb hy) (fun i => hk i _ (mem_image_of_mem _ hy))
  obtain ⟨ho,hc,hin⟩ := chart_map e a
  have ret : ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, ∀ m : ℕ, ∀ y ∈ closedBall (e x) r,
      dist ((stepMap e a)^[p ^ j * m] y) y < ε := by
    intro ε hε
    obtain ⟨j,hj⟩ := uniform_return (p := p) e hK hKs ε hε
    refine ⟨j, fun m y hy => ?_⟩
    rw [(hi y hy _).1, Nat.cast_mul, Nat.cast_pow, show a * ((p : ℤ_[p]) ^ j * m) =
      (p : ℤ_[p]) ^ j * (a * m) by ring]
    have h := hj (a * m) _ (mem_image_of_mem _ hy)
    rw [e.right_inv (hb hy)] at h
    exact h
  obtain ⟨j,hj⟩ := h1 n hn p Fact.out (e x) r hr _ _ ho hc hin
    (fun i y hy => (hi y hy i).2) ret
  refine ⟨k+j, mem_interior.mpr ⟨e.source ∩ e ⁻¹' ball (e x) r, ?_,
    e.isOpen_inter_preimage isOpen_ball, hx, mem_ball_self hr⟩⟩
  rintro z ⟨hz,hz'⟩
  have h := hj (e z) hz'
  rw [(hi _ (ball_subset_closedBall hz') _).1, e.left_inv hz, Nat.cast_pow] at h
  change (p : ℤ_[p]) ^ (k+j) +ᵥ z = z
  rw [pow_add]
  have hzK : z ∈ K := ⟨e z, ball_subset_closedBall hz', e.left_inv hz⟩
  exact e.injOn (hk _ z hzK) hz h

/-- At a frontier point, one extra factor of p in a local period can
be removed by prime order rigidity. -/
private theorem descend (h2 : H2) (hn : n = 2 ∨ n = 3) {x : Y} (hx : x ∈ e.source)
    {k : ℕ} (hcl : x ∈ closure (interior (fixed (p := p) Y k)))
    (hnext : x ∈ interior (fixed (p := p) Y (k+1))) :
    x ∈ interior (fixed (p := p) Y k) := by
  let a := (p : ℤ_[p]) ^ k
  have hclosed : IsClosed (fixed (p := p) Y k) :=
    isClosed_eq (continuous_const.vadd continuous_id) continuous_id
  have hf := closure_minimal interior_subset hclosed hcl
  let W := e.source ∩ interior (fixed (p := p) Y (k+1))
  let N := (fun q : ℤ_[p] × Y => a * q.1 +ᵥ q.2) ⁻¹' W
  have hN : IsOpen N := (e.open_source.inter isOpen_interior).preimage
    ((continuous_const.mul continuous_fst).vadd continuous_snd)
  have hs : (univ : Set ℤ_[p]) ×ˢ ({x} : Set Y) ⊆ N := by
    rintro ⟨z,y⟩ ⟨_,hy⟩
    change y = x at hy
    subst y
    change a * z +ᵥ x ∈ W
    rw [show a * z +ᵥ x = x from fixed_multiples hf z]
    exact ⟨hx,hnext⟩
  obtain ⟨A,B,_,hb,hA,hB,hAB⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hN hs
  have hmem : e x ∈ e.target ∩ e.symm ⁻¹' (B ∩ W) :=
    ⟨e.map_source hx, by
      rw [mem_preimage, e.left_inv hx]
      exact ⟨hB (mem_singleton x),hx,hnext⟩⟩
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp
    (e.symm.isOpen_inter_preimage (hb.inter (e.open_source.inter isOpen_interior))) _ hmem
  have hi (y) (hy : y ∈ ball (e x) r) :=
    chart_iterate e a (hball hy).1 (fun i =>
      (show a * (i : ℤ_[p]) +ᵥ e.symm y ∈ W from
        hAB (show ((i : ℤ_[p]), e.symm y) ∈ A ×ˢ B from ⟨hA trivial, (hball hy).2.1⟩)).1)
  have hp (y) (hy : y ∈ ball (e x) r) : (stepMap e a)^[p] y = y := by
    have he : (p : ℤ_[p]) ^ (k+1) +ᵥ e.symm y = e.symm y :=
      show e.symm y ∈ fixed (p := p) Y (k+1) from interior_subset (hball hy).2.2.2
    rw [pow_succ] at he
    rw [(hi y hy p).1, show a * (p : ℤ_[p]) +ᵥ e.symm y = e.symm y from he,
      e.right_inv (hball hy).1]
  obtain ⟨z,hz,hfix⟩ := mem_closure_iff.mp hcl (e.source ∩ e ⁻¹' ball (e x) r)
    (e.isOpen_inter_preimage isOpen_ball) ⟨hx, mem_ball_self hr⟩
  let V := ball (e x) r ∩ (e.target ∩ e.symm ⁻¹' interior (fixed (p := p) Y k))
  have hv : IsOpen V := isOpen_ball.inter (e.symm.isOpen_inter_preimage isOpen_interior)
  have hvne : V.Nonempty := ⟨e z,hz.2,e.map_source hz.1,by
    rw [mem_preimage, e.left_inv hz.1]
    exact hfix⟩
  have hvf : ∀ y ∈ V, stepMap e a y = y := by
    intro y hy
    have he : a +ᵥ e.symm y = e.symm y :=
      show e.symm y ∈ fixed (p := p) Y k from interior_subset hy.2.2
    unfold stepMap
    rw [he,e.right_inv hy.2.1]
  obtain ⟨ho,hc,hin⟩ := chart_map e a
  have hid := h2 n hn p Fact.out (e x) r hr _ _ ho hc hin
    (fun i y hy => (hi y hy i).2) hp ⟨V,hv,hvne,inter_subset_left,hvf⟩
  refine mem_interior.mpr ⟨e.source ∩ e ⁻¹' ball (e x) r, ?_,
    e.isOpen_inter_preimage isOpen_ball, hx, mem_ball_self hr⟩
  rintro t ⟨ht,ht'⟩
  have htB : t ∈ B := by
    have hh : e.symm (e t) ∈ B := (hball ht').2.1
    rwa [e.left_inv ht] at hh
  have hat : a * 1 +ᵥ t ∈ W :=
    hAB (show ((1 : ℤ_[p]),t) ∈ A ×ˢ B from ⟨hA trivial,htB⟩)
  rw [mul_one] at hat
  have he := hid (e t) ht'
  unfold stepMap at he
  rw [e.left_inv ht] at he
  exact e.injOn hat.1 ht he

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1.H1 := by
  intro h1 h2 d hd X _ _ _ _ _ q _ _ _ hfaith
  let F := fixed (p := q) X
  have hloc (x : X) : ∃ k, x ∈ interior (F k) :=
    local_period (chartAt (EuclideanSpace ℝ (Fin d)) x) h1 hd (mem_chart_source _ x)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨k,hk⟩ := hloc x₀
  have hc : IsClosed (interior (F k)) := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    obtain ⟨j,hj⟩ := hloc x
    have hm : Monotone F := fixed_mono
    have hdwn : ∀ i : ℕ, x ∈ interior (F (k+i)) → x ∈ interior (F k) := by
      intro i
      induction i with
      | zero => exact fun h => h
      | succ i ih =>
        intro hi
        apply ih
        exact descend (chartAt (EuclideanSpace ℝ (Fin d)) x) h2 hd (mem_chart_source _ x)
          (closure_mono (interior_mono (hm (Nat.le_add_right k i))) hx) hi
    exact hdwn j (interior_mono (hm (Nat.le_add_left j k)) hj)
  have hu := (show IsClopen (interior (F k)) from ⟨hc,isOpen_interior⟩).eq_univ ⟨x₀,hk⟩
  have hzero : (q : ℤ_[q]) ^ k = 0 := by
    apply hfaith.eq_of_vadd_eq_vadd
    intro x
    rw [zero_vadd]
    have hx : x ∈ interior (F k) := hu.symm ▸ mem_univ x
    exact show x ∈ F k from interior_subset hx
  exact pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero) hzero

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H1_R2
