import OMAStatements.S_burdzy_brownian_trace_inner_points_totally_disconnected

/-!
# Coordinate-Swap Symmetry (`Prod.swap` Homeomorphism Equivariance) and Half-Plane Span Split for Burdzy's Inner-Trace Total Disconnectedness

Unconditionally proves:
1. Topological equivariance of `InnerTracePoints` under the coordinate-swap homeomorphism
   `e = Homeomorph.prodComm ℝ ℝ`:
   `e '' InnerTracePoints (Trace Y X ω) = InnerTracePoints (Trace X Y ω)`.
2. Combining `IndepFun.symm` (`IndepFun X Y P → IndepFun Y X P`) with coordinate-swap equivariance
   reduces planar total disconnectedness (`IsTotallyDisconnected`) to horizontal projection collapse
   (`(Prod.fst '' s).Subsingleton` for every preconnected `s ⊆ InnerTracePoints (Trace X Y ω)`).
3. By the Intermediate Value Theorem (`IsPreconnected.Icc_subset`) on `Prod.fst '' s ⊆ ℝ`, any
   straddling span `p.1 < 0 < q.1` contains a point `r ∈ s` with `r.1 = 0`, reducing horizontal
   collapse cleanly to two half-plane hypotheses:
   - `H1`: almost surely, no preconnected `s ⊆ InnerTracePoints (Trace X Y ω)` contains points
     `p, q ∈ s` with `0 ≤ p.1 < q.1`;
   - `H2`: almost surely, no preconnected `s ⊆ InnerTracePoints (Trace X Y ω)` contains points
     `p, q ∈ s` with `p.1 < q.1 ≤ 0`.
-/

namespace OMA.R_burdzy_brownian_trace_inner_points_totally_disconnected_R1

open MeasureTheory ProbabilityTheory Set OMA.S_burdzy_brownian_trace_inner_points_totally_disconnected
open scoped NNReal

private lemma homeomorph_image_connectedComponentIn {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) (s : Set α) (x : α) :
    e '' connectedComponentIn s x = connectedComponentIn (e '' s) (e x) := by
  by_cases hx : x ∈ s
  · apply Set.Subset.antisymm
    · have hpre : IsPreconnected (e '' connectedComponentIn s x) :=
        isPreconnected_connectedComponentIn.image e e.continuous.continuousOn
      have hsub : e '' connectedComponentIn s x ⊆ e '' s :=
        Set.image_mono (connectedComponentIn_subset s x)
      have hmem : e x ∈ e '' connectedComponentIn s x :=
        ⟨x, mem_connectedComponentIn hx, rfl⟩
      exact hpre.subset_connectedComponentIn hmem hsub
    · intro y hy
      have hpre : IsPreconnected (e.symm '' connectedComponentIn (e '' s) (e x)) :=
        isPreconnected_connectedComponentIn.image e.symm e.symm.continuous.continuousOn
      have hsub : e.symm '' connectedComponentIn (e '' s) (e x) ⊆ s := by
        rintro z ⟨w, hw, rfl⟩
        have hws : w ∈ e '' s := connectedComponentIn_subset _ _ hw
        rcases hws with ⟨u, hu, rfl⟩
        simpa using hu
      have hmem : x ∈ e.symm '' connectedComponentIn (e '' s) (e x) :=
        ⟨e x, mem_connectedComponentIn ⟨x, hx, rfl⟩, by simp⟩
      have hinc := hpre.subset_connectedComponentIn hmem hsub
      exact ⟨e.symm y, hinc ⟨y, hy, rfl⟩, by simp⟩
  · have hnx : e x ∉ e '' s := by
      rintro ⟨u, hu, heq⟩
      exact hx (e.injective heq ▸ hu)
    rw [connectedComponentIn_eq_empty hx, connectedComponentIn_eq_empty hnx, Set.image_empty]

private lemma homeomorph_image_frontier {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) (s : Set α) :
    e '' frontier s = frontier (e '' s) := by
  rw [frontier, frontier, Set.image_sdiff e.injective, e.image_closure, e.image_interior]

private lemma swap_image_innerTracePoints (T : Set Plane) :
    let e : Plane ≃ₜ Plane := Homeomorph.prodComm ℝ ℝ
    e '' InnerTracePoints T = InnerTracePoints (e '' T) := by
  intro e
  unfold InnerTracePoints
  rw [Set.image_sdiff e.injective]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨z, ⟨x, hx, hz⟩, rfl⟩
    refine ⟨e x, ?_, ?_⟩
    · intro hmem
      rcases hmem with ⟨u, hu, heq⟩
      exact hx (e.injective heq ▸ hu)
    · have hcompl : (e '' T)ᶜ = e '' Tᶜ := by
        ext w
        simp only [Set.mem_compl_iff, Set.mem_image]
        constructor
        · intro hw
          exact ⟨e.symm w, fun h => hw ⟨e.symm w, h, by simp⟩, by simp⟩
        · rintro ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
          exact hu (e.injective heq ▸ hv)
      rw [hcompl, ← homeomorph_image_connectedComponentIn e, ← homeomorph_image_frontier e]
      exact ⟨z, hz, rfl⟩
  · rintro ⟨x', hx', hy⟩
    have hcompl : (e '' T)ᶜ = e '' Tᶜ := by
      ext w
      simp only [Set.mem_compl_iff, Set.mem_image]
      constructor
      · intro hw
        exact ⟨e.symm w, fun h => hw ⟨e.symm w, h, by simp⟩, by simp⟩
      · rintro ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
        exact hu (e.injective heq ▸ hv)
    have hx'e : e.symm x' ∈ Tᶜ := by
      intro hmem
      exact hx' ⟨e.symm x', hmem, by simp⟩
    have hEq : frontier (connectedComponentIn (e '' T)ᶜ x') =
        e '' frontier (connectedComponentIn Tᶜ (e.symm x')) := by
      rw [hcompl, ← e.apply_symm_apply x', ← homeomorph_image_connectedComponentIn e,
        ← homeomorph_image_frontier e]
      simp
    rw [hEq] at hy
    rcases hy with ⟨z, hz, rfl⟩
    exact ⟨z, ⟨e.symm x', hx'e, hz⟩, rfl⟩

private lemma swap_image_trace {Ω : Type} (X Y : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    (Homeomorph.prodComm ℝ ℝ) '' Trace Y X ω = Trace X Y ω := by
  ext p
  simp only [Trace, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(Y t ω, X t ω), ⟨t, ht, rfl⟩, rfl⟩

private lemma fst_subsingleton_of_halfplanes (K : Set Plane)
    (hpos : ∀ s ⊆ K, IsPreconnected s → ¬ ∃ p ∈ s, ∃ q ∈ s, 0 ≤ p.1 ∧ p.1 < q.1)
    (hneg : ∀ s ⊆ K, IsPreconnected s → ¬ ∃ p ∈ s, ∃ q ∈ s, p.1 < q.1 ∧ q.1 ≤ 0) :
    ∀ s ⊆ K, IsPreconnected s → (Prod.fst '' s).Subsingleton := by
  intro s hs hpre
  rintro x ⟨p, hp, rfl⟩ y ⟨q, hq, rfl⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · by_cases hp0 : 0 ≤ p.1
    · exact hpos s hs hpre ⟨p, hp, q, hq, hp0, hlt⟩
    · by_cases hq0 : q.1 ≤ 0
      · exact hneg s hs hpre ⟨p, hp, q, hq, hlt, hq0⟩
      · have hpre_fst : IsPreconnected (Prod.fst '' s) :=
          hpre.image Prod.fst continuous_fst.continuousOn
        have h0mem : (0 : ℝ) ∈ Prod.fst '' s :=
          hpre_fst.Icc_subset ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ ⟨by linarith, by linarith⟩
        obtain ⟨r, hr, hr0⟩ := h0mem
        exact hpos s hs hpre ⟨r, hr, q, hq, by linarith, by linarith⟩
  · by_cases hq0 : 0 ≤ q.1
    · exact hpos s hs hpre ⟨q, hq, p, hp, hq0, hgt⟩
    · by_cases hp0 : p.1 ≤ 0
      · exact hneg s hs hpre ⟨q, hq, p, hp, hgt, hp0⟩
      · have hpre_fst : IsPreconnected (Prod.fst '' s) :=
          hpre.image Prod.fst continuous_fst.continuousOn
        have h0mem : (0 : ℝ) ∈ Prod.fst '' s :=
          hpre_fst.Icc_subset ⟨q, hq, rfl⟩ ⟨p, hp, rfl⟩ ⟨by linarith, by linarith⟩
        obtain ⟨r, hr, hr0⟩ := h0mem
        exact hpos s hs hpre ⟨r, hr, p, hp, by linarith, by linarith⟩

/-- Almost surely, no preconnected subset of `InnerTracePoints (Trace X Y ω)` spans a nontrivial
interval in the nonnegative x-half-plane (`0 ≤ p.1 < q.1`). -/
def H1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ≥0 → Ω → ℝ), IsBrownianReal X P → IsBrownianReal Y P →
    IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P →
    ∀ᵐ ω ∂P, ∀ s ⊆ InnerTracePoints (Trace X Y ω), IsPreconnected s →
      ¬ ∃ p ∈ s, ∃ q ∈ s, 0 ≤ p.1 ∧ p.1 < q.1

/-- Almost surely, no preconnected subset of `InnerTracePoints (Trace X Y ω)` spans a nontrivial
interval in the nonpositive x-half-plane (`p.1 < q.1 ≤ 0`). -/
def H2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ≥0 → Ω → ℝ), IsBrownianReal X P → IsBrownianReal Y P →
    IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P →
    ∀ᵐ ω ∂P, ∀ s ⊆ InnerTracePoints (Trace X Y ω), IsPreconnected s →
      ¬ ∃ p ∈ s, ∃ q ∈ s, p.1 < q.1 ∧ q.1 ≤ 0

theorem main : H1 → H2 →
    type_of% @OMA.S_burdzy_brownian_trace_inner_points_totally_disconnected.main := by
  intro h1 h2 Ω _ P _ X Y hX hY hIndep
  have hIndepSymm : IndepFun (fun ω t => Y t ω) (fun ω t => X t ω) P := hIndep.symm
  have hXY1 := h1 Ω P X Y hX hY hIndep
  have hXY2 := h2 Ω P X Y hX hY hIndep
  have hYX1 := h1 Ω P Y X hY hX hIndepSymm
  have hYX2 := h2 Ω P Y X hY hX hIndepSymm
  filter_upwards [hXY1, hXY2, hYX1, hYX2] with ω hxy1 hxy2 hyx1 hyx2
  have hfst := fst_subsingleton_of_halfplanes (InnerTracePoints (Trace X Y ω)) hxy1 hxy2
  have hfst_swap := fst_subsingleton_of_halfplanes (InnerTracePoints (Trace Y X ω)) hyx1 hyx2
  intro s hs hpre
  have h1s : (Prod.fst '' s).Subsingleton := hfst s hs hpre
  let e : Plane ≃ₜ Plane := Homeomorph.prodComm ℝ ℝ
  have hs_swap : e '' s ⊆ InnerTracePoints (Trace Y X ω) := by
    have hEq : e '' InnerTracePoints (Trace X Y ω) = InnerTracePoints (Trace Y X ω) := by
      rw [swap_image_innerTracePoints, swap_image_trace]
    rw [← hEq]
    exact Set.image_mono hs
  have hpre_swap : IsPreconnected (e '' s) := hpre.image e e.continuous.continuousOn
  have h2s : (Prod.fst '' (e '' s)).Subsingleton := hfst_swap (e '' s) hs_swap hpre_swap
  intro p hp q hq
  apply Prod.ext
  · exact h1s ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
  · have hp' : p.2 ∈ Prod.fst '' (e '' s) := ⟨e p, ⟨p, hp, rfl⟩, rfl⟩
    have hq' : q.2 ∈ Prod.fst '' (e '' s) := ⟨e q, ⟨q, hq, rfl⟩, rfl⟩
    exact h2s hp' hq'

end OMA.R_burdzy_brownian_trace_inner_points_totally_disconnected_R1
