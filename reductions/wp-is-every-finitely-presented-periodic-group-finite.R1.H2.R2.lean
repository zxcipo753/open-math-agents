import OMAReductions.R_wp_is_every_finitely_presented_periodic_group_finite_R1

/-!
# Testing finite sets of relations on just infinite and simple images

The two tests below ask for a word of infinite order modulo a finite set of
relations valid in a specified marked group. Neither test requires that
these relations present the marked group.

First maximize the kernel subject to infinite index. Finite generation of
every finite-index subgroup ensures that chains have upper bounds. In the
resulting just infinite group, either finite quotients separate points or
their common kernel has finite index. In the second case a maximal proper
normal subgroup of that kernel gives an infinite simple image.

To use the simple image, pass to a finite-index subgroup of the original
free group. Conjugating each relator by a finite transversal suffices to
recover its full normal closure inside the subgroup.
-/

namespace OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1_H2_R2

open Subgroup

/-- Residually finite just infinite torsion images. -/
def H1 : Prop :=
  ∀ (Q : Type) [Group Q] [Group.FG Q] [Infinite Q], IsMulTorsion Q →
    (∀ U : Subgroup Q, U.Normal → U ≠ ⊥ → U.FiniteIndex) →
    (∀ x : Q, x ≠ 1 → ∃ U : Subgroup Q, U.Normal ∧ U.FiniteIndex ∧ x ∉ U) →
    ∀ (F : Type) [Group F] [IsFreeGroup F] [Group.FG F] (f : F →* Q),
      Function.Surjective f → ∀ T : Set F, T.Finite → T ⊆ (f.ker : Set F) →
        ∃ w : F, ∀ k : ℕ, 0 < k → w ^ k ∉ normalClosure T

/-- Infinite simple torsion images. -/
def H2 : Prop :=
  ∀ (Q : Type) [Group Q] [Group.FG Q] [Infinite Q] [IsSimpleGroup Q],
    IsMulTorsion Q →
    ∀ (F : Type) [Group F] [IsFreeGroup F] [Group.FG F] (f : F →* Q),
      Function.Surjective f → ∀ T : Set F, T.Finite → T ⊆ (f.ker : Set F) →
        ∃ w : F, ∀ k : ℕ, 0 < k → w ^ k ∉ normalClosure T

variable {G : Type} [Group G]

/-- A finite-index union of a nonempty chain is attained. -/
private theorem chain_attains [Group.FG G] {c : Set (Subgroup G)}
    (hne : c.Nonempty) (hc : IsChain (· ≤ ·) c) (hi : (sSup c).FiniteIndex) :
    sSup c ∈ c := by
  let U := sSup c
  let : Group.FG U := fg_of_index_ne_zero U
  obtain ⟨s, hs, hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG U)
  have hgen : closure (U.subtype '' s) = U := by
    rw [← MonoidHom.map_closure, hs]
    exact le_antisymm (map_subtype_le _) (fun x hx => ⟨⟨x,hx⟩,mem_top _,rfl⟩)
  let t := (hfin.image U.subtype).toFinset
  have ht : (t : Set G) = U.subtype '' s := Set.Finite.coe_toFinset _
  have cover : (t : Set G) ⊆ ⋃ V ∈ c, (V : Set G) := by
    intro x hx
    have hxU : x ∈ sSup c := by
      change x ∈ U
      rw [← hgen]
      exact subset_closure (ht ▸ hx)
    obtain ⟨V,hV,hxV⟩ := (mem_sSup_of_directedOn hne hc.directedOn).mp hxU
    exact Set.mem_iUnion₂.mpr ⟨V,hV,hxV⟩
  obtain ⟨V,hV,hsV⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion
    (f := fun V : Subgroup G => (V : Set G)) hne hc.directedOn cover
  have hUV : U ≤ V := by
    rw [← hgen, closure_le, ← ht]
    exact hsV
  exact (le_antisymm (le_sSup hV) hUV) ▸ hV

/-- Maximize a normal subgroup while keeping the quotient infinite. -/
private theorem just_infinite [Group.FG G] [Infinite G] :
    ∃ (N : Subgroup G) (_ : N.Normal), Infinite (G ⧸ N) ∧
      ∀ U : Subgroup (G ⧸ N), U.Normal → U ≠ ⊥ → U.FiniteIndex := by
  let S : Set (Subgroup G) := {N | N.Normal ∧ ¬ N.FiniteIndex}
  have hb : (⊥ : Subgroup G) ∈ S := by
    refine ⟨inferInstance, ?_⟩
    rw [finiteIndex_iff,index_bot,Nat.card_eq_zero_of_infinite]
    simp
  have chain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ u ∈ S, ∀ z ∈ c, z ≤ u := by
    intro c hc hchain y hy
    exact ⟨sSup c, ⟨sSup_normal c (fun V hv => (hc hv).1),
      fun hi => (hc (chain_attains ⟨y,hy⟩ hchain hi)).2 hi⟩, fun _ hz => le_sSup hz⟩
  obtain ⟨N, _, hn, hmax⟩ := zorn_le_nonempty₀ S chain ⊥ hb
  let : N.Normal := hn.1
  refine ⟨N, inferInstance, ⟨fun _ => hn.2 finiteIndex_of_finite_quotient⟩, ?_⟩
  intro U hU hu
  let q := QuotientGroup.mk' N
  have hs : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hk : q.ker = N := QuotientGroup.ker_mk' N
  by_contra hi
  have bad : U.comap q ∈ S := by
    refine ⟨normal_comap q, ?_⟩
    rwa [finiteIndex_iff, index_comap_of_surjective U hs, ← finiteIndex_iff]
  apply hu
  rw [← map_comap_eq_self_of_surjective hs U, Subgroup.map_eq_bot_iff, hk]
  exact hmax bad (hk.ge.trans (ker_le_comap q U))

/-- If finite quotients fail to separate points, the finite residual
has finite index and has no proper finite-index subgroup of its own. -/
private theorem residual_kernel
    (hj : ∀ U : Subgroup G, U.Normal → U ≠ ⊥ → U.FiniteIndex)
    (bad : ¬ ∀ x : G, x ≠ 1 → ∃ U : Subgroup G, U.Normal ∧ U.FiniteIndex ∧ x ∉ U) :
    ∃ D : Subgroup G, D ≠ ⊥ ∧ D.FiniteIndex ∧
      ∀ V : Subgroup D, V.FiniteIndex → V = ⊤ := by
  let I := {U : Subgroup G // U.Normal ∧ U.FiniteIndex}
  let D : Subgroup G := ⨅ U : I, U.val
  have hn : D.Normal := normal_iInf_normal (fun U : I => U.property.1)
  have hb : D ≠ ⊥ := by
    intro he
    apply bad
    intro x hx
    by_contra hc
    have hD : x ∈ D := mem_iInf.mpr fun U =>
      by_contradiction fun h => hc ⟨U.val,U.property.1,U.property.2,h⟩
    exact hx (mem_bot.mp (he ▸ hD))
  have hi := hj D hn hb
  have least (U : Subgroup G) (hu : U.FiniteIndex) : D ≤ U :=
    (iInf_le (fun V : I => V.val)
      ⟨U.normalCore, U.normalCore_normal, finiteIndex_normalCore U⟩).trans U.normalCore_le
  refine ⟨D,hb,hi,?_⟩
  intro V hv
  have hm : (V.map D.subtype).FiniteIndex := by
    rw [finiteIndex_iff, index_map_subtype]
    exact mul_ne_zero hv.index_ne_zero hi.index_ne_zero
  apply top_unique
  intro x _
  obtain ⟨y,hy,hxy⟩ := least _ hm x.property
  exact (Subtype.ext hxy : y = x) ▸ hy

/-- Take a maximal proper normal subgroup. Its quotient cannot be finite. -/
private theorem simple_image [Group.FG G] [Nontrivial G]
    (h : ∀ V : Subgroup G, V.FiniteIndex → V = ⊤) :
    ∃ (N : Subgroup G) (_ : N.Normal), IsSimpleGroup (G ⧸ N) ∧ Infinite (G ⧸ N) := by
  let S : Set (Subgroup G) := {N | N.Normal ∧ N ≠ ⊤}
  have chain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ u ∈ S, ∀ z ∈ c, z ≤ u := by
    intro c hc hchain y hy
    refine ⟨sSup c, ⟨sSup_normal c (fun U hu => (hc hu).1), ?_⟩, fun _ hz => le_sSup hz⟩
    intro he
    exact (hc (chain_attains ⟨y,hy⟩ hchain (by rw [he]; infer_instance))).2 he
  obtain ⟨N, _, hn, hmax⟩ := zorn_le_nonempty₀ S chain ⊥ ⟨inferInstance, bot_ne_top⟩
  let : N.Normal := hn.1
  let q := QuotientGroup.mk' N
  have hs : Function.Surjective q := QuotientGroup.mk'_surjective N
  have : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr hn.2
  refine ⟨N, hn.1, ⟨?_⟩, ⟨fun _ => hn.2 (h N finiteIndex_of_finite_quotient)⟩⟩
  intro U hU
  by_cases ht : U = ⊤
  · exact Or.inr ht
  left
  have hk : q.ker = N := QuotientGroup.ker_mk' N
  have proper : U.comap q ≠ ⊤ := fun he =>
    ht (comap_injective hs (he.trans (comap_top q).symm))
  rw [← map_comap_eq_self_of_surjective hs U, Subgroup.map_eq_bot_iff, hk]
  exact hmax ⟨normal_comap q,proper⟩ (hk.ge.trans (ker_le_comap q U))

/-- Use right coset representatives to rewrite the relations. For each
original relator, all its conjugates lie in the subgroup generated normally
in L by the selected conjugates. The normal core records this simultaneously
for every conjugating element. -/
private theorem transfer_relations (L : Subgroup G) [L.FiniteIndex]
    (T : Set G) (ht : T.Finite) (hle : normalClosure T ≤ L) :
    ∃ U : Set L, U.Finite ∧
      ∀ x : L, x ∈ normalClosure U ↔ x.val ∈ normalClosure T := by
  let : Finite T := ht
  let c (i : (G ⧸ L) × T) : G := (Quotient.out i.1)⁻¹ * i.2.val * Quotient.out i.1
  have hc (i : (G ⧸ L) × T) : c i ∈ normalClosure T := by
    have h := (normalClosure_normal (s := T)).conj_mem i.2.val
      (subset_normalClosure i.2.property) (Quotient.out i.1)⁻¹
    simpa only [inv_inv] using h
  let u (i : (G ⧸ L) × T) : L := ⟨c i, hle (hc i)⟩
  let U := Set.range u
  let K := normalClosure U
  have upper : K ≤ (normalClosure T).comap L.subtype := by
    apply normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    exact hc i
  have lower : normalClosure T ≤ (K.map L.subtype).normalCore := by
    apply normalClosure_le_normal
    intro r hr g
    let a : G ⧸ L := QuotientGroup.mk g⁻¹
    let i : (G ⧸ L) × T := (a,⟨r,hr⟩)
    have hg : g * Quotient.out a ∈ L := by
      have he : (QuotientGroup.mk g⁻¹ : G ⧸ L) = QuotientGroup.mk (Quotient.out a) :=
        (QuotientGroup.out_eq' a).symm
      simpa only [inv_inv] using QuotientGroup.eq.mp he
    let b : L := ⟨g * Quotient.out a, hg⟩
    have hu : u i ∈ K := subset_normalClosure (Set.mem_range_self i)
    refine ⟨b * u i * b⁻¹, (normalClosure_normal (s := U)).conj_mem _ hu b, ?_⟩
    change g * Quotient.out a * ((Quotient.out a)⁻¹ * r * Quotient.out a) *
      (g * Quotient.out a)⁻¹ = g * r * g⁻¹
    group
  refine ⟨U, Set.finite_range u, fun x => ⟨fun hx => upper hx, ?_⟩⟩
  intro hx
  obtain ⟨y,hy,he⟩ := (K.map L.subtype).normalCore_le (lower hx)
  exact (Subtype.ext he : y = x) ▸ hy

/-- Pull back the finite residual to the free group. Passing to this
subgroup preserves finite generation, freeness and finite normal generation
of the relation subgroup. -/
private theorem via_simple (simple : H2) [Group.FG G] (tor : IsMulTorsion G)
    (D : Subgroup G) (hb : D ≠ ⊥) (hi : D.FiniteIndex)
    (hD : ∀ V : Subgroup D, V.FiniteIndex → V = ⊤)
    (F : Type) [Group F] [IsFreeGroup F] [Group.FG F] (f : F →* G)
    (hs : Function.Surjective f) (T : Set F) (ht : T.Finite) (hk : T ⊆ (f.ker : Set F)) :
    ∃ w : F, ∀ k : ℕ, 0 < k → w ^ k ∉ normalClosure T := by
  let : Group.FG D := fg_of_index_ne_zero D
  have : Nontrivial D := (Subgroup.nontrivial_iff_ne_bot D).mpr hb
  obtain ⟨N,hN,hS,hI⟩ := simple_image hD
  have hq := QuotientGroup.mk'_surjective N
  let : Group.FG (D ⧸ N) := Group.fg_of_surjective hq
  have htor := (tor.subgroup D).of_surjective hq
  let L := D.comap f
  have : L.FiniteIndex := by
    rw [finiteIndex_iff,index_comap_of_surjective D hs]
    exact hi.index_ne_zero
  let : Group.FG L := fg_of_index_ne_zero L
  have hle : normalClosure T ≤ f.ker := normalClosure_le_normal hk
  obtain ⟨U,hU,hmem⟩ := transfer_relations L T ht (hle.trans (ker_le_comap f D))
  let p : L →* D := f.subgroupComap D
  have hp : Function.Surjective p := by
    intro d
    obtain ⟨x,hx⟩ := hs d.val
    exact ⟨⟨x,show f x ∈ D by rw [hx]; exact d.property⟩,Subtype.ext hx⟩
  let q := (QuotientGroup.mk' N).comp p
  have hu : U ⊆ (q.ker : Set L) := by
    intro x hx
    have he : p x = 1 := Subtype.ext (MonoidHom.mem_ker.mp
      (hle ((hmem x).mp (subset_normalClosure hx))))
    exact MonoidHom.mem_ker.mpr (by rw [MonoidHom.comp_apply,he,map_one])
  obtain ⟨w,hw⟩ := simple (D ⧸ N) htor L q (hq.comp hp) U hU hu
  exact ⟨w.val, fun k hpos hpow => hw k hpos ((hmem (w ^ k)).mpr hpow)⟩

theorem main : H1 → H2 →
    OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1.H2 := by
  intro resid simple n R _ _ tor
  let T : Set (FreeGroup (Fin n)) := R
  let P := PresentedGroup T
  let π := PresentedGroup.mk T
  have hπ : Function.Surjective π := PresentedGroup.mk_surjective T
  let : Group.FG P := Group.fg_of_surjective hπ
  by_contra hinf
  let : Infinite P := ⟨hinf⟩
  obtain ⟨N,hN,hI,hj⟩ := just_infinite (G := P)
  let Q := P ⧸ N
  let q := QuotientGroup.mk' N
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  let : Group.FG Q := Group.fg_of_surjective hq
  have ht : IsMulTorsion Q := tor.of_surjective hq
  have esc : ∀ (F : Type) [Group F] [IsFreeGroup F] [Group.FG F] (f : F →* Q),
      Function.Surjective f → ∀ T : Set F, T.Finite → T ⊆ (f.ker : Set F) →
        ∃ w : F, ∀ k : ℕ, 0 < k → w ^ k ∉ normalClosure T := by
    by_cases sep : ∀ x : Q, x ≠ 1 → ∃ U : Subgroup Q, U.Normal ∧ U.FiniteIndex ∧ x ∉ U
    · exact resid Q ht hj sep
    obtain ⟨D,hb,hi,hD⟩ := residual_kernel hj sep
    exact via_simple simple ht D hb hi hD
  have hker : T ⊆ ((q.comp π).ker : Set (FreeGroup (Fin n))) := by
    intro r hr
    have he : π r = 1 := PresentedGroup.mk_eq_one_iff.mpr (subset_normalClosure hr)
    exact MonoidHom.mem_ker.mpr (by rw [MonoidHom.comp_apply,he,map_one])
  obtain ⟨w,hw⟩ := esc _ (q.comp π) (hq.comp hπ) T R.finite_toSet hker
  obtain ⟨k,hk,he⟩ := isOfFinOrder_iff_pow_eq_one.mp (tor (π w))
  apply hw k hk
  apply PresentedGroup.mk_eq_one_iff.mp
  rw [map_pow]
  exact he

end OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1_H2_R2
