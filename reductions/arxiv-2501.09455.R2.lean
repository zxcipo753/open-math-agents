import OMAStatements.S_arxiv_2501_09455

/-!
# Reduce arxiv-2501.09455 by lowering to Type and splitting compactness and connectedness

Uses separability and Hausdorff separation to lower any ambient topological group `G` across
universes to `Shrink.{0} G : Type` via `Shrink.homeomorph` and `Shrink.mulEquiv`, and splits
the Cantor-space embedding problem into compact groups (`H1`), non-compact connected groups
(`H2`), and non-compact disconnected groups (`H3`).
-/

namespace OMA.R_arxiv_2501_09455_R2

open TopologicalSpace

/-- Compact separable metrizable Baire CDH topological groups without isolated points embed Cantor space. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MetrizableSpace G] [SeparableSpace G] [BaireSpace G] [CompactSpace G],
    (∀ x : G, ¬ IsOpen ({x} : Set G)) →
    (∀ D E : Set G, D.Countable → E.Countable → Dense D → Dense E →
      ∃ h : G ≃ₜ G, h '' D = E) →
    ∃ f : (ℕ → Bool) → G, Topology.IsEmbedding f

/-- Non-compact connected separable metrizable Baire CDH topological groups without isolated points embed Cantor space. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MetrizableSpace G] [SeparableSpace G] [BaireSpace G] [ConnectedSpace G],
    ¬ CompactSpace G →
    (∀ x : G, ¬ IsOpen ({x} : Set G)) →
    (∀ D E : Set G, D.Countable → E.Countable → Dense D → Dense E →
      ∃ h : G ≃ₜ G, h '' D = E) →
    ∃ f : (ℕ → Bool) → G, Topology.IsEmbedding f

/-- Non-compact disconnected separable metrizable Baire CDH topological groups without isolated points embed Cantor space. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MetrizableSpace G] [SeparableSpace G] [BaireSpace G],
    ¬ CompactSpace G → ¬ ConnectedSpace G →
    (∀ x : G, ¬ IsOpen ({x} : Set G)) →
    (∀ D E : Set G, D.Countable → E.Countable → Dense D → Dense E →
      ∃ h : G ≃ₜ G, h '' D = E) →
    ∃ f : (ℕ → Bool) → G, Topology.IsEmbedding f

private lemma small_of_separable_t2 (X : Type*) [TopologicalSpace X] [SeparableSpace X] [T2Space X] :
    Small.{0} X := by
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
  have _ : Countable D := hDc.to_subtype
  let φ : X → Set (Set D) := fun x => {U : Set D | x ∈ closure ((Subtype.val '' U) : Set X)}
  have hφ : Function.Injective φ := by
    intro x y hxy
    by_contra hne
    obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := t2_separation hne
    let A : Set D := Subtype.val ⁻¹' U
    have hxA : x ∈ closure (Subtype.val '' A) := by
      rw [mem_closure_iff]
      intro W hWo hxW
      rcases hDd.inter_open_nonempty (U ∩ W) (hUo.inter hWo) ⟨x, hxU, hxW⟩ with ⟨z, ⟨hzU, hzW⟩, hzD⟩
      exact ⟨z, hzW, ⟨⟨z, hzD⟩, hzU, rfl⟩⟩
    have hyA : y ∈ closure (Subtype.val '' A) := by
      have hmem : A ∈ φ x := hxA
      rw [hxy] at hmem
      exact hmem
    have hsubU : Subtype.val '' A ⊆ U := by
      rintro _ ⟨d, hd, rfl⟩; exact hd
    rcases mem_closure_iff.mp hyA V hVo hyV with ⟨z, hzV, hzA⟩
    exact Set.disjoint_left.mp hdisj (hsubU hzA) hzV
  exact small_of_injective hφ

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2501_09455.main := by
  intro h1 h2 h3 G _ _ _ _ _ _ hNoIso hCDH
  have : Small.{0} G := small_of_separable_t2 G
  let e : G ≃ₜ Shrink.{0} G := Shrink.homeomorph G
  let me : Shrink.{0} G ≃ₜ* G :=
    { Shrink.mulEquiv with
      continuous_toFun := e.symm.continuous
      continuous_invFun := e.continuous }
  have : IsTopologicalGroup (Shrink.{0} G) := me.isTopologicalGroup
  have : MetrizableSpace (Shrink.{0} G) := e.symm.isEmbedding.metrizableSpace
  have : SeparableSpace (Shrink.{0} G) := e.symm.isOpenEmbedding.separableSpace
  have : BaireSpace (Shrink.{0} G) := e.baireSpace
  have hNoIso' : ∀ x : Shrink.{0} G, ¬ IsOpen ({x} : Set (Shrink.{0} G)) := by
    intro x hx
    apply hNoIso (e.symm x)
    have hpre : e ⁻¹' ({x} : Set (Shrink.{0} G)) = {e.symm x} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact e.toEquiv.eq_symm_apply.symm
    rw [← hpre]
    exact hx.preimage e.continuous
  have hCDH' : ∀ D E : Set (Shrink.{0} G), D.Countable → E.Countable → Dense D → Dense E →
      ∃ h : Shrink.{0} G ≃ₜ Shrink.{0} G, h '' D = E := by
    intro D E hDc hEc hDd hEd
    have hDc' : (e.symm '' D).Countable := hDc.image _
    have hEc' : (e.symm '' E).Countable := hEc.image _
    have hDd' : Dense (e.symm '' D) := e.symm.surjective.denseRange.dense_image e.symm.continuous hDd
    have hEd' : Dense (e.symm '' E) := e.symm.surjective.denseRange.dense_image e.symm.continuous hEd
    obtain ⟨φ, hφ⟩ := hCDH (e.symm '' D) (e.symm '' E) hDc' hEc' hDd' hEd'
    refine ⟨(e.symm.trans φ).trans e, ?_⟩
    ext y
    simp only [Homeomorph.trans_apply, Set.mem_image]
    constructor
    · rintro ⟨x, hxD, rfl⟩
      have hx' : φ (e.symm x) ∈ e.symm '' E := by
        rw [← hφ]; exact ⟨e.symm x, ⟨x, hxD, rfl⟩, rfl⟩
      rcases hx' with ⟨z, hzE, hzEq⟩
      have hzy : z = e (φ (e.symm x)) := by simpa using congrArg e hzEq
      exact hzy ▸ hzE
    · intro hyE
      have hy' : e.symm y ∈ φ '' (e.symm '' D) := by
        rw [hφ]; exact ⟨y, hyE, rfl⟩
      rcases hy' with ⟨_, ⟨x, hxD, rfl⟩, hxEq⟩
      exact ⟨x, hxD, by simpa using congrArg e hxEq⟩
  have hex : ∃ f : (ℕ → Bool) → Shrink.{0} G, Topology.IsEmbedding f := by
    by_cases hcomp : CompactSpace (Shrink.{0} G)
    · exact h1 (Shrink.{0} G) hNoIso' hCDH'
    · by_cases hconn : ConnectedSpace (Shrink.{0} G)
      · exact h2 (Shrink.{0} G) hcomp hNoIso' hCDH'
      · exact h3 (Shrink.{0} G) hcomp hconn hNoIso' hCDH'
  obtain ⟨f, hf⟩ := hex
  exact ⟨e.symm ∘ f, e.symm.isEmbedding.comp hf⟩

end OMA.R_arxiv_2501_09455_R2
