import OMAStatements.S_arxiv_2610_37334

/-!
# Reduce arxiv-2610.37334 by lowering finitely presented groups to Type and splitting rationality directions

Lowers any finitely presented group `G` across universes via `Shrink.{0} G : Type` using
countability of finitely generated groups, transports finite presentation, virtual abelianness,
and the conjugacy growth series across the group isomorphism, and splits the equivalence into
the forward direction (`H1`), the reverse direction for abelian groups (`H2`), and the reverse
direction for non-abelian virtually abelian groups (`H3`).
-/

namespace OMA.R_arxiv_2610_37334_R2

open OMA.S_arxiv_2610_37334

private theorem hasFinitePresentation_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hfp : HasFinitePresentation G) : HasFinitePresentation H := by
  rcases hfp with ⟨a, rels, φ, hsurj, hker⟩
  refine ⟨a, rels, e.toMonoidHom.comp φ, e.surjective.comp hsurj, ?_⟩
  ext w
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply]
  change e (φ w) = 1 ↔ w ∈ Subgroup.normalClosure (rels : Set (FreeGroup (Fin a)))
  rw [map_eq_one_iff e e.injective, ← MonoidHom.mem_ker, hker]

private theorem virtuallyAbelian_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    VirtuallyAbelian G ↔ VirtuallyAbelian H := by
  constructor
  · rintro ⟨K, hfin, hcomm⟩
    refine ⟨K.map e.toMonoidHom, ?_, ?_⟩
    · have hfi : K.index = (K.map e.toMonoidHom).index := by
        exact (Subgroup.index_map_equiv K e).symm
      rw [Subgroup.finiteIndex_iff] at hfin ⊢
      omega
    · rintro ⟨x, ⟨a, ha, rfl⟩⟩ ⟨y, ⟨b, hb, rfl⟩⟩
      apply Subtype.ext
      have h := congrArg Subtype.val (hcomm ⟨a, ha⟩ ⟨b, hb⟩)
      change e a * e b = e b * e a; rw [← map_mul, ← map_mul]; exact congrArg e h
  · rintro ⟨K, hfin, hcomm⟩
    refine ⟨K.map e.symm.toMonoidHom, ?_, ?_⟩
    · have hfi : K.index = (K.map e.symm.toMonoidHom).index := by
        exact (Subgroup.index_map_equiv K e.symm).symm
      rw [Subgroup.finiteIndex_iff] at hfin ⊢
      omega
    · rintro ⟨x, ⟨a, ha, rfl⟩⟩ ⟨y, ⟨b, hb, rfl⟩⟩
      apply Subtype.ext
      have h := congrArg Subtype.val (hcomm ⟨a, ha⟩ ⟨b, hb⟩)
      change e.symm a * e.symm b = e.symm b * e.symm a; rw [← map_mul, ← map_mul]; exact congrArg e.symm h

private theorem conjugacyGrowth_map {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (S : Finset G) :
    conjugacyGrowth (S.map e.toEquiv.toEmbedding) = conjugacyGrowth S := by
  classical
  ext n
  simp only [conjugacyGrowth, PowerSeries.coeff_mk]
  congr 1
  let f : ConjClasses G → ConjClasses H := ConjClasses.map e.toMonoidHom
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ h
    obtain ⟨g₁, rfl⟩ := ConjClasses.mk_surjective c₁
    obtain ⟨g₂, rfl⟩ := ConjClasses.mk_surjective c₂
    change ConjClasses.mk (e g₁) = ConjClasses.mk (e g₂) at h
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at h ⊢
    rcases h with ⟨u, hu⟩
    refine ⟨e.symm u, ?_⟩
    apply e.injective
    simpa [map_mul, map_inv] using hu
  have himg : ((Finset.range (n + 1)).biUnion (classesOfWords (S.map e.toEquiv.toEmbedding))) =
      ((Finset.range (n + 1)).biUnion (classesOfWords S)).image f := by
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, classesOfWords]
    constructor
    · rintro ⟨k, hk, w, _, rfl⟩
      let w0 : Fin k → ↥S := fun i =>
        ⟨e.symm (w i).val, by
          have hw := (w i).property
          rcases Finset.mem_map.mp hw with ⟨a, ha, hae⟩
          have : e.symm (w i).val = a := by simp [← hae]
          exact this ▸ ha⟩
      refine ⟨ConjClasses.mk (List.ofFn fun i => (w0 i).val).prod, ⟨k, hk, w0, Finset.mem_univ _, rfl⟩, ?_⟩
      change ConjClasses.mk (e (List.ofFn fun i => (w0 i).val).prod) =
        ConjClasses.mk (List.ofFn fun i => (w i).val).prod
      congr 1
      rw [map_list_prod, List.map_ofFn]
      congr 1
      apply congrArg List.ofFn
      funext i
      simp [w0]
    · rintro ⟨_, ⟨k, hk, w, _, rfl⟩, rfl⟩
      let w1 : Fin k → ↥(S.map e.toEquiv.toEmbedding) := fun i =>
        ⟨e (w i).val, Finset.mem_map.mpr ⟨(w i).val, (w i).property, rfl⟩⟩
      refine ⟨k, hk, w1, Finset.mem_univ _, ?_⟩
      change ConjClasses.mk (List.ofFn fun i => e (w i).val).prod =
        ConjClasses.mk (e (List.ofFn fun i => (w i).val).prod)
      rw [map_list_prod, List.map_ofFn]
      rfl
  rw [himg, Finset.card_image_of_injective _ hf_inj]

/-- Forward direction: rationality of conjugacy growth implies virtual abelianness. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], HasFinitePresentation G →
    ∀ S : Finset G, (∀ a ∈ S, a⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
      RationalSeries (conjugacyGrowth S) → VirtuallyAbelian G

/-- Reverse direction for abelian finitely presented groups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], HasFinitePresentation G → (∀ a b : G, a * b = b * a) →
    ∀ S : Finset G, (∀ a ∈ S, a⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
      RationalSeries (conjugacyGrowth S)

/-- Reverse direction for non-abelian virtually abelian finitely presented groups. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G], HasFinitePresentation G → VirtuallyAbelian G →
    (∃ a b : G, a * b ≠ b * a) →
    ∀ S : Finset G, (∀ a ∈ S, a⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
      RationalSeries (conjugacyGrowth S)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2610_37334.main := by
  intro h1 h2 h3 G _ hfp S hsym hgen
  rcases hfp with ⟨a, rels, φ, hsurj, hker⟩
  have hfp0 : HasFinitePresentation G := ⟨a, rels, φ, hsurj, hker⟩
  let Q := FreeGroup (Fin a) ⧸ φ.ker
  let e : G ≃* Q := (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).symm
  let S' : Finset Q := S.map e.toEquiv.toEmbedding
  have hfp' : HasFinitePresentation Q := hasFinitePresentation_of_mulEquiv e hfp0
  have hsym' : ∀ x ∈ S', x⁻¹ ∈ S' := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact Finset.mem_map.mpr ⟨y⁻¹, hsym y hy, map_inv e y⟩
  have hgen' : Subgroup.closure (S' : Set Q) = ⊤ := by
    have hcoe : (S' : Set Q) = (e : G →* Q) '' (S : Set G) := by
      ext y; simp [S']
    rw [hcoe, ← MonoidHom.map_closure, hgen]
    exact Subgroup.map_top_of_surjective _ e.surjective
  rw [virtuallyAbelian_iff e, ← conjugacyGrowth_map e S]
  constructor
  · exact h1 Q hfp' S' hsym' hgen'
  · intro hva
    by_cases hcomm : ∀ x y : Q, x * y = y * x
    · exact h2 Q hfp' hcomm S' hsym' hgen'
    · push Not at hcomm
      exact h3 Q hfp' hva hcomm S' hsym' hgen'

end OMA.R_arxiv_2610_37334_R2
