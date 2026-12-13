import OMAStatements.S_wp_is_every_finitely_presented_periodic_group_finite

/-!
# Finite permutation actions and infinite simple sections

Suppose one permutation degree detects every element detected by any finite
action. Finite generation makes the intersection of the kernels at that
degree a finite-index subgroup. The coset action shows that this subgroup
lies in every finite-index subgroup, even a nonnormal one.

This finite residual has no proper subgroup of finite index. In the
periodic case its abelianization is finite, so the residual is perfect.
If nontrivial, it has an infinite simple quotient by finite generation
and maximality of a proper normal subgroup. The two remaining questions
concern detection in finite actions and exclusion of these simple sections.
-/

namespace OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R2

open Subgroup

variable {G : Type} [Group G]

private theorem finite_homs [Group.FG G] (T : Type) [Group T] [Finite T] :
    Finite (G →* T) := by
  obtain ⟨s, hs, hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let : Finite s := hfin
  apply Finite.of_injective (fun f : G →* T => fun x : s => f x)
  intro f g h
  have agree : Set.EqOn f g s := fun x hx => congrFun h ⟨x, hx⟩
  ext x
  exact MonoidHom.eqOn_closure agree (show x ∈ closure s by rw [hs]; exact mem_top _)

/-- Use the action on all left cosets, then evaluate at the identity coset. -/
private theorem coset_test (U : Subgroup G) [U.FiniteIndex] {x : G}
    (hx : ∀ m : ℕ, ∀ g : G →* Equiv.Perm (Fin m), g x = 1) : x ∈ U := by
  let := Fintype.ofFinite (G ⧸ U)
  let e := (Fintype.equivFin (G ⧸ U)).permCongrHom
  let a := MulAction.toPermHom G (G ⧸ U)
  have he : a x = 1 := e.injective ((hx _ (e.toMonoidHom.comp a)).trans (map_one e).symm)
  have hc : (QuotientGroup.mk (x * 1) : G ⧸ U) = QuotientGroup.mk 1 :=
    DFunLike.congr_fun he (QuotientGroup.mk 1)
  simpa using QuotientGroup.eq.mp hc.symm

private theorem residual [Group.FG G] (d : ℕ)
    (detect : ∀ x : G, (∀ f : G →* Equiv.Perm (Fin d), f x = 1) →
      ∀ m : ℕ, ∀ g : G →* Equiv.Perm (Fin m), g x = 1) :
    ∃ D : Subgroup G, D.FiniteIndex ∧ (∀ U : Subgroup G, U.FiniteIndex → D ≤ U) ∧
      (∀ e : G →* G, D ≤ D.comap e) := by
  let := finite_homs (G := G) (Equiv.Perm (Fin d))
  let D := ⨅ f : G →* Equiv.Perm (Fin d), f.ker
  refine ⟨D, finiteIndex_iInf (fun f => finiteIndex_ker f), ?_, ?_⟩
  · intro U hU x hx
    exact coset_test U (detect x fun f => mem_iInf.mp hx f)
  · intro e x hx
    apply mem_iInf.mpr
    intro f
    exact mem_iInf.mp hx (f.comp e)

private theorem no_proper_index (D : Subgroup G) [D.FiniteIndex]
    (hle : ∀ U : Subgroup G, U.FiniteIndex → D ≤ U) (V : Subgroup D)
    (hv : V.FiniteIndex) : V = ⊤ := by
  have hi : (V.map D.subtype).FiniteIndex := by
    rw [finiteIndex_iff, index_map_subtype]
    exact mul_ne_zero hv.index_ne_zero (FiniteIndex.index_ne_zero (H := D))
  apply top_unique
  intro x _
  obtain ⟨y, hy, hxy⟩ := hle _ hi x.property
  exact (Subtype.ext hxy : y = x) ▸ hy

private theorem perfect [Group.FG G] (ht : IsMulTorsion G)
    (h : ∀ V : Subgroup G, V.FiniteIndex → V = ⊤) : Group.IsPerfect G := by
  have surj : Function.Surjective (Abelianization.of : G →* Abelianization G) :=
    QuotientGroup.mk'_surjective (_root_.commutator G)
  let := Group.fg_of_surjective surj
  let := CommGroup.finite_of_fg_isMulTorsion (Abelianization G) (ht.of_surjective surj)
  constructor
  rw [← Abelianization.ker_of]
  exact h _ (finiteIndex_ker _)

/-- A chain of proper normal subgroups cannot cover a finite generating set. -/
private theorem maximal_kernel [Group.FG G] [Nontrivial G] :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧
      ∀ U : Subgroup G, U.Normal → N ≤ U → U ≠ ⊤ → U ≤ N := by
  let S : Set (Subgroup G) := {N | N.Normal ∧ N ≠ ⊤}
  have chain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ u ∈ S, ∀ z ∈ c, z ≤ u := by
    intro c hc hchain y hy
    have hne : c.Nonempty := ⟨y, hy⟩
    refine ⟨sSup c, ⟨sSup_normal c (fun U hu => (hc hu).1), ?_⟩, fun _ hz => le_sSup hz⟩
    intro he
    obtain ⟨s, hs⟩ := (Group.FG.out : (⊤ : Subgroup G).FG)
    have cover : (s : Set G) ⊆ ⋃ U ∈ c, (U : Set G) := by
      intro x _
      have hx : x ∈ sSup c := he.symm ▸ mem_top x
      obtain ⟨U, hu, hxU⟩ := (mem_sSup_of_directedOn hne hchain.directedOn).mp hx
      exact Set.mem_iUnion₂.mpr ⟨U, hu, hxU⟩
    obtain ⟨U, hu, hsub⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion
      (f := fun U : Subgroup G => (U : Set G)) hne hchain.directedOn cover
    apply (hc hu).2
    apply top_unique
    rw [← hs, closure_le]
    exact hsub
  obtain ⟨N, _, hn, hmax⟩ := zorn_le_nonempty₀ S chain ⊥ ⟨inferInstance, bot_ne_top⟩
  exact ⟨N, hn.1, hn.2, fun _ hU hle hne => hmax ⟨hU, hne⟩ hle⟩

private theorem simple_image [Group.FG G] [Nontrivial G]
    (h : ∀ V : Subgroup G, V.FiniteIndex → V = ⊤) :
    ∃ (N : Subgroup G) (_ : N.Normal), IsSimpleGroup (G ⧸ N) ∧ Infinite (G ⧸ N) := by
  obtain ⟨N, hn, hne, hmax⟩ := maximal_kernel (G := G)
  let q := QuotientGroup.mk' N
  have surj : Function.Surjective q := QuotientGroup.mk'_surjective N
  have : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr hne
  refine ⟨N, hn, ⟨?_⟩, ⟨fun fin => hne (h N (finiteIndex_of_finite_quotient))⟩⟩
  intro U hU
  by_cases ht : U = ⊤
  · exact Or.inr ht
  left
  have hker : q.ker = N := QuotientGroup.ker_mk' N
  have proper : U.comap q ≠ ⊤ := fun he =>
    ht (comap_injective surj (he.trans (comap_top q).symm))
  rw [← map_comap_eq_self_of_surjective surj U, Subgroup.map_eq_bot_iff, hker]
  exact hmax _ (normal_comap q) (hker.ge.trans (ker_le_comap q U)) proper

/-- A single degree suffices to test whether an element is invisible in all
finite permutation representations. -/
def H1 : Prop :=
  ∀ (P : Type) [Group P], Group.IsFinitelyPresented P → IsMulTorsion P → ∃ d : ℕ, ∀ x : P,
      (∀ f : P →* Equiv.Perm (Fin d), f x = 1) →
      ∀ m : ℕ, ∀ g : P →* Equiv.Perm (Fin m), g x = 1

/-- Exclude infinite simple images of the perfect finite residual when
it has finite index. The ambient presentation need not present the image. -/
def H2 : Prop :=
  ∀ (P : Type) [Group P], Group.IsFinitelyPresented P → IsMulTorsion P → ∀ D : Subgroup P, D.FiniteIndex →
    (∀ U : Subgroup P, U.FiniteIndex → D ≤ U) →
    (∀ e : P →* P, D ≤ D.comap e) →
    Group.FG D → Group.IsPerfect D → (∀ V : Subgroup D, V.FiniteIndex → V = ⊤) →
    ∀ (S : Type) [Group S] [IsSimpleGroup S] [Infinite S] [Group.FG S],
      IsMulTorsion S → ∀ f : D →* S, ¬ Function.Surjective f

theorem finite_of_steps (detect : H1) (exclude : H2) (P : Type) [Group P]
    (hp : Group.IsFinitelyPresented P) (ht : IsMulTorsion P) : Finite P := by
  obtain ⟨_, _, hs, _⟩ := hp.out
  have : Group.FG P := Group.fg_of_surjective hs
  obtain ⟨d, hd⟩ := detect P hp ht
  obtain ⟨D, hi, hle, hinv⟩ := residual (G := P) d hd
  have fg := fg_of_index_ne_zero D
  have trivial := no_proper_index D hle
  have per := perfect (ht.subgroup D) trivial
  by_cases hb : D = ⊥
  · rw [finiteIndex_iff, hb, index_bot] at hi
    exact (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hi)).2
  have : Nontrivial D := (Subgroup.nontrivial_iff_ne_bot D).mpr hb
  obtain ⟨N, hN, simple, inf⟩ := simple_image trivial
  have surj := QuotientGroup.mk'_surjective N
  have := Group.fg_of_surjective surj
  exact (exclude P hp ht D hi hle hinv fg per trivial (D ⧸ N)
    ((ht.subgroup D).of_surjective surj) (QuotientGroup.mk' N) surj).elim

theorem main : H1 → H2 → type_of% @OMA.S_wp_is_every_finitely_presented_periodic_group_finite.main := by
  intro detect exclude G _ hp ht
  obtain ⟨n, s, hs, ⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := G)
  let := hs.fintype
  have tor : IsMulTorsion (PresentedGroup s) :=
    IsMulTorsion.of_surjective (f := e.toMonoidHom) e.surjective ht
  have := finite_of_steps detect exclude (PresentedGroup s) inferInstance tor
  exact Finite.of_equiv (PresentedGroup s) e.symm.toEquiv

end OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R2
