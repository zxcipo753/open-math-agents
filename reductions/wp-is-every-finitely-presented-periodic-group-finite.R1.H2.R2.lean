import OMAReductions.R_wp_is_every_finitely_presented_periodic_group_finite_R1

/-!
# Finite fragments of relations in just infinite torsion groups

In a finitely generated group a chain of normal subgroups of infinite
index still has union of infinite index. Otherwise the union itself is
finitely generated and the chain stabilizes. Hence every infinite
finitely generated group maps onto a just infinite group Q.

If the finite residual of Q is nontrivial, it is a minimal normal subgroup
of finite index. Even its nonnormal subgroups of finite index must be the
whole residual, by taking cores in Q. Finite generation now gives a simple
infinite quotient of the residual, with kernel having trivial core in Q.

The remaining questions concern finite fragments of the kernel of a
marking of Q. Can a true relation have infinite order when only that
fragment is imposed?
-/

namespace OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1_H2_R2

variable {G : Type} [Group G]

private theorem chain_capture {c : Set (Subgroup G)} [Nonempty c]
    (hc : IsChain (· ≤ ·) c) (h : (⨆ H : c, H.val).FG) :
    ∃ H ∈ c, (⨆ K : c, K.val) ≤ H := by
  obtain ⟨S, hS, hfin⟩ := (Subgroup.fg_iff _).mp h
  let : Finite S := hfin
  have hd := hc.directedOn.directed_val
  have hex : ∀ x : S, ∃ i : c, x.val ∈ i.val := by
    intro x
    apply (Subgroup.mem_iSup_of_directed hd).mp
    rw [← hS]
    exact Subgroup.subset_closure x.property
  choose f hf using hex
  obtain ⟨i, hi⟩ := hd.finite_le f
  refine ⟨i.val, i.property, ?_⟩
  rw [← hS, Subgroup.closure_le]
  exact fun x hx => hi ⟨x,hx⟩ (hf ⟨x,hx⟩)

private theorem maximal_kernel (P : Subgroup G → Prop)
    (hb : P ⊥) (hfg : ∀ N : Subgroup G, ¬ P N → N.FG) :
    ∃ N : Subgroup G, N.Normal ∧ P N ∧
      ∀ K : Subgroup G, K.Normal → N < K → ¬ P K := by
  let s := {N : Subgroup G | N.Normal ∧ P N}
  have hu : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ u ∈ s, ∀ z ∈ c, z ≤ u := by
    intro c hs hc y hy
    let : Nonempty c := ⟨⟨y,hy⟩⟩
    let U := ⨆ H : c, H.val
    have hle : ∀ z ∈ c, z ≤ U := fun z hz => le_iSup (fun H : c => H.val) ⟨z,hz⟩
    refine ⟨U, ⟨⟨?_⟩, ?_⟩, hle⟩
    · intro x hx g
      obtain ⟨i, hi⟩ := (Subgroup.mem_iSup_of_directed hc.directedOn.directed_val).mp hx
      exact hle i i.property ((hs i.property).1.conj_mem x hi g)
    · by_contra h
      obtain ⟨K, hK, hl⟩ := chain_capture hc (hfg U h)
      exact h ((hle K hK).antisymm hl ▸ (hs hK).2 : P U)
  obtain ⟨N, _, hm⟩ := zorn_le_nonempty₀ s hu ⊥ ⟨inferInstance, hb⟩
  exact ⟨N, hm.prop.1, hm.prop.2, fun K hK hlt hp =>
    hlt.not_ge (hm.2 ⟨hK,hp⟩ hlt.le)⟩

private theorem strict_pullback (N : Subgroup G) [N.Normal]
    (K : Subgroup (G ⧸ N)) (hk : K ≠ ⊥) :
    N < K.comap (QuotientGroup.mk' N) := by
  have h := Subgroup.ker_le_comap (QuotientGroup.mk' N) K
  rw [QuotientGroup.ker_mk'] at h
  refine lt_of_le_of_ne h fun he => hk ?_
  apply Subgroup.comap_injective (QuotientGroup.mk'_surjective N)
  rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']
  exact he.symm

private theorem just_infinite [Group.FG G] [Infinite G] :
    ∃ (Q : Type) (_ : Group Q) (π : G →* Q), Function.Surjective π ∧ Infinite Q ∧
      ∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → N.FiniteIndex := by
  have hb : ¬ (⊥ : Subgroup G).FiniteIndex := by
    simp [Subgroup.finiteIndex_iff, Subgroup.index_bot]
  have hf : ∀ N : Subgroup G, ¬ ¬ N.FiniteIndex → N.FG := by
    intro N h
    have : N.FiniteIndex := not_not.mp h
    exact (Group.fg_iff_subgroup_fg N).mp inferInstance
  obtain ⟨N, hn, hi, hm⟩ := maximal_kernel (fun N : Subgroup G => ¬ N.FiniteIndex) hb hf
  have hinf := N.index_eq_zero_iff_infinite.mp (not_ne_iff.mp (mt Subgroup.finiteIndex_iff.mpr hi))
  refine ⟨G ⧸ N, inferInstance, QuotientGroup.mk' N, QuotientGroup.mk'_surjective N, hinf, ?_⟩
  intro K hk hne
  have ht := not_not.mp (hm _ (hk.comap _) (strict_pullback N K hne))
  rw [Subgroup.finiteIndex_iff, K.index_comap_of_surjective (QuotientGroup.mk'_surjective N)] at ht
  exact Subgroup.finiteIndex_iff.mpr ht

private theorem simple_section [Group.FG G] [Nontrivial G]
    (h : ∀ H : Subgroup G, H.FiniteIndex → H = ⊤) :
    ∃ (L : Subgroup G) (_ : L.Normal), Infinite (G ⧸ L) ∧ IsSimpleGroup (G ⧸ L) := by
  have hf : ∀ N : Subgroup G, ¬ N ≠ ⊤ → N.FG := by
    intro N hn
    rw [not_not.mp hn]
    exact (Subgroup.fg_iff _).mpr (Group.fg_iff.mp inferInstance)
  obtain ⟨L, hl, hlt, hm⟩ := maximal_kernel (fun N : Subgroup G => N ≠ ⊤) bot_ne_top hf
  have hi : Infinite (G ⧸ L) := by
    apply L.index_eq_zero_iff_infinite.mp
    exact not_ne_iff.mp fun he => hlt (h L (Subgroup.finiteIndex_iff.mpr he))
  refine ⟨L, hl, hi, ⟨?_⟩⟩
  intro K hk
  by_cases he : K = ⊥
  · exact Or.inl he
  right
  apply Subgroup.comap_injective (QuotientGroup.mk'_surjective L)
  rw [Subgroup.comap_top]
  exact not_not.mp (hm _ (hk.comap _) (strict_pullback L K he))

private theorem residual_structure [Group.FG G]
    (hj : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N.FiniteIndex)
    (hr : ¬ ∀ x : G, x ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ x ∉ N) :
    ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊥ ∧ M.FiniteIndex ∧
      (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → M ≤ N) ∧
      (∀ H : Subgroup M, H.FiniteIndex → H = ⊤) ∧
      ∃ (L : Subgroup M) (_ : L.Normal), Infinite (M ⧸ L) ∧ IsSimpleGroup (M ⧸ L) ∧
        (L.map M.subtype).normalCore = ⊥ := by
  let S := {N : Subgroup G | N.Normal ∧ N.FiniteIndex}
  let M := sInf S
  have hn : M.Normal := by
    constructor
    intro x hx g
    exact Subgroup.mem_sInf.mpr fun K hk =>
      hk.1.conj_mem x (Subgroup.mem_sInf.mp hx K hk) g
  have hne : M ≠ ⊥ := by
    intro he
    apply hr
    intro x hx
    by_contra h
    apply hx
    change x ∈ (⊥ : Subgroup G)
    rw [← he]
    exact Subgroup.mem_sInf.mpr fun K hk => by
      by_contra hK
      exact h ⟨K, hk.1, hk.2, hK⟩
  have hi := hj M hn hne
  have hmin : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → M ≤ N :=
    fun N hN hN' => sInf_le (s := S) ⟨hN, hj N hN hN'⟩
  have htop : ∀ H : Subgroup M, M ≤ H.map M.subtype → H = ⊤ := by
    intro H hh
    apply top_unique
    intro x _
    obtain ⟨y, hy, he⟩ := hh x.property
    exact (Subtype.ext he : y = x) ▸ hy
  have hfull : ∀ H : Subgroup M, H.FiniteIndex → H = ⊤ := by
    intro H hH
    have hmap : (H.map M.subtype).FiniteIndex := by
      rw [Subgroup.finiteIndex_iff, Subgroup.index_map_subtype]
      exact mul_ne_zero (Subgroup.finiteIndex_iff.mp hH) (Subgroup.finiteIndex_iff.mp hi)
    apply htop
    exact le_trans (sInf_le (s := S) (a := (H.map M.subtype).normalCore)
      ⟨inferInstance, inferInstance⟩) (Subgroup.normalCore_le _)
  have : Nontrivial M := (Subgroup.nontrivial_iff_ne_bot M).mpr hne
  obtain ⟨L, hl, hinf, hs⟩ := simple_section hfull
  refine ⟨M, hn, hne, hi, hmin, hfull, L, hl, hinf, hs, ?_⟩
  by_contra hc
  have he := htop L ((hmin _ inferInstance hc).trans (Subgroup.normalCore_le _))
  have hz := L.index_eq_zero_iff_infinite.mpr hinf
  rw [he, Subgroup.index_top] at hz
  exact one_ne_zero hz

/-- In the residually finite case, find a relation whose order escapes
every bound after retaining only the prescribed finite relations. -/
def H1 : Prop :=
  ∀ (Q : Type) [Group Q] [Infinite Q], IsMulTorsion Q →
    (∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → N.FiniteIndex) →
    (∀ x : Q, x ≠ 1 → ∃ N : Subgroup Q, N.Normal ∧ N.FiniteIndex ∧ x ∉ N) →
    ∀ (n : ℕ) (f : FreeGroup (Fin n) →* Q), Function.Surjective f →
    ∀ R : Finset (FreeGroup (Fin n)), (∀ r ∈ R, f r = 1) →
    ∃ w : FreeGroup (Fin n), f w = 1 ∧
      ∀ k : ℕ, 0 < k → w ^ k ∉ Subgroup.normalClosure (R : Set (FreeGroup (Fin n)))

/-- The finite relation problem in the presence of a minimal normal
subgroup with no proper subgroups of finite index and an infinite simple
quotient whose kernel has trivial core in the ambient group. -/
def H2 : Prop :=
  ∀ (Q : Type) [Group Q] [Infinite Q], IsMulTorsion Q →
    (∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → N.FiniteIndex) →
    ∀ M : Subgroup Q, M.Normal → M ≠ ⊥ → M.FiniteIndex →
    (∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → M ≤ N) →
    (∀ H : Subgroup M, H.FiniteIndex → H = ⊤) →
    ∀ (L : Subgroup M) [L.Normal], Infinite (M ⧸ L) → IsSimpleGroup (M ⧸ L) →
    (L.map M.subtype).normalCore = ⊥ →
    ∀ (n : ℕ) (f : FreeGroup (Fin n) →* Q), Function.Surjective f →
    ∀ R : Finset (FreeGroup (Fin n)), (∀ r ∈ R, f r = 1) →
    ∃ w : FreeGroup (Fin n), f w = 1 ∧
      ∀ k : ℕ, 0 < k → w ^ k ∉ Subgroup.normalClosure (R : Set (FreeGroup (Fin n)))

theorem main : H1 → H2 → OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1.H2 := by
  intro h₁ h₂ n R _ _ ht
  let S : Set (FreeGroup (Fin n)) := R
  let G₀ := PresentedGroup S
  have : Group.FG G₀ := Group.fg_of_surjective (PresentedGroup.mk_surjective S)
  by_contra h
  have : Infinite G₀ := ⟨h⟩
  obtain ⟨Q, gQ, π, hπ, hi, hj⟩ := just_infinite (G := G₀)
  have : Group.FG Q := Group.fg_of_surjective hπ
  have htor : IsMulTorsion Q := by
    intro x
    obtain ⟨y, rfl⟩ := hπ x
    exact π.isOfFinOrder (ht y)
  let f := π.comp (PresentedGroup.mk S)
  have hf : Function.Surjective f := hπ.comp (PresentedGroup.mk_surjective S)
  have hR : ∀ r ∈ R, f r = 1 := by
    intro r hr
    have he : PresentedGroup.mk S r = 1 :=
      PresentedGroup.mk_eq_one_iff.mpr (Subgroup.subset_normalClosure hr)
    exact (congrArg π he).trans (map_one π)
  have hw : ∃ w : FreeGroup (Fin n), f w = 1 ∧
      ∀ k : ℕ, 0 < k → w ^ k ∉ Subgroup.normalClosure S := by
    by_cases hr : ∀ x : Q, x ≠ 1 → ∃ N : Subgroup Q, N.Normal ∧ N.FiniteIndex ∧ x ∉ N
    · exact h₁ Q htor hj hr n f hf R hR
    obtain ⟨M, hm, hne, hfi, hmin, hfull, L, hl, hinf, hs, hc⟩ := residual_structure hj hr
    exact h₂ Q htor hj M hm hne hfi hmin hfull L hinf hs hc n f hf R hR
  obtain ⟨w, _, hw⟩ := hw
  obtain ⟨k, hk, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (ht (PresentedGroup.mk S w))
  exact hw k hk (PresentedGroup.mk_eq_one_iff.mp ((map_pow (PresentedGroup.mk S) w k).trans he))

end OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1_H2_R2

