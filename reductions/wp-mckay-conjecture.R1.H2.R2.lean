import OMAReductions.R_wp_mckay_conjecture_R1

/-!
The kernel of the conjugation action on the Sylow subgroups is the
normal core of a point stabilizer. Quotienting by this kernel preserves
the stabilizer up to the corresponding quotient. On both sides we
remove all characters inflated from the quotient and compare only
the remaining characters.

For a faithful action, a proper intermediate subgroup containing the
stabilizer allows a second induction, this time by restriction of the
ambient group. The last case has a core-free maximal stabilizer.
-/

namespace OMA.R_wp_mckay_conjecture_R1_H2_R2

open CategoryTheory OMA.S_wp_mckay_conjecture Subgroup

variable {G D : Type} [Group G] [Group D]

private theorem finite_chars [Finite G] (p : ℕ) :
    ({χ | ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ ∧ ¬ p ∣ Module.finrank ℂ V}).Finite := by
  let C : Set (G → ℂ) :=
    {χ | ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ ∧ ¬ p ∣ Module.finrank ℂ V}
  classical
  let _ := Fintype.ofFinite G
  let _ := invertibleOfNonzero (show (Nat.card G : ℂ) ≠ 0 by exact_mod_cast (Nat.card_pos.ne'))
  have orth (i j : C) :
      (Nat.card G : ℂ)⁻¹ * ∑ x, i.val x * j.val x⁻¹ = if i = j then 1 else 0 := by
    obtain ⟨V, hV, eV, _⟩ := i.property
    obtain ⟨W, hW, eW, _⟩ := j.property
    by_cases h : i = j
    · subst j
      rw [← eV, FDRep.char_orthonormal]
      simp
    · have hn : ¬ Nonempty (V ≅ W) := fun ⟨e⟩ =>
        h (Subtype.ext (eV.symm.trans ((FDRep.char_iso e).trans eW)))
      rw [← eV, ← eW, FDRep.char_orthonormal, if_neg hn, if_neg h]
  have li : LinearIndependent ℂ (fun i : C => i.val) := by
    rw [linearIndependent_iff']
    intro s a ha j hj
    calc
      a j = ∑ i ∈ s, a i * ((Nat.card G : ℂ)⁻¹ * ∑ x, i.val x * j.val x⁻¹) := by
        rw [Finset.sum_eq_single_of_mem j hj]
        · rw [orth, if_pos rfl, mul_one]
        · intro i _ hi
          rw [orth, if_neg hi, mul_zero]
      _ = (Nat.card G : ℂ)⁻¹ * ∑ x, (∑ i ∈ s, a i • i.val) x * j.val x⁻¹ := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [ha]; simp
  exact li.finite

/-- Double counting translates avoids any choice of coset representatives. -/
private theorem pull_sum [Fintype G] [Fintype D] (f : G →* D) (hf : Function.Surjective f)
    (u : D → ℂ) :
    (Nat.card D : ℂ) * ∑ x, u (f x) = (Nat.card G : ℂ) * ∑ y, u y := by
  have tr (y : D) : ∑ x, u (f x * y) = ∑ x, u (f x) := by
    obtain ⟨z, rfl⟩ := hf y
    simpa using Equiv.sum_comp (Equiv.mulRight z) (fun x => u (f x))
  have tl (x : G) : ∑ y, u (f x * y) = ∑ y, u y :=
    Equiv.sum_comp (Equiv.mulLeft (f x)) u
  calc
    _ = ∑ y : D, ∑ x, u (f x * y) := by simp [tr, Nat.card_eq_fintype_card]
    _ = _ := by rw [Finset.sum_comm]; simp [tl, Nat.card_eq_fintype_card]

private theorem count_split [Finite G] [Finite D] (f : G →* D) (hf : Function.Surjective f)
    (p : ℕ) : p'Count G p =
      ({χ | ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ ∧ ¬ p ∣ Module.finrank ℂ V} \
        (fun χ : D → ℂ => χ ∘ f) ''
          {χ | ∃ V : FDRep ℂ D, Simple V ∧ V.character = χ ∧ ¬ p ∣ Module.finrank ℂ V}).ncard + p'Count D p := by
  let chars (T : Type) [Group T] : Set (T → ℂ) :=
    {χ | ∃ V : FDRep ℂ T, Simple V ∧ V.character = χ ∧ ¬ p ∣ Module.finrank ℂ V}
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite D
  let A := (fun χ : D → ℂ => χ ∘ f) '' chars D
  have sub : A ⊆ chars G := by
    rintro _ ⟨_, ⟨V, hV, rfl, hd⟩, rfl⟩
    refine ⟨(Action.res (FGModuleCat ℂ) f).obj V, ?_, rfl, hd⟩
    rw [FDRep.simple_iff_char_is_norm_one]
    change ∑ x : G, V.character (f x) * V.character (f x⁻¹) = (Nat.card G : ℂ)
    simp only [map_inv]
    apply mul_left_cancel₀ (show (Nat.card D : ℂ) ≠ 0 by exact_mod_cast (Nat.card_pos.ne'))
    have h := pull_sum f hf (fun y => V.character y * V.character y⁻¹)
    rw [(FDRep.simple_iff_char_is_norm_one V).mp hV, mul_comm (Nat.card G : ℂ)] at h
    exact h
  have hc : A.ncard = p'Count D p :=
    Set.ncard_image_of_injective _ hf.injective_comp_right
  change (chars G).ncard = (chars G \ A).ncard + p'Count D p
  rw [← hc, Set.ncard_sdiff sub ((finite_chars p).subset sub),
    Nat.sub_add_cancel (Set.ncard_le_ncard sub (finite_chars p))]

private theorem count_congr (e : G ≃* D) (p : ℕ) : p'Count G p = p'Count D p := by
  let chars (T : Type) [Group T] : Set (T → ℂ) :=
    {χ | ∃ V : FDRep ℂ T, Simple V ∧ V.character = χ ∧ ¬ p ∣ Module.finrank ℂ V}
  have sub {A B : Type} [Group A] [Group B] (i : A ≃* B) {χ : B → ℂ}
      (h : χ ∈ chars B) : χ ∘ i ∈ chars A := by
    obtain ⟨V, hs, rfl, hd⟩ := h
    exact ⟨(Action.resEquiv (FGModuleCat ℂ) i).functor.obj V, simple_obj _ V, rfl, hd⟩
  have eq : chars G = (fun χ : D → ℂ => χ ∘ e) '' chars D := by
    ext χ
    constructor
    · intro h
      exact ⟨_, sub e.symm h, by ext g; simp⟩
    · rintro ⟨ψ, h, rfl⟩
      exact sub e h
  change (chars G).ncard = (chars D).ncard
  rw [eq, Set.ncard_image_of_injective _ e.surjective.injective_comp_right]

/-- The preimage of the quotient Sylow subgroup lies inside the original
normalizer. It therefore has a unique Sylow subgroup at this prime. -/
private theorem descend_normalizer [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (f : G →* D) (hf : Function.Surjective f)
    (hk : f.ker ≤ normalizer (P : Set G)) :
    normalizer ((Sylow.mapSurjective hf P : Sylow p D) : Set D) =
      (normalizer (P : Set G)).map f := by
  let N := normalizer (P : Set G)
  have hp : (P : Subgroup G) ≤ N := le_normalizer
  apply Subgroup.comap_injective hf
  change (normalizer (((P : Subgroup G).map f) : Set D)).comap f = (N.map f).comap f
  rw [comap_normalizer_eq_of_surjective _ hf, comap_map_eq, comap_map_eq,
    sup_eq_left.mpr hk]
  apply le_antisymm
  · intro g hg
    have hs : ((g • P : Sylow p G) : Subgroup G) ≤ N := by
      change (P : Subgroup G).map (MulAut.conj g).toMonoidHom ≤ N
      rintro _ ⟨x, hx, rfl⟩
      have inc : (P : Subgroup G) ≤ (P : Subgroup G) ⊔ f.ker := le_sup_left
      exact (sup_le hp hk) ((mem_normalizer_iff.mp hg x).mp (inc hx))
    let _ := (P.subtype hp).unique_of_normal ((normal_subgroupOf_iff_le_normalizer hp).mpr le_rfl)
    exact Sylow.smul_eq_iff_mem_normalizer.mp
      (Sylow.subtype_injective (Subsingleton.elim ((g • P).subtype hs) (P.subtype hp)))
  · intro g hg
    have eq : ((P : Subgroup G) ⊔ f.ker).map (MulAut.conj g).toMonoidHom =
        (P : Subgroup G) ⊔ f.ker := by
      rw [Subgroup.map_sup]
      exact congrArg₂ (· ⊔ ·) (Subgroup.mem_normalizer_iff_map_conj_eq.mp hg)
        (Subgroup.mem_normalizer_iff_map_conj_eq.mp (show g ∈ normalizer (f.ker : Set G) by
          rw [normalizer_eq_top]; trivial))
    exact Subgroup.mem_normalizer_iff_map_conj_eq.mpr eq

private theorem restrict_normalizer {p : ℕ} (P : Sylow p G) (L : Subgroup G)
    (h : normalizer (P : Set G) ≤ L) :
    normalizer ((P.subtype (le_normalizer.trans h)) : Set L) =
      (normalizer (P : Set G)).subgroupOf L := by
  ext x
  change x ∈ normalizer (((P : Subgroup G).subgroupOf L) : Set L) ↔
    x.val ∈ normalizer ((P : Subgroup G) : Set G)
  rw [mem_normalizer_iff, mem_normalizer_iff]
  constructor
  · intro hx y
    by_cases hy : y ∈ L
    · exact hx ⟨y, hy⟩
    · constructor
      · exact fun e => (hy (h (le_normalizer e))).elim
      · intro e
        have hm := L.mul_mem (L.mul_mem (L.inv_mem x.property) (h (le_normalizer e))) x.property
        change x.val⁻¹ * (x.val * y * x.val⁻¹) * x.val ∈ L at hm
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right] at hm
        exact (hy hm).elim
  · exact fun hx y => hx y.val

/-- Nonfaithful action. Only characters not inflated from the faithful
quotient enter this comparison. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
    let N := normalizer (P : Set G)
    N ≠ ⊤ → N.normalCore ≠ ⊥ →
      let q := QuotientGroup.mk' N.normalCore
      let chars (T : Type) [Group T] : Set (T → ℂ) :=
        {χ | ∃ V : FDRep ℂ T, Simple V ∧ V.character = χ ∧ ¬ p ∣ Module.finrank ℂ V}
      let remaining {A B : Type} [Group A] [Group B] (f : A →* B) :=
        (chars A \ (fun χ : B → ℂ => χ ∘ f) '' chars B).ncard
      remaining q = remaining (q.subgroupMap N)

/-- Faithful primitive action. Every nontrivial normal subgroup is
transitive on the Sylow subgroups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
    let N := normalizer (P : Set G)
    N.normalCore = ⊥ → IsCoatom N →
    (∀ K : Subgroup G, K.Normal → K ≠ ⊥ → N ⊔ K = ⊤) →
    p'Count G p = p'Count N p

/-- Faithful imprimitive action. It suffices to preserve the count
at one proper block stabilizer strictly above the point stabilizer. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
    let N := normalizer (P : Set G)
    N.normalCore = ⊥ → (∃ L : Subgroup G, N < L ∧ L < ⊤) →
    ∃ L : Subgroup G, N < L ∧ L < ⊤ ∧ p'Count G p = p'Count L p

theorem by_order (h₁ : H1) (h₂ : H2) (h₃ : H3) (p : ℕ) [Fact p.Prime]
    (n : ℕ) (G : Type) [Group G] [Finite G] (P : Sylow p G) (hn : Nat.card G = n) :
    p'Count G p = p'Count (normalizer (P : Set G)) p := by
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    let N := normalizer (P : Set G)
    change p'Count G p = p'Count N p
    by_cases ht : N = ⊤
    · rw [ht]
      exact count_congr Subgroup.topEquiv.symm p
    by_cases hk : N.normalCore = ⊥
    · by_cases hm : IsCoatom N
      · apply h₂ G p P hk hm
        intro K hK hne
        apply hm.2
        refine lt_of_le_not_ge le_sup_left fun e => hne ?_
        have hle : K ≤ N.normalCore := normal_le_normalCore.mpr (le_sup_right.trans e)
        exact bot_unique (hle.trans hk.le)
      · have mid : ∃ L : Subgroup G, N < L ∧ L < ⊤ := by
          by_contra bad
          apply hm
          refine ⟨ht, ?_⟩
          intro L hl
          by_contra he
          exact bad ⟨L, hl, lt_top_iff_ne_top.mpr he⟩
        obtain ⟨L, hl, hlt, he⟩ := h₃ G p P hk mid
        have small : Nat.card L < n := by
          rw [← hn]
          exact lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos L.card_subgroup_dvd_card)
            (fun eq => hlt.ne ((Subgroup.card_eq_iff_eq_top L).mp eq))
        have step := ih _ small L (P.subtype (le_normalizer.trans hl.le)) rfl
        rw [restrict_normalizer P L hl.le] at step
        exact he.trans (step.trans (count_congr (subgroupOfEquivOfLe hl.le) p))
    · let q := QuotientGroup.mk' N.normalCore
      have surj : Function.Surjective q := QuotientGroup.mk'_surjective _
      have small : Nat.card (G ⧸ N.normalCore) < n := by
        rw [← hn, card_eq_card_quotient_mul_card_subgroup N.normalCore]
        exact lt_mul_of_one_lt_right Nat.card_pos ((one_lt_card_iff_ne_bot _).mpr hk)
      have step := ih _ small _ (Sylow.mapSurjective surj P) rfl
      have ker : q.ker ≤ N := by
        rw [show q.ker = N.normalCore from QuotientGroup.ker_mk' _]
        exact N.normalCore_le
      rw [descend_normalizer P q surj ker] at step
      rw [count_split q surj p, count_split (q.subgroupMap N) (q.subgroupMap_surjective N) p]
      exact congrArg₂ (· + ·) (h₁ G p P ht hk) step

theorem main : H1 → H2 → H3 → OMA.R_wp_mckay_conjecture_R1.H2 := by
  intro h₁ h₂ h₃ _ H p _ P _ _ _
  exact by_order h₁ h₂ h₃ p _ H P rfl

end OMA.R_wp_mckay_conjecture_R1_H2_R2
