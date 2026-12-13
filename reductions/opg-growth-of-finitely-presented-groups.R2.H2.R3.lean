import OMAReductions.R_opg_growth_of_finitely_presented_groups_R2

/-!
# A compactness argument for uniform bounds on finite quotients

Take a limit of marked groups along an ultrafilter. Each fixed ball in the
limit injects into almost every approximant. A finite set of defining
relations then makes almost every approximant a quotient of the limit.
-/

namespace OMA.R_opg_growth_of_finitely_presented_groups_R2_H2_R3

open OMA.S_opg_growth_of_finitely_presented_groups
open OMA.R_opg_growth_of_finitely_presented_groups_R2
open Filter

/-- The qualitative structure theorem, only for infinite groups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Infinite G] (S : Set G), S.Finite →
    Subgroup.closure S = ⊤ → IsPolynomiallyBounded (growth S) →
    ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H

/-- Finite presentability in a chosen marking of a virtually nilpotent group. -/
def H2 : Prop :=
  ∀ (d : ℕ) (G : Type) [Group G] (p : FreeGroup (Fin d) →* G),
    Function.Surjective p → ∀ H : Subgroup G, H.FiniteIndex → Group.IsNilpotent H →
    p.ker.IsFinitelyNormallyGenerated

/-- The exponent can depend on the entire source group. -/
def H3 : Prop :=
  ∀ (L : Type) [Group L] [Group.FG L] [Group.IsNilpotent L], ∃ a : ℕ,
    ∀ (F : Type) [Group F] [Finite F] (p : L →* F), Function.Surjective p →
      Nat.card F ≤ Nat.card (Abelianization F) ^ a

variable {W : Type} [Group W] {Q : ℕ → Type} [∀ i, Group (Q i)]

private def limitKernel (U : Ultrafilter ℕ) (p : ∀ i, W →* Q i) : Subgroup W where
  carrier := {x | ∀ᶠ i in U, p i x = 1}
  one_mem' := Eventually.of_forall fun i => map_one (p i)
  mul_mem' := by
    intro x y hx hy
    exact (Eventually.and hx hy).mono fun i hi => by rw [map_mul, hi.1, hi.2, one_mul]
  inv_mem' := by
    intro x hx
    exact Eventually.mono hx fun i hi => by rw [map_inv, hi, inv_one]

private instance normalLimit (U : Ultrafilter ℕ) (p : ∀ i, W →* Q i) :
    (limitKernel U p).Normal where
  conj_mem x hx y := by
    change ∀ᶠ i in U, p i x = 1 at hx
    exact hx.mono fun i hi => by rw [map_mul, map_mul, map_inv, hi, mul_one, mul_inv_cancel]

/-- A finite set of words cannot gain new identifications in the approximants
on a set of indices belonging to the ultrafilter. -/
private theorem ballBound (U : Ultrafilter ℕ) (p : ∀ i, W →* Q i)
    (B : Set W) (hB : B.Finite) (m : ℕ) (hb : ∀ i, (p i '' B).ncard ≤ m) :
    (QuotientGroup.mk' (limitKernel U p) '' B).ncard ≤ m := by
  let q := QuotientGroup.mk' (limitKernel U p)
  have step (x y : W) : ∀ᶠ i in U, p i x = p i y → q x = q y := by
    by_cases h : q x = q y
    · exact Eventually.of_forall fun _ _ => h
    have he : ∀ᶠ i in U, ¬ p i x = p i y := by
      apply Ultrafilter.eventually_not.mpr
      intro he
      apply h
      apply QuotientGroup.eq.mpr
      exact he.mono fun i hi => by rw [map_mul, map_inv, hi, inv_mul_cancel]
    exact he.mono fun _ hi e => (hi e).elim
  have good : ∀ᶠ i in U, ∀ x ∈ B, ∀ y ∈ B, p i x = p i y → q x = q y :=
    (eventually_all_finite hB).mpr fun x _ =>
      (eventually_all_finite hB).mpr fun y _ => step x y
  obtain ⟨i, hi⟩ := good.exists
  let r := Function.invFunOn (p i) B
  have sub : q '' B ⊆ (q ∘ r) '' (p i '' B) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨p i x, Set.mem_image_of_mem _ hx, hi _ (Function.invFunOn_apply_mem (f := p i) hx)
      x hx (Function.invFunOn_apply_eq (f := p i) hx)⟩
  have fin := hB.image (p i)
  exact (Set.ncard_le_ncard sub (fin.image _)).trans ((Set.ncard_image_le fin).trans (hb i))

/-- Once the limit kernel is finitely normally generated, containment of
the whole kernel follows from finitely many eventual equalities. -/
private theorem descends (U : Ultrafilter ℕ) (p : ∀ i, W →* Q i)
    (hf : (limitKernel U p).IsFinitelyNormallyGenerated) :
    ∀ᶠ i in U, limitKernel U p ≤ (p i).ker := by
  obtain ⟨S, hS, eq⟩ := hf
  have h : ∀ᶠ i in U, ∀ x ∈ S, p i x = 1 := by
    refine (eventually_all_finite hS).mpr fun x hx => ?_
    change x ∈ limitKernel U p
    rw [← eq]
    exact Subgroup.subset_normalClosure hx
  exact h.mono fun i hi => eq ▸ Subgroup.normalClosure_le_normal
    (N := (p i).ker) (s := S) (fun x hx => hi x hx)

/-- For a single source, pass to the image of a fixed nilpotent subgroup.
Its index can only decrease, independently of the finite target. -/
private theorem fixedSource (size : H3) (G : Type) [Group G] [Group.FG G]
    (H : Subgroup G) [H.FiniteIndex] [Group.IsNilpotent H] :
    ∃ b : ℕ, ∀ (F : Type) [Group F] [Finite F] (f : G →* F), Function.Surjective f →
      ∃ K : Subgroup F, K.index ≤ b ∧ Nat.card F ≤ b * Nat.card (Abelianization K) ^ b := by
  let := H.fg_of_index_ne_zero
  obtain ⟨a, ha⟩ := size H
  refine ⟨max H.index a, fun F _ _ f hf => ?_⟩
  let K := H.map f
  have hindex : K.index ≤ max H.index a :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
      (H.index_map_dvd hf)).trans (le_max_left _ _)
  refine ⟨K, hindex, ?_⟩
  calc
    Nat.card F = K.index * Nat.card K := K.index_mul_card.symm
    _ ≤ max H.index a * Nat.card (Abelianization K) ^ a :=
      Nat.mul_le_mul hindex (ha K (f.subgroupMap H) (f.subgroupMap_surjective H))
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.card_pos (le_max_right _ _))

private theorem liftSurj {d : ℕ} {F : Type} [Group F] (f : Fin d → F)
    (hg : Subgroup.closure (Set.range f) = ⊤) : Function.Surjective (FreeGroup.lift f) := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← hg, Subgroup.closure_le]
  rintro _ ⟨i,rfl⟩
  exact ⟨FreeGroup.of i, FreeGroup.lift_apply_of⟩

private theorem uniform (structureThm : H1) (relations : H2) (size : H3)
    (d C e : ℕ) (F : ℕ → Type) [∀ i, Group (F i)] [∀ i, Finite (F i)]
    (f : ∀ i, Fin d → F i) (gen : ∀ i, Subgroup.closure (Set.range (f i)) = ⊤)
    (bound : ∀ i n : ℕ, growth (Set.range (f i)) n ≤ C * (n+1)^e) :
    ∃ i : ℕ, ∃ K : Subgroup (F i), K.index ≤ i ∧
      Nat.card (F i) ≤ i * Nat.card (Abelianization K) ^ i := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let p := fun i => FreeGroup.lift (f i)
  let N := limitKernel U p
  let G := FreeGroup (Fin d) ⧸ N
  let q := QuotientGroup.mk' N
  let A := Set.range (FreeGroup.of : Fin d → FreeGroup (Fin d))
  let S := q '' A
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hS : S.Finite := (Set.finite_range _).image _
  have hg : Subgroup.closure S = ⊤ := by
    unfold S A
    rw [← MonoidHom.map_closure, FreeGroup.closure_range_of, Subgroup.map_top_of_surjective q hq]
  let : Group.FG G := Group.fg_iff.mpr ⟨S,hg,hS⟩
  have poly : IsPolynomiallyBounded (growth S) := by
    refine ⟨C,e,fun n => ?_⟩
    unfold growth S
    rw [← ball_image]
    apply ballBound U p _ (balls_finite (Set.finite_range _) n)
    intro i
    rw [ball_image, show p i '' A = Set.range (f i) by
      unfold p A
      rw [← Set.range_comp]
      simp only [Function.comp_def, FreeGroup.lift_apply_of]]
    exact bound i n
  have virt : ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H := by
    rcases finite_or_infinite G with h | h
    · exact ⟨⊥, inferInstance, Group.isNilpotent_of_subsingleton⟩
    · exact structureThm G S hS hg poly
  obtain ⟨H,hindex,hnil⟩ := virt
  obtain ⟨b,hb⟩ := fixedSource size G H
  have hf : N.IsFinitelyNormallyGenerated := by
    rw [← QuotientGroup.ker_mk' N]
    exact relations d G q hq H hindex hnil
  have large : ∀ᶠ i in U, b ≤ i :=
    (eventually_ge_atTop b).filter_mono (Ultrafilter.of_le _)
  obtain ⟨i,hi,hker⟩ := (large.and (descends U p hf)).exists
  let g := QuotientGroup.lift N (p i) hker
  have surj : Function.Surjective g := by
    intro x
    obtain ⟨w,hw⟩ := liftSurj (f i) (gen i) x
    exact ⟨q w,hw⟩
  obtain ⟨K,hK,hcard⟩ := hb _ g surj
  exact ⟨i,K,hK.trans hi,hcard.trans (Nat.mul_le_mul hi (Nat.pow_le_pow_right Nat.card_pos hi))⟩

theorem main : H1 → H2 → H3 → OMA.R_opg_growth_of_finitely_presented_groups_R2.H2 := by
  intro structureThm relations size d C e
  by_contra! h
  choose F grp fin f gen bound bad using h
  obtain ⟨i,K,hK,hcard⟩ := uniform structureThm relations size d C e F f gen bound
  exact (bad i K hK).not_ge hcard

end OMA.R_opg_growth_of_finitely_presented_groups_R2_H2_R3

