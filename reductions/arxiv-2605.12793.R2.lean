import OMAStatements.S_arxiv_2605_12793

/-!
# Reduce the algebraic cogrowth characterization of virtually free groups via quotient universe descent to `Type 0`

Uses the First Isomorphism Theorem (`FreeGroup (Fin a) ⧸ presentation.ker ≃* G`) to descend any
finitely generated group `G : Type u` to a canonical countable quotient `Q : Type 0`. Proves exact
equality of the cogrowth power series across the quotient isomorphism and proves full equivalence
`VirtuallyFree G ↔ VirtuallyFree Q` by shrinking the free-group generating set of any finite-index
free subgroup using countability of `FreeGroup (Fin a)`. Splits the `Type 0` characterization into
the Muller–Schupp direction (`H1`: virtually free implies algebraic cogrowth) and the open
converse (`H2`: algebraic cogrowth implies virtually free).
-/

namespace OMA.R_arxiv_2605_12793_R2

open OMA.S_arxiv_2605_12793

universe u

private theorem cogrowth_eq_of_mulEquiv {G : Type u} [Group G] {Q : Type} [Group Q]
    {a : ℕ} (π : FreeGroup (Fin a) →* G) (π₀ : FreeGroup (Fin a) →* Q)
    (e : Q ≃* G) (hcomm : ∀ w, e (π₀ w) = π w) :
    cogrowthSeries π = cogrowthSeries π₀ := by
  classical
  ext n
  simp only [cogrowthSeries, PowerSeries.coeff_mk]
  congr 2
  ext word
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hmap : (List.ofFn fun i => letterValue π (word i)).prod =
      e (List.ofFn fun i => letterValue π₀ (word i)).prod := by
    rw [map_list_prod]
    congr 1
    rw [List.map_ofFn]
    congr 1
    funext i
    dsimp [letterValue]
    cases (word i).2 <;> simp [hcomm]
  rw [hmap]
  exact map_eq_one_iff e e.injective

private theorem virtuallyFree_transfer_up {Q : Type} [Group Q] {G : Type u} [Group G]
    (e : Q ≃* G) (hQ : VirtuallyFree Q) : VirtuallyFree G := by
  rcases hQ with ⟨H, hHfin, gen, ⟨heH⟩⟩
  refine ⟨H.map e.toMonoidHom, ?_, ULift.{u} gen, ⟨?_⟩⟩
  · have hidx : (H.map e.toMonoidHom).index = H.index := by
      have h1 := Subgroup.index_comap_of_surjective (f := e.toMonoidHom) (H.map e.toMonoidHom) e.surjective
      have h2 : (H.map e.toMonoidHom).comap e.toMonoidHom = H := Subgroup.comap_map_eq_self_of_injective e.injective H
      rw [h2] at h1
      exact h1.symm
    exact ⟨by rw [hidx]; exact hHfin.index_ne_zero⟩
  · let e1 : H.map e.toMonoidHom ≃* H := (e.subgroupMap H).symm
    let e2 : FreeGroup gen ≃* FreeGroup (ULift.{u} gen) := FreeGroup.freeGroupCongr Equiv.ulift.symm
    exact e1.trans (heH.trans e2)

private theorem virtuallyFree_transfer_down {Q : Type} [Group Q] [Countable Q] {G : Type u} [Group G]
    (e : Q ≃* G) (hG : VirtuallyFree G) : VirtuallyFree Q := by
  rcases hG with ⟨H, hHfin, gen, ⟨heH⟩⟩
  let H₀ : Subgroup Q := H.comap e.toMonoidHom
  have hH₀fin : H₀.FiniteIndex := by
    have hidx : H₀.index = H.index := Subgroup.index_comap_of_surjective (f := e.toMonoidHom) H e.surjective
    exact ⟨by rw [hidx]; exact hHfin.index_ne_zero⟩
  let eH : H₀ ≃* H :=
    { toFun := fun x => ⟨e x.1, x.2⟩
      invFun := fun y => ⟨e.symm y.1, by simp [H₀, y.2]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul e x.1 y.1) }
  let eFG : H₀ ≃* FreeGroup gen := eH.trans heH
  have hH₀cnt : Countable H₀ := Subtype.countable
  have hFGcnt : Countable (FreeGroup gen) := Function.Surjective.countable eFG.surjective
  have hgencnt : Countable gen := Function.Injective.countable FreeGroup.of_injective
  have : Small.{0} gen := Countable.toSmall gen
  let eGen : gen ≃ Shrink.{0} gen := equivShrink gen
  refine ⟨H₀, hH₀fin, Shrink.{0} gen, ⟨eFG.trans (FreeGroup.freeGroupCongr eGen)⟩⟩

/-- Muller–Schupp direction in `Type 0`: every surjectively presented virtually free group has
algebraic cogrowth power series over `ℚ[X]`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (a : ℕ) (presentation : FreeGroup (Fin a) →* G),
    Function.Surjective presentation →
    VirtuallyFree G → IsAlgebraic (Polynomial ℚ) (cogrowthSeries presentation)

/-- Open converse direction in `Type 0`: every surjectively presented group with algebraic
cogrowth power series over `ℚ[X]` is virtually free. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (a : ℕ) (presentation : FreeGroup (Fin a) →* G),
    Function.Surjective presentation →
    IsAlgebraic (Polynomial ℚ) (cogrowthSeries presentation) → VirtuallyFree G

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2605_12793.main := by
  intro h1 h2 G _ a presentation hsurj
  let Q : Type := FreeGroup (Fin a) ⧸ presentation.ker
  let π₀ : FreeGroup (Fin a) →* Q := QuotientGroup.mk' presentation.ker
  let e : Q ≃* G := QuotientGroup.quotientKerEquivOfSurjective presentation hsurj
  have hπ₀_surj : Function.Surjective π₀ := QuotientGroup.mk'_surjective _
  have hcomm : ∀ w, e (π₀ w) = presentation w := fun w => rfl
  have hcog : cogrowthSeries presentation = cogrowthSeries π₀ :=
    cogrowth_eq_of_mulEquiv presentation π₀ e hcomm
  have hQcnt : Countable Q := Function.Surjective.countable hπ₀_surj
  have hvf : VirtuallyFree G ↔ VirtuallyFree Q :=
    ⟨virtuallyFree_transfer_down e, virtuallyFree_transfer_up e⟩
  rw [hcog, hvf]
  exact ⟨h2 Q a π₀ hπ₀_surj, h1 Q a π₀ hπ₀_surj⟩

end OMA.R_arxiv_2605_12793_R2
