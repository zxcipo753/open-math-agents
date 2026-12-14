import OMAStatements.S_arxiv_1811_10503

/-!
# Reduce arxiv-1811.10503 by discharging n = 1, lowering to Type, and splitting finiteness and commutativity

Unconditionally discharges `n = 1`, reduces any group `G` to the quotient of `FreeGroup (Fin n)`
embedding into `G` whose image contains `A`, and splits `n ≥ 2` into finite groups (`H1`),
infinite abelian groups (`H2`), and infinite non-abelian groups (`H3`).
-/

namespace OMA.R_arxiv_1811_10503_R4

/-- Sun's distinct-powers conjecture for `n ≥ 2` in finite groups. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (G : Type) [Group G] [Finite G],
    (∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) →
    ∀ A : Finset G, A.card = n →
    ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin n => a i ^ (i.val + 1))

/-- Sun's distinct-powers conjecture for `n ≥ 2` in infinite abelian groups. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (G : Type) [Group G] [Infinite G],
    (∀ x y : G, x * y = y * x) →
    (∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) →
    ∀ A : Finset G, A.card = n →
    ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin n => a i ^ (i.val + 1))

/-- Sun's distinct-powers conjecture for `n ≥ 2` in infinite non-abelian groups. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (G : Type) [Group G] [Infinite G],
    (∃ x y : G, x * y ≠ y * x) →
    (∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) →
    ∀ A : Finset G, A.card = n →
    ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin n => a i ^ (i.val + 1))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1811_10503.main := by
  intro h1 h2 h3 n hn G _ hord A hA
  by_cases hn1 : n = 1
  · subst hn1
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA
    refine ⟨fun _ => x, fun i j _ => Subsingleton.elim i j, ?_, fun i j _ => Subsingleton.elim i j⟩
    ext y
    simp
  · have hn2 : 2 ≤ n := by omega
    classical
    let eA : Fin n ≃ ↥A := (Fintype.equivFinOfCardEq (by simp [hA])).symm
    let φ : FreeGroup (Fin n) →* G := FreeGroup.lift (fun i => (eA i).val)
    let Q := FreeGroup (Fin n) ⧸ φ.ker
    let j : Q →* G := φ.range.subtype.comp (QuotientGroup.quotientKerEquivRange φ).toMonoidHom
    have hj : Function.Injective j := Subtype.val_injective.comp (QuotientGroup.quotientKerEquivRange φ).injective
    let g : Fin n → Q := fun i => QuotientGroup.mk (FreeGroup.of i)
    have hjg : ∀ i, j (g i) = (eA i).val := fun i => by
      change φ (FreeGroup.of i) = (eA i).val
      simp [φ]
    have hg_inj : Function.Injective g := by
      intro i₁ i₂ h
      apply eA.injective
      apply Subtype.ext
      rw [← hjg, ← hjg, h]
    let B : Finset Q := Finset.univ.image g
    have hB_card : B.card = n := by
      simp [B, Finset.card_image_of_injective _ hg_inj]
    have hord' : ∀ q : Q, orderOf q ∉ Finset.Icc 2 (n + 1) := by
      intro q
      rw [← orderOf_injective j hj]
      exact hord (j q)
    have hex : ∃ b : Fin n → Q, Function.Injective b ∧ Set.range b = (B : Set Q) ∧
        Function.Injective (fun i : Fin n => b i ^ (i.val + 1)) := by
      by_cases hfin : Finite Q
      · exact h1 n hn2 Q hord' B hB_card
      · have _instInf : Infinite Q := not_finite_iff_infinite.mp hfin
        by_cases hcomm : ∀ x y : Q, x * y = y * x
        · exact h2 n hn2 Q hcomm hord' B hB_card
        · push Not at hcomm
          exact h3 n hn2 Q hcomm hord' B hB_card
    obtain ⟨b, hb, hrange, hpow⟩ := hex
    refine ⟨j ∘ b, hj.comp hb, ?_, ?_⟩
    · rw [Set.range_comp, hrange]
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
        rw [hjg]
        exact (eA i).property
      · intro hx
        let i := eA.symm ⟨x, hx⟩
        refine ⟨g i, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
        simp [hjg, i]
    · intro i₁ i₂ h
      apply hpow
      apply hj
      simpa only [map_pow, Function.comp_apply] using h

end OMA.R_arxiv_1811_10503_R4
