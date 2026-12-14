import OMAStatements.S_wp_do_the_henson_graphs_have_the_finite_model_property

/-!
# Infinitude Proof, Countable `ℕ`-Transport, and `H₃` vs. `Hₙ` (`n ≥ 4`) Split for `wp-do-the-henson-graphs-have-the-finite-model-property`

Unconditionally proves:
1. **Infinitude**: every Henson graph `G` (`IsHenson n G` with `3 ≤ n`) has an infinite vertex set
   (applying the extension property to `A = Finset.univ`, `B = ∅` rules out any finite vertex set).
2. **`ℕ`-transport**: every countable infinite vertex set `V` bijects with `ℕ` (`V ≃ ℕ`),
   transporting `G` to an isomorphic Henson graph `H : SimpleGraph ℕ` with the exact same
   first-order theory (`V ⊨ φ ↔ ℕ ⊨ φ`), eliminating the arbitrary countable `V : Type` quantifier.

Splits the Henson finite-model-property conjecture cleanly by clique exclusion number `n` into:
- `H1`: the triangle-free Henson graph `H₃` (`n = 3`) on `ℕ`;
- `H2`: higher clique-free Henson graphs `Hₙ` (`4 ≤ n`) on `ℕ`.
-/

namespace OMA.R_wp_do_the_henson_graphs_have_the_finite_model_property_R3

open FirstOrder FirstOrder.Language OMA.S_wp_do_the_henson_graphs_have_the_finite_model_property

private lemma infinite_of_isHenson {V : Type} {n : ℕ} {G : SimpleGraph V}
    (hn : 3 ≤ n) (hG : IsHenson n G) : Infinite V := by
  refine not_finite_iff_infinite.mp fun hfin => ?_
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨v, hv, _⟩ := hG.2 Finset.univ ∅ (Finset.empty_subset _) (fun s hs hclq => by
    have hs0 : s = ∅ := Finset.subset_empty.mp hs
    have hc : s.card = n - 1 := hclq.2
    rw [hs0, Finset.card_empty] at hc
    omega)
  exact hv (Finset.mem_univ v)

private lemma isHenson_comap {V W : Type} {n : ℕ} {G : SimpleGraph V} (e : V ≃ W)
    (hG : IsHenson n G) : IsHenson n (SimpleGraph.comap e.symm G) := by
  let H : SimpleGraph W := SimpleGraph.comap e.symm G
  refine ⟨?_, ?_⟩
  · intro s hs
    refine hG.1 (s.map e.symm.toEmbedding) ⟨?_, by simp [hs.2]⟩
    intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hs.1 ha hb (fun h => hxy (congrArg e.symm h))
  · intro A B hBA hno
    have hsub : B.map e.symm.toEmbedding ⊆ A.map e.symm.toEmbedding :=
      Finset.map_subset_map.mpr hBA
    have hno' : ∀ s ⊆ B.map e.symm.toEmbedding, ¬ G.IsNClique (n - 1) s := by
      intro s hs hclq
      refine hno (s.map e.toEmbedding) ?_ ⟨?_, by simp [hclq.2]⟩
      · intro w hw
        simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        have hv' := hs hv
        simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hv'
        obtain ⟨b, hb, hb_eq⟩ := hv'
        simpa [← hb_eq] using hb
      · intro x hx y hy hxy
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at hx hy
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        have hab : G.Adj a b := hclq.1 ha hb (fun h => hxy (congrArg e h))
        simpa [H, e.symm_apply_apply] using hab
    obtain ⟨v, hvA, hvadj⟩ := hG.2 (A.map e.symm.toEmbedding) (B.map e.symm.toEmbedding) hsub hno'
    refine ⟨e v, ?_, fun a ha => ?_⟩
    · intro hev
      apply hvA
      exact Finset.mem_map.mpr ⟨e v, hev, e.symm_apply_apply v⟩
    · have ha' : e.symm a ∈ A.map e.symm.toEmbedding :=
        Finset.mem_map.mpr ⟨a, ha, rfl⟩
      have hadj := hvadj (e.symm a) ha'
      simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hadj
      constructor
      · intro h
        have hv' : G.Adj v (e.symm a) := by simpa [H, e.symm_apply_apply] using h
        obtain ⟨b, hb, hba⟩ := hadj.mp hv'
        rwa [← e.symm.injective hba]
      · intro haB
        have hv' : G.Adj v (e.symm a) := hadj.mpr ⟨a, haB, rfl⟩
        simpa [H, e.symm_apply_apply] using hv'

/-- Finite model property for the triangle-free Henson graph `H₃` (`n = 3`) on `ℕ`. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph ℕ), IsHenson 3 G →
    ∀ φ : Language.graph.Sentence,
      (let _ := G.structure; ℕ ⊨ φ) →
      ∃ (M : Type) (_ : Fintype M) (_ : Nonempty M) (H : SimpleGraph M), let _ := H.structure; M ⊨ φ

/-- Finite model property for higher clique-free Henson graphs `Hₙ` (`4 ≤ n`) on `ℕ`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (G : SimpleGraph ℕ), IsHenson n G →
    ∀ φ : Language.graph.Sentence,
      (let _ := G.structure; ℕ ⊨ φ) →
      ∃ (M : Type) (_ : Fintype M) (_ : Nonempty M) (H : SimpleGraph M), let _ := H.structure; M ⊨ φ

theorem main :
    H1 → H2 → type_of% @OMA.S_wp_do_the_henson_graphs_have_the_finite_model_property.main := by
  intro h1 h2 n hn V hCount G hG φ hsat
  classical
  have _ : Infinite V := infinite_of_isHenson hn hG
  let _ : Encodable V := Encodable.ofCountable V
  let e : V ≃ ℕ := (Denumerable.ofEncodableOfInfinite V).eqv
  let H : SimpleGraph ℕ := SimpleGraph.comap e.symm G
  have hH : IsHenson n H := isHenson_comap e hG
  have hsatH : (let _ := H.structure; ℕ ⊨ φ) := by
    let _ := G.structure
    let _ := H.structure
    let φe : V ≃[Language.graph] ℕ :=
      { toEquiv := e
        map_fun' := fun {k} f => Empty.elim f
        map_rel' := fun {k} r x => by
          cases r
          change H.Adj (e (x 0)) (e (x 1)) ↔ G.Adj (x 0) (x 1)
          simp [H] }
    have hmem : φ ∈ Language.graph.completeTheory V := hsat
    rw [φe.toElementaryEmbedding.elementarilyEquivalent] at hmem
    exact hmem
  by_cases hn3 : n = 3
  · subst hn3
    exact h1 H hH φ hsatH
  · exact h2 n (by omega) H hH φ hsatH

end OMA.R_wp_do_the_henson_graphs_have_the_finite_model_property_R3
