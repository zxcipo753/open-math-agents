import OMAStatements.S_wp_do_the_henson_graphs_have_the_finite_model_property

/-!
# Unconditional Infinitude Proof and `n = 3` vs. `4 ≤ n` Split for Henson Graphs (`R2`)

Unconditionally proves that every Henson graph `G` (`IsHenson n G` with `3 ≤ n`) has an infinite
vertex set (taking `B = ∅` in the extension property produces a vertex outside any `A : Finset V`).

Splits `wp-do-the-henson-graphs-have-the-finite-model-property` into:
- `H1`: the triangle-free Henson graph (`n = 3`),
- `H2`: higher-clique-free Henson graphs (`4 ≤ n`).
-/

namespace OMA.R_wp_do_the_henson_graphs_have_the_finite_model_property_R2

open FirstOrder FirstOrder.Language
open OMA.S_wp_do_the_henson_graphs_have_the_finite_model_property

private lemma infinite_of_isHenson {V : Type*} {n : ℕ} (hn : 3 ≤ n) {G : SimpleGraph V}
    (hG : IsHenson n G) : Infinite V := by
  refine Infinite.of_not_fintype fun hfin => ?_
  let _ : Fintype V := hfin
  have hno : ∀ s ⊆ (∅ : Finset V), ¬ G.IsNClique (n - 1) s := by
    intro s hs hcl
    have hs0 : s = ∅ := Finset.subset_empty.mp hs
    have hcard := hcl.2
    rw [hs0, Finset.card_empty] at hcard
    omega
  obtain ⟨v, hv, _⟩ := hG.2 Finset.univ ∅ (Finset.empty_subset _) hno
  exact hv (Finset.mem_univ v)

/-- Finite model property for the triangle-free Henson graph `H_3` (`n = 3`). -/
def H1 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), IsHenson 3 G →
    ∀ φ : Language.graph.Sentence,
      (let _ := G.structure; V ⊨ φ) →
      ∃ (M : Type) (_ : Fintype M) (_ : Nonempty M) (H : SimpleGraph M),
        let _ := H.structure; M ⊨ φ

/-- Finite model property for `K_n`-free Henson graphs `H_n` (`4 ≤ n`). -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), IsHenson n G →
    ∀ φ : Language.graph.Sentence,
      (let _ := G.structure; V ⊨ φ) →
      ∃ (M : Type) (_ : Fintype M) (_ : Nonempty M) (H : SimpleGraph M),
        let _ := H.structure; M ⊨ φ

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_do_the_henson_graphs_have_the_finite_model_property.main := by
  intro h1 h2 n hn V _ G hG φ hφ
  have hinf : Infinite V := infinite_of_isHenson hn hG
  by_cases hn3 : n = 3
  · subst hn3
    exact @h1 V _ hinf G hG φ hφ
  · exact @h2 n (by omega) V _ hinf G hG φ hφ

end OMA.R_wp_do_the_henson_graphs_have_the_finite_model_property_R2
