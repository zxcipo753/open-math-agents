import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R1

/-!
# Unconditional Degree-5 Upper Bound and Cubic vs. Degree-4/5 Split for `opg-what-is-the-largest-graph-of-positive-curvature.R1.H2`

Unconditionally proves the classical maximum-degree bound for every planar graph `G` with
everywhere positive combinatorial curvature (`IsPCC G`): at every vertex `v`, the outgoing darts
biject with `G.neighborSet v` and every incident face has size at least `3`, so
`0 < curvature rotation v ≤ 1 - deg(v) / 2 + deg(v) / 3 = 1 - deg(v) / 6`, forcing
`3 ≤ Nat.card (G.neighborSet v) ≤ 5` everywhere.

Splits `opg-what-is-the-largest-graph-of-positive-curvature.R1.H2` cleanly into:
- `H1`: cubic (3-regular) `IsPCC` graphs (`∀ v, Nat.card (G.neighborSet v) = 3`);
- `H2`: non-cubic `IsPCC` graphs (`∀ v, 3 ≤ deg v ≤ 5`, and `∃ v, deg v = 4 ∨ deg v = 5`).
-/

namespace OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R1_H2_R1

open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open scoped BigOperators

private lemma degree_le_five_of_isPCC {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsPCC G) (v : Fin n) :
    Nat.card (G.neighborSet v) ≤ 5 := by
  classical
  obtain ⟨_, _, _, rotation, _, _, hface, hcurv⟩ := hG
  have hv : 0 < curvature rotation v := hcurv v
  dsimp only [curvature] at hv
  set S : Finset G.Dart := Finset.univ.filter (fun d : G.Dart => d.fst = v)
  let e : {d : G.Dart // d.fst = v} ≃ G.neighborSet v :=
    { toFun := fun ⟨d, hd⟩ => ⟨d.snd, by rw [← hd]; exact d.adj⟩
      invFun := fun ⟨w, hw⟩ => ⟨⟨(v, w), hw⟩, rfl⟩
      left_inv := fun ⟨⟨⟨u, w⟩, h⟩, hd⟩ => by
        dsimp at hd
        subst hd
        rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hcard : S.card = Nat.card (G.neighborSet v) := by
    change (Finset.univ.filter (fun d : G.Dart => d.fst = v)).card = _
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr e
  have hsum : ∑ d ∈ S, (faceSize rotation d : ℚ)⁻¹ ≤ (S.card : ℚ) / 3 := by
    calc ∑ d ∈ S, (faceSize rotation d : ℚ)⁻¹
        ≤ ∑ _d ∈ S, ((3 : ℚ)⁻¹) := by
          refine Finset.sum_le_sum fun d _ => ?_
          have h3 : (3 : ℚ) ≤ (faceSize rotation d : ℚ) := by exact_mod_cast hface d
          exact inv_anti₀ (by norm_num) h3
      _ = (S.card : ℚ) / 3 := by
          simp [div_eq_mul_inv]
  have hlt : (Nat.card (G.neighborSet v) : ℚ) < 6 := by
    have hcardQ : (S.card : ℚ) = (Nat.card (G.neighborSet v) : ℚ) := by exact_mod_cast hcard
    linarith
  have hltN : Nat.card (G.neighborSet v) < 6 := by exact_mod_cast hlt
  omega

/-- Cubic (3-regular) positively curved planar graphs have at most 208 vertices. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsPCC G →
    (∀ v, Nat.card (G.neighborSet v) = 3) → n ≤ 208

/-- Non-cubic positively curved planar graphs (degrees in `{3, 4, 5}`, with at least one vertex
of degree `4` or `5`) have at most 208 vertices. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsPCC G →
    (∀ v, 3 ≤ Nat.card (G.neighborSet v) ∧ Nat.card (G.neighborSet v) ≤ 5) →
    (∃ v, Nat.card (G.neighborSet v) = 4 ∨ Nat.card (G.neighborSet v) = 5) → n ≤ 208

theorem main : H1 → H2 → OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R1.H2 := by
  intro h1 h2 n G hG
  have hdeg : ∀ v, 3 ≤ Nat.card (G.neighborSet v) ∧ Nat.card (G.neighborSet v) ≤ 5 :=
    fun v => ⟨hG.2.1 v, degree_le_five_of_isPCC hG v⟩
  by_cases hcubic : ∀ v, Nat.card (G.neighborSet v) = 3
  · exact h1 n G hG hcubic
  · push Not at hcubic
    obtain ⟨v, hv⟩ := hcubic
    have hv35 := hdeg v
    exact h2 n G hG hdeg ⟨v, by omega⟩

end OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R1_H2_R1
