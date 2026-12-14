import OMAReductions.R_arxiv_2502_10147_R1

/-!
Peel vertices using the fixed palette size as the degree threshold.
The numerical bound is hereditary even when the maximum degree of the
remaining graph falls below the palette size. Only a nonempty core needs
a triangle-free recoloring argument.
-/

namespace OMA.R_arxiv_2502_10147_R1_H3_R1

open OMA.S_arxiv_2502_10147

/-- Lift connectivity across a single low-degree vertex deletion. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n+1))) (k : ℕ) (v : Fin (n+1)),
    letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    G.degree v < k → IsRecolorable (G.comap v.succAbove) k → IsRecolorable G k

/-- The remaining case has minimum degree at least the palette size. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n+1))) (k : ℕ),
    letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    G.CliqueFree 3 → 4 ≤ k → (∀ v, k ≤ G.degree v) →
      8 + 5 * (G.maxDegree + 1) ≤ 9 * k → IsRecolorable G k

theorem main : H1 → H2 → OMA.R_arxiv_2502_10147_R1.H3 := by
  intro liftStep core n G k
  suffices ∀ (m : ℕ) (J : SimpleGraph (Fin m)),
      letI : DecidableRel J.Adj := fun a b => Classical.propDecidable (J.Adj a b)
      J.CliqueFree 3 → 4 ≤ k → 8 + 5 * (J.maxDegree + 1) ≤ 9 * k →
        IsRecolorable J k by
    intro ht hd _ hb
    exact this n G ht (by omega) hb
  intro m
  induction m with
  | zero =>
    intro J _ _ _ c d
    have h : c = d := by
      ext v
      exact Fin.elim0 v
    subst d
    exact .refl
  | succ m ih =>
    intro J
    let : DecidableRel J.Adj := fun a b => Classical.propDecidable (J.Adj a b)
    intro ht hk hb
    by_cases h : ∀ v, k ≤ J.degree v
    · exact core m J k ht hk h hb
    obtain ⟨v, hv⟩ := not_forall.mp h
    apply liftStep m J k v (lt_of_not_ge hv)
    let K := J.comap v.succAbove
    let : DecidableRel K.Adj := fun a b => Classical.propDecidable (K.Adj a b)
    have ht' : K.CliqueFree 3 :=
      SimpleGraph.CliqueFree.comap ⟨(SimpleGraph.Embedding.comap v.succAboveEmb J).toCopy⟩ ht
    have hd : K.maxDegree ≤ J.maxDegree := by
      apply K.maxDegree_le_of_forall_degree_le
      intro u
      apply le_trans _ (J.degree_le_maxDegree (v.succAbove u))
      rw [← K.card_neighborFinset_eq_degree, ← J.card_neighborFinset_eq_degree]
      apply Finset.card_le_card_of_injOn v.succAbove _ Fin.succAbove_right_injective.injOn
      intro w hw
      exact (J.mem_neighborFinset _ _).mpr ((K.mem_neighborFinset _ _).mp hw)
    exact ih K ht' hk (by omega)

end OMA.R_arxiv_2502_10147_R1_H3_R1
