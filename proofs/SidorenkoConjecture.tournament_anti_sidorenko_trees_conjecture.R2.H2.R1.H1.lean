import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1

/-!
# Cherry-Free Trees of Radius at Most 2 Are Subdivided Stars

Proves `SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R2.H2.R1.H1`:
in any finite tree of radius at most `2` around a center `c`, every vertex `w ≠ c` adjacent
to a neighbor `u` of `c` must be a leaf attached to `u`; otherwise a third neighbor `x ≠ u`
of `w` either creates a second simple path from `c` to `w` (when `x = c`) or forms a simple
path `c - u - w - x` of length `3`, contradicting `T.dist c x ≤ 2`. Consequently, no neighbor
`u` of `c` can have two distinct neighbors `w₁, w₂ ≠ c` in a cherry-free tree, discharging
the hypothesis `H1`.
-/

open SimpleGraph

private lemma leaf_of_dist_le_two {V : Type} [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (c u w : V) (hrad : ∀ v : V, T.dist c v ≤ 2)
    (hcu : T.Adj c u) (huw : T.Adj u w) (hwc : w ≠ c) :
    ∀ x : V, T.Adj w x ↔ x = u := by
  intro x
  constructor
  · intro hwx
    by_contra hxu
    have hxc : x ≠ c := by
      intro heq
      subst heq
      let p₁ : T.Walk x w := Walk.cons hwx.symm Walk.nil
      let p₂ : T.Walk x w := Walk.cons hcu (Walk.cons huw Walk.nil)
      have hp₁ : p₁.IsPath := by
        rw [Walk.isPath_def]
        simp [p₁, hwc.symm]
      have hp₂ : p₂.IsPath := by
        rw [Walk.isPath_def]
        simp [p₂, T.ne_of_adj hcu, T.ne_of_adj huw, hwc.symm]
      have hpeq : p₁ = p₂ := (hT.existsUnique_path x w).unique hp₁ hp₂
      have hlen := congrArg Walk.length hpeq
      simp [p₁, p₂] at hlen
    let p₃ : T.Walk c x := Walk.cons hcu (Walk.cons huw (Walk.cons hwx Walk.nil))
    have hp₃ : p₃.IsPath := by
      rw [Walk.isPath_def]
      simp [p₃, T.ne_of_adj hcu, T.ne_of_adj huw, T.ne_of_adj hwx, hwc.symm, hxc.symm,
        Ne.symm hxu]
    obtain ⟨q, hq⟩ := (hT.connected c x).exists_walk_length_eq_dist
    have hpeq : p₃ = q.bypass := (hT.existsUnique_path c x).unique hp₃ q.bypass_isPath
    have hlen : p₃.length ≤ 2 := by
      rw [hpeq]
      exact q.length_bypass_le_length.trans (hq.le.trans (hrad x))
    simp [p₃] at hlen
  · rintro rfl
    exact huw.symm

theorem OMA.solution :
    OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1.H1 := by
  intro V _ _ T _ hT _ hnoch _ hnot_sub hrad
  obtain ⟨c, hc⟩ := hrad
  exfalso
  apply hnot_sub
  refine ⟨c, hc, ?_⟩
  intro u hcu w₁ w₂ hw₁c hw₂c huw₁ huw₂
  by_contra hne
  exact hnoch w₁ w₂ u hne
    (leaf_of_dist_le_two T hT c u w₁ hc hcu huw₁ hw₁c)
    (leaf_of_dist_le_two T hT c u w₂ hc hcu huw₂ hw₂c)
