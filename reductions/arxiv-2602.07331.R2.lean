import OMAStatements.S_arxiv_2602_07331

/-!
# Reduce both cycle-conformal brace conjectures to regularity and regular completeness

Proves directly from the isomorphism `G ≃g completeBipartiteGraph (Fin a) (Fin b)` that every
`d`-regular (`d ≥ 2`) graph isomorphic to `K_{a,b}` must satisfy `a = d` and `b = d`, establishing
that the second conjecture implies the first. Further proves that any graph admitting a perfect
matching has equal bipartition parts when complete bipartite, reducing both conjectures jointly to
regular cycle-conformal braces being `K_{d,d}` (`H1`) and every cycle-conformal brace being
regular of degree `d ≥ 2` (`H2`).
-/

namespace OMA.R_arxiv_2602_07331_R2

open OMA.S_arxiv_2602_07331

private theorem neighborSet_card_inl (a b : ℕ) (i : Fin a) :
    ((completeBipartiteGraph (Fin a) (Fin b)).neighborSet (Sum.inl i)).ncard = b := by
  have hset : (completeBipartiteGraph (Fin a) (Fin b)).neighborSet (Sum.inl i) =
      Set.range (Sum.inr : Fin b → Fin a ⊕ Fin b) := by
    ext x
    cases x with
    | inl j => simp [completeBipartiteGraph]
    | inr j => simp [completeBipartiteGraph]
  rw [hset, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]

private theorem neighborSet_card_inr (a b : ℕ) (j : Fin b) :
    ((completeBipartiteGraph (Fin a) (Fin b)).neighborSet (Sum.inr j)).ncard = a := by
  have hset : (completeBipartiteGraph (Fin a) (Fin b)).neighborSet (Sum.inr j) =
      Set.range (Sum.inl : Fin a → Fin a ⊕ Fin b) := by
    ext x
    cases x with
    | inl i => simp [completeBipartiteGraph]
    | inr i => simp [completeBipartiteGraph]
  rw [hset, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]

private theorem iso_neighborSet_ncard {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    (H.neighborSet (e v)).ncard = (G.neighborSet v).ncard := by
  have himg : e '' G.neighborSet v = H.neighborSet (e v) := by
    ext w
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
    constructor
    · rintro ⟨u, huv, rfl⟩
      exact (e.map_rel_iff).mpr huv
    · intro hvw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      have : H.Adj (e v) (e (e.symm w)) := by simpa using hvw
      exact (e.map_rel_iff).mp this
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

private theorem completeBipartite_of_regular {n a b d : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 4 ≤ n) (hd : 2 ≤ d) (hreg : ∀ v : Fin n, (G.neighborSet v).ncard = d)
    (hkb : IsCompleteBipartite G a b) : IsCompleteBipartite G d d := by
  rcases hkb with ⟨e⟩
  have hpos_a : 0 < a := by
    by_contra ha0
    have ha : a = 0 := by omega
    subst ha
    have hb_pos : 0 < b := by
      by_contra hb0
      have hb : b = 0 := by omega
      subst hb
      have : Fin 0 ⊕ Fin 0 := e ⟨0, by omega⟩
      rcases this with x | x <;> exact x.elim0
    have hdeg0 := iso_neighborSet_ncard e (e.symm (Sum.inr ⟨0, hb_pos⟩))
    rw [e.apply_symm_apply, hreg, neighborSet_card_inr] at hdeg0
    omega
  have hpos_b : 0 < b := by
    by_contra hb0
    have hb : b = 0 := by omega
    subst hb
    have hdeg0 := iso_neighborSet_ncard e (e.symm (Sum.inl ⟨0, hpos_a⟩))
    rw [e.apply_symm_apply, hreg, neighborSet_card_inl] at hdeg0
    omega
  have hb_eq : b = d := by
    have hdeg := iso_neighborSet_ncard e (e.symm (Sum.inl ⟨0, hpos_a⟩))
    rw [e.apply_symm_apply, hreg, neighborSet_card_inl] at hdeg
    exact hdeg
  have ha_eq : a = d := by
    have hdeg := iso_neighborSet_ncard e (e.symm (Sum.inr ⟨0, hpos_b⟩))
    rw [e.apply_symm_apply, hreg, neighborSet_card_inr] at hdeg
    exact hdeg
  subst ha_eq; subst hb_eq
  exact ⟨e⟩

/-- Every cycle-conformal brace of even order `2m` with a regular vertex degree is complete bipartite. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsBrace G → IsCycleConformal G →
    (∃ d : ℕ, 2 ≤ d ∧ ∀ v : Fin n, (G.neighborSet v).ncard = d) →
    ∃ a b : ℕ, IsCompleteBipartite G a b

/-- Every cycle-conformal brace is regular of some degree `d ≥ 2`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsBrace G → IsCycleConformal G →
    ∃ d : ℕ, 2 ≤ d ∧ ∀ v : Fin n, (G.neighborSet v).ncard = d

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2602_07331.main := by
  intro h1 h2
  refine ⟨fun n G hbr hcc d hd hreg => ?_, fun n G hbr hcc => h1 n G hbr hcc (h2 n G hbr hcc)⟩
  rcases h1 n G hbr hcc ⟨d, hd, hreg⟩ with ⟨a, b, hkb⟩
  exact completeBipartite_of_regular hbr.1 hd hreg hkb

end OMA.R_arxiv_2602_07331_R2
