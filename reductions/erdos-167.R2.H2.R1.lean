import OMAReductions.R_erdos_167_R2

/-!
A cut bound for the dense triangle packing problem.

Partition the vertices by a label map b, and properly two-colour each
induced block. Flipping whole blocks independently keeps every internal
edge cut. Exactly half the flips miss any given external edge. The
uncut edges meet every triangle, so a packing of size k suffices as
soon as at most 4k+1 edges run between blocks. For example, a matching
can be used as two-vertex blocks, leaving all other vertices single.

The remaining packing questions only concern graphs in which every
partition into induced bipartite blocks has at least 4k+2 external
edges for a maximum packing of size k.
-/

namespace OMA.R_erdos_167_R2_H2_R1

open Finset OMA.S_erdos_167
open scoped Classical

section
variable {V : Type} [Fintype V] [DecidableEq V]

private lemma half_flips (i j : V) (hij : i ≠ j) (a b : Bool) :
    2 * (∑ f : V → Bool, if (a ^^ f i) = (b ^^ f j) then 1 else 0 : ℕ) =
      Fintype.card (V → Bool) := by
  let flip (f : V → Bool) (x : V) := if x = i then !(f x) else f x
  have inv : Function.Involutive flip := by
    intro f
    funext x
    by_cases hx : x = i <;> simp [flip, hx]
  let score (f : V → Bool) : ℕ := if (a ^^ f i) = (b ^^ f j) then 1 else 0
  have perm : ∑ f, score (flip f) = ∑ f, score f :=
    Equiv.sum_comp (⟨flip, flip, inv, inv⟩ : (V → Bool) ≃ (V → Bool)) score
  have pair (f) : score f + score (flip f) = 1 := by
    simp only [score, flip, if_neg hij.symm]
    cases a <;> cases b <;> cases f i <;> cases f j <;> decide
  change 2 * (∑ f, score f) = _
  rw [two_mul]
  calc
    _ = ∑ f, (score f + score (flip f)) := by rw [sum_add_distrib, perm]
    _ = _ := by simp [pair]

private lemma cut_bound (G : SimpleGraph V) [Fintype G.edgeSet]
    (b : V → V) (c : V → Bool)
    (proper : ∀ x y, G.Adj x y → b x = b y → c x ≠ c y) :
    ∃ F : Finset (Sym2 V),
      2 * F.card ≤ (G.edgeFinset.filter fun e => ¬ (e.map b).IsDiag).card ∧
      (∀ e ∈ F, e ∈ G.edgeSet) ∧ (G.deleteEdges (F : Set (Sym2 V))).CliqueFree 3 := by
  let col (f : V → Bool) (x : V) := c x ^^ f (b x)
  let miss (f : V → Bool) (e : Sym2 V) : Prop := (e.map (col f)).IsDiag
  let extEdge (e : Sym2 V) : Prop := ¬ (e.map b).IsDiag
  let N := Fintype.card (V → Bool)
  have count (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      2 * (∑ f : V → Bool, if miss f e then 1 else 0 : ℕ) =
        N * (if extEdge e then 1 else 0) := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
      simp only [miss, extEdge, Sym2.map_mk, Sym2.mk_isDiag_iff]
      by_cases h : b x = b y
      · have ne := proper x y hxy h
        simp [col, h, ne]
      · rw [if_pos h, mul_one]
        exact half_flips _ _ h _ _
  let F (f : V → Bool) := G.edgeFinset.filter (miss f)
  have avg : ∑ f, 2 * (F f).card =
      ∑ _f : V → Bool, (G.edgeFinset.filter extEdge).card := by
    simp only [F, card_filter, mul_sum]
    rw [sum_comm]
    rw [sum_const, smul_eq_mul, card_univ, mul_sum]
    apply sum_congr rfl
    intro e he
    rw [← mul_sum]
    exact count e he
  obtain ⟨f, _, hf⟩ := exists_le_of_sum_le univ_nonempty avg.le
  refine ⟨F f, hf, fun e he => SimpleGraph.mem_edgeFinset.mp (mem_filter.mp he).1, ?_⟩
  have diff (x y : V) (h : (G.deleteEdges (F f : Set (Sym2 V))).Adj x y) :
      col f x ≠ col f y := by
    obtain ⟨hxy, hn⟩ := SimpleGraph.deleteEdges_adj.mp h
    exact fun eq => hn (mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hxy, eq⟩)
  intro t ht
  obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := SimpleGraph.is3Clique_iff.mp ht
  have h₁ := diff x y hxy
  have h₂ := diff x z hxz
  have h₃ := diff y z hyz
  cases hx : col f x <;> cases hy : col f y <;> cases hz : col f z <;>
    simp_all only [ne_eq, not_true_eq_false]


end

/-- The case without a four-clique, past the induced block bound. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet],
    (∀ x y, G.Adj x y → 2 ≤ (G.commonNeighbors x y).ncard) →
    (∀ v, (∃ w, G.Adj v w) →
      5 ≤ ({w : V | G.Adj v w ∧ 3 ≤ (G.commonNeighbors v w).ncard} : Set V).ncard) →
    G.CliqueFree 4 →
    ∀ P : Finset (Finset V), IsEdgeDisjointTrianglePacking G P →
    (∀ T, IsEdgeDisjointTrianglePacking G T → T.card ≤ P.card) →
    (∀ (b : V → V) (c : V → Bool),
      (∀ x y, G.Adj x y → b x = b y → c x ≠ c y) →
      4 * P.card + 2 ≤ (G.edgeFinset.filter fun e => ¬ (e.map b).IsDiag).card) →
    ∃ F : Finset (Sym2 V), F.card ≤ 2 * P.card ∧
      (∀ e ∈ F, e ∈ G.edgeSet) ∧ (G.deleteEdges (F : Set (Sym2 V))).CliqueFree 3

/-- The case with a four-clique, past the induced block bound. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet],
    (∀ x y, G.Adj x y → 2 ≤ (G.commonNeighbors x y).ncard) →
    (∀ v, (∃ w, G.Adj v w) →
      5 ≤ ({w : V | G.Adj v w ∧ 3 ≤ (G.commonNeighbors v w).ncard} : Set V).ncard) →
    (∃ s, G.IsNClique 4 s) →
    ∀ P : Finset (Finset V), IsEdgeDisjointTrianglePacking G P →
    (∀ T, IsEdgeDisjointTrianglePacking G T → T.card ≤ P.card) →
    (∀ (b : V → V) (c : V → Bool),
      (∀ x y, G.Adj x y → b x = b y → c x ≠ c y) →
      4 * P.card + 2 ≤ (G.edgeFinset.filter fun e => ¬ (e.map b).IsDiag).card) →
    ∃ F : Finset (Sym2 V), F.card ≤ 2 * P.card ∧
      (∀ e ∈ F, e ∈ G.edgeSet) ∧ (G.deleteEdges (F : Set (Sym2 V))).CliqueFree 3

theorem main : H1 → H2 → OMA.R_erdos_167_R2.H2 := by
  intro hfree hfour V _ _ G htwo hfive
  classical
  let packs := univ.filter (IsEdgeDisjointTrianglePacking G)
  have hne : packs.Nonempty := ⟨∅, by simp [packs, IsEdgeDisjointTrianglePacking]⟩
  obtain ⟨P, hp, hm⟩ := exists_max_image packs Finset.card hne
  have valid := (mem_filter.mp hp).2
  have best (T) (ht : IsEdgeDisjointTrianglePacking G T) : T.card ≤ P.card :=
    hm T (mem_filter.mpr ⟨mem_univ _, ht⟩)
  suffices ∃ F : Finset (Sym2 V), F.card ≤ 2 * P.card ∧
      (∀ e ∈ F, e ∈ G.edgeSet) ∧ (G.deleteEdges (F : Set (Sym2 V))).CliqueFree 3 by
    obtain ⟨F,hF⟩ := this
    exact ⟨P,F,valid,hF⟩
  by_cases wide : ∀ (b : V → V) (c : V → Bool),
      (∀ x y, G.Adj x y → b x = b y → c x ≠ c y) →
      4 * P.card + 2 ≤ (G.edgeFinset.filter fun e => ¬ (e.map b).IsDiag).card
  · by_cases h : ∃ s, G.IsNClique 4 s
    · exact hfour G htwo hfive h P valid best wide
    · exact hfree G htwo hfive (fun s hs => h ⟨s,hs⟩) P valid best wide
  · push Not at wide
    obtain ⟨b,c,proper,hsmall⟩ := wide
    obtain ⟨F,hsize,he,ht⟩ := cut_bound G b c proper
    exact ⟨F,by omega,he,ht⟩

end OMA.R_erdos_167_R2_H2_R1
