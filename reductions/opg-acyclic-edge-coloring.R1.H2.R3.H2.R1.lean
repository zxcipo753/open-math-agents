import OMAReductions.R_opg_acyclic_edge_coloring_R1_H2_R3
import Mathlib

/-!
# Regular completion and local constraints for acyclic edge colouring

Double a graph and join corresponding vertices precisely where degree is
missing. Iteration embeds the bridge-deleted graph into a regular graph.
On that graph use one height function for each palette of at most two
colours. The only height comparisons concern pairs of incident edges.
A cycle in that palette would have a highest vertex, contradicting the
comparison for its two neighbours. Heights need not be injective.
-/

namespace OMA.R_opg_acyclic_edge_coloring_R1_H2_R3_H2_R1

open SimpleGraph Finset
open scoped Classical

/-- One step of degree completion on two copies, retaining all old edges
in the first copy and increasing every deficient degree by one. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ),
    ∃ F : SimpleGraph (V × Bool),
      (∀ u v, G.Adj u v → F.Adj (u, false) (v, false)) ∧
      ∀ x, F.degree x = G.degree x.1 + if G.degree x.1 < d then 1 else 0

/-- A local labelling problem on regular graphs only. Each two-colour
wedge has an endpoint strictly higher than its centre in that palette. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (F : SimpleGraph W) (d : ℕ), 5 ≤ d →
    (∀ w, F.degree w = d) →
    ∃ c : Sym2 W → Fin (d + 2),
      (∀ u v w, F.Adj u v → F.Adj u w → v ≠ w → c s(u,v) ≠ c s(u,w)) ∧
      ∀ S : Finset (Fin (d + 2)), S.card ≤ 2 →
        ∃ h : W → ℕ, ∀ u v w, F.Adj u v → F.Adj u w → v ≠ w →
          c s(u,v) ∈ S → c s(u,w) ∈ S → h u < h v ∨ h u < h w

private theorem countNeighbours {U : Type} {F : SimpleGraph U} (x : U)
    [Fintype (F.neighborSet x)] (A : Finset U) (ha : ∀ y, F.Adj x y ↔ y ∈ A) :
    F.degree x = A.card := by
  have eq : F.neighborFinset x = A := by
    ext y
    exact (mem_neighborFinset F x y).trans (ha y)
  rw [← card_neighborFinset_eq_degree, eq]

theorem H1_holds : H1 := by
  intro V _ G d
  let F : SimpleGraph (V × Bool) := {
    Adj := fun x y => (x.2 = y.2 ∧ G.Adj x.1 y.1) ∨
      (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ G.degree x.1 < d)
    symm := ⟨by
      intro x y h
      rcases h with ⟨e,a⟩ | ⟨e,b,l⟩
      · exact Or.inl ⟨e.symm,a.symm⟩
      · exact Or.inr ⟨e.symm,Ne.symm b,e ▸ l⟩⟩
    loopless := ⟨by
      intro x h
      rcases h with ⟨_,a⟩ | ⟨_,b,_⟩
      · exact a.ne rfl
      · exact b rfl⟩ }
  let : DecidableRel F.Adj := fun a b => Classical.propDecidable (F.Adj a b)
  refine ⟨F, fun _ _ a => Or.inl ⟨rfl,a⟩, ?_⟩
  rintro ⟨u,b⟩
  let L := (G.neighborFinset u).image (fun v => (v,b))
  have size : L.card = G.degree u := by
    unfold L
    rw [card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he),
      card_neighborFinset_eq_degree]
  have fresh : (u,!b) ∉ L := by simp [L]
  refine (countNeighbours (F := F) (u,b)
    (if G.degree u < d then insert (u,!b) L else L) ?_).trans ?_
  · rintro ⟨v,t⟩
    by_cases low : G.degree u < d <;> cases b <;> cases t <;>
      simp [F, L, low, mem_neighborFinset, eq_comm]
  · by_cases low : G.degree u < d
    · simp only [if_pos low, card_insert_of_notMem fresh, size]
    · simp only [if_neg low, size, add_zero]

/-- If all deficits are bounded by r, at most r doublings suffice. -/
private theorem completeDegrees (step : H1) (d r : ℕ) (V : Type) [Fintype V]
    (G : SimpleGraph V) (bounds : ∀ x, G.degree x ≤ d ∧ d ≤ G.degree x + r) :
    ∃ (W : Type) (_ : Fintype W) (F : SimpleGraph W) (f : V → W),
      Function.Injective f ∧ (∀ u v, G.Adj u v → F.Adj (f u) (f v)) ∧
      ∀ w, F.degree w = d := by
  induction r generalizing V with
  | zero =>
    exact ⟨V, inferInstance, G, id, Function.injective_id, fun _ _ e => e,
      fun x => by have := bounds x; omega⟩
  | succ r ih =>
    obtain ⟨J, incl, deg⟩ := step V G d
    have better : ∀ y, J.degree y ≤ d ∧ d ≤ J.degree y + r := by
      intro y
      have := bounds y.1
      rw [deg]
      split <;> omega
    obtain ⟨W, fw, F, f, inj, keep, reg⟩ := ih _ J better
    exact ⟨W, fw, F, fun u => f (u,false),
      fun _ _ h => congrArg Prod.fst (inj h), fun u v e => keep _ _ (incl u v e), reg⟩

/-- Rotate a hypothetical two-colour cycle to a vertex of maximum height.
The two incident cycle edges have distinct other endpoints. -/
private theorem threeColours {V : Type} {G : SimpleGraph V} {k : ℕ}
    (c : Sym2 V → Fin k)
    (orders : ∀ S : Finset (Fin k), S.card ≤ 2 →
      ∃ h : V → ℕ, ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w →
        c s(u,v) ∈ S → c s(u,w) ∈ S → h u < h v ∨ h u < h w)
    (x : V) (p : G.Walk x x) (cyc : p.IsCycle) :
    3 ≤ (p.edges.map c).toFinset.card := by
  by_contra! few
  obtain ⟨h, rise⟩ := orders (p.edges.map c).toFinset (by omega)
  obtain ⟨u, hu, top⟩ := exists_max_image p.support.toFinset h
    ⟨x, List.mem_toFinset.mpr p.start_mem_support⟩
  have mem := List.mem_toFinset.mp hu
  let q := p.rotate u mem
  have hq : q.IsCycle := cyc.rotate mem
  have edge (v : V) (hv : s(u,v) ∈ q.edges) :
      c s(u,v) ∈ (p.edges.map c).toFinset ∧ h v ≤ h u := by
    have old := (p.rotate_edges u mem).mem_iff.mp hv
    exact ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,old,rfl⟩),
      top v (List.mem_toFinset.mpr (p.snd_mem_support_of_mem_edges old))⟩
  have left := edge q.snd (Walk.mk_start_snd_mem_edges hq.not_nil)
  have right := edge q.penultimate (by
    rw [Sym2.eq_swap]
    exact Walk.mk_penultimate_end_mem_edges hq.not_nil)
  exact (rise u _ _ (Walk.adj_snd hq.not_nil) (Walk.adj_penultimate hq.not_nil).symm
    hq.snd_ne_penultimate left.1 right.1).elim
      (not_lt_of_ge left.2) (not_lt_of_ge right.2)

theorem main : H1 → H2 → OMA.R_opg_acyclic_edge_coloring_R1_H2_R3.H2 := by
  intro step labels V _ G dec _ high
  have hd : dec = (fun a b => Classical.propDecidable (G.Adj a b)) := Subsingleton.elim _ _
  subst dec
  let K := G.deleteEdges {e | G.IsBridge e}
  let : DecidableRel K.Adj := fun a b => Classical.propDecidable (K.Adj a b)
  have sub : K ≤ G := deleteEdges_le _
  have bounds : ∀ u, K.degree u ≤ G.maxDegree ∧ G.maxDegree ≤ K.degree u + G.maxDegree :=
    fun u => ⟨(degree_le_of_le sub).trans (G.degree_le_maxDegree u), Nat.le_add_left _ _⟩
  obtain ⟨W, fw, F, f, inj, keep, reg⟩ := completeDegrees step _ _ V K bounds
  obtain ⟨c, proper, orders⟩ := labels W F G.maxDegree high reg
  let a := fun e : Sym2 V => c (Sym2.map f e)
  change ∃ a : Sym2 V → Fin (G.maxDegree + 2),
    (∀ u v w, K.Adj u v → K.Adj u w → v ≠ w → a s(u,v) ≠ a s(u,w)) ∧
    ∀ x (p : K.Walk x x), p.IsCycle → 3 ≤ (p.edges.map a).toFinset.card
  refine ⟨a, ?_, threeColours (G := K) a ?_⟩
  · intro u v w uv uw ne
    exact proper _ _ _ (keep u v uv) (keep u w uw) (inj.ne ne)
  · intro S small
    obtain ⟨h, rise⟩ := orders S small
    refine ⟨h ∘ f, ?_⟩
    intro u v w uv uw ne hv hw
    exact rise _ _ _ (keep u v uv) (keep u w uw) (inj.ne ne) hv hw

end OMA.R_opg_acyclic_edge_coloring_R1_H2_R3_H2_R1
