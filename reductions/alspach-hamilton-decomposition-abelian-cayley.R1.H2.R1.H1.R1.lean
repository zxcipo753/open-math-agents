import OMAReductions.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1

open SimpleGraph Finset
open scoped Classical
open OMA.S_alspach_hamilton_decomposition_abelian_cayley
open OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1

namespace OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1_H1_R1

/-!
A parity test for decomposition in degree six. The variables at a vertex
are bits indexed by a colour and an edge to omit. A local factor checks
agreement along the edge in every coordinate of the chosen colour except
the omitted one. At the root all bits are fixed to zero.

On expanding the product, any colour class that disconnects on deleting
one edge contributes zero. Flip the corresponding bit outside the root
component. Every surviving class therefore has minimum degree two, so
the degree budget forces three connected spanning cycles.

The two masks allow restrictions on colours zero and one, leaving colour
two unrestricted. This breaks the symmetry that would otherwise pair
terms under a global colour swap. The product also runs over nonedges
for ease of expansion. They contribute a unit when both masks are
subsets of the edge set, since only colour two is then available.

For example, given three spanning cycles partitioning the edges, take
the first two as masks. Any surviving term must use every edge of both
masks by degree two. Each cycle stays connected after one deletion, so
the only compatible rooted labelling is zero.
-/

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem extract (G : SimpleGraph V) (r : V)
    (w : Sym2 V → Fin 3 → ZMod 2)
    (test :
      (∑ b : Fin 3 → Sym2 V → V → ZMod 2 with ∀ i d, b i d r = 0,
        ∏ e : Sym2 V, ∑ i : Fin 3,
          if e ∈ G.edgeSet →
            ∀ d, e ≠ d → ∀ x y, e = s(x,y) → b i d x = b i d y
          then w e i else 0) ≠ 0) :
    ∃ (c : Sym2 V → Fin 3) (K : Fin 3 → SimpleGraph V),
      (∀ i x y, (K i).Adj x y ↔ G.Adj x y ∧ c s(x,y) = i) ∧
      ∀ i d, ((K i).deleteEdges {d}).Connected := by
  classical
  simp only [Fintype.prod_sum] at test
  rw [sum_comm] at test
  obtain ⟨c, _, hc⟩ := exists_ne_zero_of_sum_ne_zero test
  let K (i : Fin 3) : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ c s(x,y) = i
      symm := by
        constructor
        intro x y h
        exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
      loopless := by
        constructor
        intro x h
        exact h.1.ne rfl }
  refine ⟨c, K, fun _ _ _ => Iff.rfl, ?_⟩
  intro i d
  let D := (K i).deleteEdges {d}
  have hr : ∀ v, D.Reachable r v := by
    intro v
    by_contra hv
    let a : Fin 3 → Sym2 V → V → ZMod 2 :=
      fun j f x => if j = i ∧ f = d ∧ ¬ D.Reachable r x then 1 else 0
    have ha : a ≠ 0 := by
      intro he
      have hh := congrFun (congrFun (congrFun he i) d) v
      simp [a, hv] at hh
    have root : ∀ j f, a j f r = 0 := by
      intro j f
      simp [a]
    have agree : ∀ e ∈ G.edgeSet, ∀ f, e ≠ f → ∀ x y, e = s(x,y) →
        a (c e) f x = a (c e) f y := by
      rintro e he f hne x y rfl
      by_cases h : c s(x,y) = i ∧ f = d
      · obtain ⟨hi, rfl⟩ := h
        have hxy : D.Adj x y :=
          deleteEdges_adj.mpr ⟨⟨he, hi⟩, hne⟩
        have hiff : D.Reachable r x ↔ D.Reachable r y :=
          ⟨fun hx => hx.trans hxy.reachable, fun hy => hy.trans hxy.symm.reachable⟩
        simp [a, hiff]
      · by_cases hi : c s(x,y) = i
        · have hf : f ≠ d := fun hfd => h ⟨hi,hfd⟩
          simp [a, hf]
        · simp [a, hi]
    apply hc
    refine sum_involution (fun b _ => b + a) ?_ ?_ ?_ ?_
    · intro b _
      have eq (e : Sym2 V) :
          (e ∈ G.edgeSet → ∀ f, e ≠ f → ∀ x y, e = s(x,y) →
            (b + a) (c e) f x = (b + a) (c e) f y) ↔
          (e ∈ G.edgeSet → ∀ f, e ≠ f → ∀ x y, e = s(x,y) →
            b (c e) f x = b (c e) f y) := by
        constructor
        · intro h he f hf x y hxy
          have hh := h he f hf x y hxy
          simpa only [Pi.add_apply, agree e he f hf x y hxy, add_left_inj] using hh
        · intro h he f hf x y hxy
          simp only [Pi.add_apply, agree e he f hf x y hxy, h he f hf x y hxy]
      simp only [eq, CharTwo.add_self_eq_zero]
    · intro b _ _ h
      exact ha (add_left_cancel (h.trans (add_zero b).symm))
    · intro b hb
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro j f
      simp only [Pi.add_apply, root, (mem_filter.mp hb).2 j f, add_zero]
    · intro b _
      funext j f x
      simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have : Nonempty V := ⟨r⟩
  exact ⟨fun x y => (hr x).symm.trans (hr y)⟩



private theorem two_neighbors [Nontrivial V] (K : SimpleGraph V)
    [DecidableRel K.Adj] (h : ∀ d, (K.deleteEdges {d}).Connected)
    (x : V) : 2 ≤ K.degree x := by
  have step (d : Sym2 V) : ∃ y, K.Adj x y ∧ s(x,y) ≠ d := by
    obtain ⟨z, hz⟩ := exists_ne x
    obtain ⟨p⟩ := h d x z
    cases p with
    | nil => exact (hz rfl).elim
    | cons e _ => exact ⟨_, deleteEdges_adj.mp e⟩
  obtain ⟨y, hy, _⟩ := step s(x,x)
  obtain ⟨z, hz, hn⟩ := step s(x,y)
  have ne : y ≠ z := by rintro rfl; exact hn rfl
  rw [← card_neighborFinset_eq_degree]
  have hsub : ({y,z} : Finset V) ⊆ K.neighborFinset x := by
    intro v hv
    rw [mem_neighborFinset]
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hy
    · exact hz
  simpa [ne] using card_le_card hsub

private theorem assemble (G : SimpleGraph V) (c : Sym2 V → Fin 3)
    (K : Fin 3 → SimpleGraph V)
    (edge : ∀ i x y, (K i).Adj x y ↔ G.Adj x y ∧ c s(x,y) = i)
    (con : ∀ i, (K i).Connected)
    [∀ i, DecidableRel (K i).Adj]
    (reg : ∀ i x, (K i).degree x = 2) :
    ∃ (u : Fin 3 → V) (p : ∀ i, G.Walk (u i) (u i)),
      (∀ i, (p i).IsHamiltonianCycle) ∧
      (∀ i j, i ≠ j → ∀ e ∈ (p i).edges, e ∉ (p j).edges) ∧
      (∀ e ∈ G.edgeSet, ∃ i, e ∈ (p i).edges) := by
  choose u q hq cover using fun i =>
    connected_two_regular_hamiltonian_cycle (K i) (con i) (reg i)
  have le (i) : K i ≤ G := fun x y h => ((edge i x y).mp h).1
  let p (i) := (q i).map (Hom.ofLE (le i))
  have edges (i) : (p i).edges = (q i).edges := by
    unfold p
    rw [Walk.edges_map]
    change List.map (Sym2.map id) (q i).edges = _
    rw [Sym2.map_id, List.map_id]
  have mem (i) (e : Sym2 V) : e ∈ (K i).edgeSet ↔ e ∈ G.edgeSet ∧ c e = i := by
    induction e using Sym2.inductionOn with
    | _ x y => exact edge i x y
  refine ⟨u,p,fun i => Walk.IsHamiltonianCycle.map (f := Hom.ofLE (le i))
    (show Function.Bijective (id : V → V) from Function.bijective_id) (hq i), ?_, ?_⟩
  · intro i j hij e hi hj
    rw [edges] at hi hj
    exact hij (((mem i e).mp ((q i).edges_subset_edgeSet hi)).2.symm.trans
      ((mem j e).mp ((q j).edges_subset_edgeSet hj)).2)
  · intro e he
    refine ⟨c e, ?_⟩
    rw [edges]
    exact cover _ e ((mem _ e).mpr ⟨he, rfl⟩)

private theorem regular [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (six : ∀ x, G.degree x = 6) (c : Sym2 V → Fin 3)
    (K : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (K i).Adj]
    (edge : ∀ i x y, (K i).Adj x y ↔ G.Adj x y ∧ c s(x,y) = i)
    (con : ∀ i d, ((K i).deleteEdges {d}).Connected) :
    ∀ i x, (K i).degree x = 2 := by
  intro i x
  have fibers (j) : (K j).degree x =
      ((G.neighborFinset x).filter (fun y => c s(x,y) = j)).card := by
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp [edge]
  have count : ∑ j, (K j).degree x = 6 := by
    simp_rw [fibers]
    rw [sum_card_fiberwise_eq_card_filter (G.neighborFinset x) univ (fun y => c s(x,y))]
    simp [six]
  rw [Fin.sum_univ_three] at count
  have h0 := two_neighbors _ (con 0) x
  have h1 := two_neighbors _ (con 1) x
  have h2 := two_neighbors _ (con 2) x
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl <;> omega

private theorem classify (Q B C D E F : Prop) [Decidable B] [Decidable C]
    (u : E ↔ Q ∧ ¬ B) (w : F ↔ E ∧ ¬ C) (av : B → Q)
    (bv : C ↔ E ∧ ¬ F) (zv : D ↔ F) :
    let j : Fin 3 := if B then 0 else if C then 1 else 2
    (B ↔ Q ∧ j = 0) ∧ (C ↔ Q ∧ j = 1) ∧ (D ↔ Q ∧ j = 2) := by
  dsimp only
  split_ifs <;> norm_num <;> tauto

/-- When every inverse pair already connects the group, the three
translation factors give the required cycles without a parity test. -/
private theorem steps {A : Type} [Fintype A] [DecidableEq A] [AddCommGroup A]
    (S : Finset A) (h0 : 0 ∉ S) (hs : ∀ a ∈ S, -a ∈ S) (hn : S.card = 6)
    (hp : ∀ a ∈ S, a ≠ -a)
    (gen : ∀ a ∈ S, (cayley {a,-a}).Connected) :
    ∃ (u : Fin 3 → A) (p : ∀ i, (cayley S).Walk (u i) (u i)),
      (∀ i, (p i).IsHamiltonianCycle) ∧
      (∀ i j, i ≠ j → ∀ e ∈ (p i).edges, e ∉ (p j).edges) ∧
      (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (p i).edges) := by
  classical
  have peel (T : Finset A) (sub : T ⊆ S) (sym : ∀ x ∈ T, -x ∈ T) (pos : 0 < T.card) :
      ∃ a ∈ T, ∃ U : Finset A,
        U ⊆ T ∧ (∀ x ∈ U, -x ∈ U) ∧ U.card + 2 = T.card ∧
        ∀ x, x ∈ U ↔ x ∈ T ∧ x ∉ ({a,-a} : Finset A) := by
    obtain ⟨a,ha⟩ := card_pos.mp pos
    have incl : ({a,-a} : Finset A) ⊆ T := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact sym a ha
    refine ⟨a, ha, T \ {a,-a}, sdiff_subset, ?_, ?_, fun _ => mem_sdiff⟩
    · intro x hx
      obtain ⟨ht,hx⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨sym x ht, ?_⟩
      simp only [mem_insert, mem_singleton, neg_eq_iff_eq_neg, neg_neg] at hx ⊢
      tauto
    · have eq := card_sdiff_add_card_eq_card incl
      simpa [hp a (sub ha)] using eq
  obtain ⟨a,ha,U,hu,su,nu,mu⟩ := peel S (Subset.refl _) hs (by omega)
  obtain ⟨b,hb,W,hw,sw,nw,mw⟩ := peel U hu su (by omega)
  obtain ⟨z,hz,L,_,_,nl,ml⟩ := peel W (hw.trans hu) sw (by omega)
  have l0 : L = ∅ := card_eq_zero.mp (by omega)
  let t : Fin 3 → A := ![a,b,z]
  have ht (i : Fin 3) : t i ∈ S := by
    fin_cases i
    · exact ha
    · exact hu hb
    · exact hu (hw hz)
  let P (i : Fin 3) : Finset A := {t i,-t i}
  have ps (i) : P i ⊆ S := by
    intro x hx
    simp only [P, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ht i
    · exact hs _ (ht i)
  have pair (i) (x y : A) : (cayley (P i)).Adj x y ↔ y - x ∈ P i := by
    apply cayley_adj_iff (fun h => h0 (ps i h))
    intro v hv
    simp only [P, mem_insert, mem_singleton] at hv ⊢
    rcases hv with rfl | rfl <;> simp
  let K (i) := cayley (P i)
  let c (e : Sym2 A) : Fin 3 := if e ∈ (K 0).edgeSet then 0 else
    if e ∈ (K 1).edgeSet then 1 else 2
  have edge (i) (x y : A) : (K i).Adj x y ↔ (cayley S).Adj x y ∧ c s(x,y) = i := by
    let v := y - x
    have u : v ∈ U ↔ v ∈ S ∧ v ∉ P 0 := mu v
    have w : v ∈ W ↔ v ∈ U ∧ v ∉ P 1 := mw v
    have av : v ∈ P 0 → v ∈ S := fun h => ps 0 h
    have bv : v ∈ P 1 ↔ v ∈ U ∧ v ∉ W := by
      have sub : v ∈ P 1 → v ∈ U := by
        change v ∈ ({b,-b} : Finset A) → _
        simp only [mem_insert, mem_singleton]
        exact fun h => h.elim (fun e => e.symm ▸ hb) (fun e => e.symm ▸ su b hb)
      exact ⟨fun h => ⟨sub h, fun hW => (w.mp hW).2 h⟩,
        fun h => Classical.byContradiction fun hn => h.2 (w.mpr ⟨h.1,hn⟩)⟩
    have zv : v ∈ P 2 ↔ v ∈ W := by
      have sub : v ∈ P 2 → v ∈ W := by
        change v ∈ ({z,-z} : Finset A) → _
        simp only [mem_insert, mem_singleton]
        exact fun h => h.elim (fun e => e.symm ▸ hz) (fun e => e.symm ▸ sw z hz)
      exact ⟨sub, fun h => by
        by_contra hnot
        have hmem := (ml v).mpr ⟨h,hnot⟩
        simp [l0] at hmem⟩
    simp only [c, K, mem_edgeSet, pair, cayley_adj_iff h0 hs]
    change v ∈ P i ↔ v ∈ S ∧ (if v ∈ P 0 then (0 : Fin 3) else if v ∈ P 1 then 1 else 2) = i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    have H := classify _ _ _ _ _ _ u w av bv zv
    rcases hi with rfl | rfl | rfl
    · exact H.1
    · exact H.2.1
    · exact H.2.2
  refine assemble _ c K edge (fun i => gen _ (ht i)) ?_
  intro i x
  rw [← card_neighborFinset_eq_degree]
  have eq : (K i).neighborFinset x = (P i).map
      ⟨fun s => x + s, fun _ _ h => add_left_cancel h⟩ := by
    ext y
    rw [mem_neighborFinset, pair, mem_map]
    exact ⟨fun h => ⟨y-x,h,add_sub_cancel x y⟩, by
      rintro ⟨s,h,rfl⟩
      change x + s - x ∈ P i
      rwa [add_sub_cancel_left]⟩
  rw [eq, card_map]
  simp [P, hp _ (ht i)]

/-- No involutions, with at least one disconnected inverse-pair factor. -/
def H1 : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℕ) [∀ i, NeZero (d i)],
    (∀ i, IsPrimePow (d i)) →
    let A := ∀ i : Fin r, ZMod (d i)
    7 ≤ Fintype.card A → ∀ S : Finset A,
    0 ∉ S → (∀ a ∈ S, -a ∈ S) → S.card = 6 → (cayley S).Connected →
    (∀ a ∈ S, a ≠ -a) → (∃ a ∈ S, ¬ (cayley {a,-a}).Connected) →
    ∃ U W : Finset (Sym2 A),
      let w (e : Sym2 A) (i : Fin 3) : ZMod 2 :=
        if (i = 0 ∧ e ∈ U) ∨ (i = 1 ∧ e ∈ W) ∨ i = 2 then 1 else 0
      (∑ b : Fin 3 → Sym2 A → A → ZMod 2 with ∀ i f, b i f 0 = 0,
        ∏ e : Sym2 A, ∑ i : Fin 3,
          if e ∈ (cayley S).edgeSet →
            ∀ f, e ≠ f → ∀ x y, e = s(x,y) → b i f x = b i f y
          then w e i else 0) ≠ 0

/-- The connection set contains an involution. -/
def H2 : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℕ) [∀ i, NeZero (d i)],
    (∀ i, IsPrimePow (d i)) →
    let A := ∀ i : Fin r, ZMod (d i)
    7 ≤ Fintype.card A → ∀ S : Finset A,
    0 ∉ S → (∀ a ∈ S, -a ∈ S) → S.card = 6 → (cayley S).Connected →
    (∃ a ∈ S, a = -a) →
    ∃ U W : Finset (Sym2 A),
      let w (e : Sym2 A) (i : Fin 3) : ZMod 2 :=
        if (i = 0 ∧ e ∈ U) ∨ (i = 1 ∧ e ∈ W) ∨ i = 2 then 1 else 0
      (∑ b : Fin 3 → Sym2 A → A → ZMod 2 with ∀ i f, b i f 0 = 0,
        ∏ e : Sym2 A, ∑ i : Fin 3,
          if e ∈ (cayley S).edgeSet →
            ∀ f, e ≠ f → ∀ x y, e = s(x,y) → b i f x = b i f y
          then w e i else 0) ≠ 0

theorem main : H1 → H2 → OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1.H1 := by
  classical
  intro h1 h2 r d _ hprime hn S h0 hs h6 hg
  let A := ∀ i : Fin r, ZMod (d i)
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by
    change 1 < Fintype.card (∀ i : Fin r, ZMod (d i))
    omega)
  have solve (w : Sym2 A → Fin 3 → ZMod 2)
      (test : (∑ b : Fin 3 → Sym2 A → A → ZMod 2 with ∀ i f, b i f 0 = 0,
        ∏ e : Sym2 A, ∑ i : Fin 3,
          if e ∈ (cayley S).edgeSet →
            ∀ f, e ≠ f → ∀ x y, e = s(x,y) → b i f x = b i f y
          then w e i else 0) ≠ 0) :
      ∃ (u : Fin 3 → A) (p : ∀ i, (cayley S).Walk (u i) (u i)),
        (∀ i, (p i).IsHamiltonianCycle) ∧
        (∀ i j, i ≠ j → ∀ e ∈ (p i).edges, e ∉ (p j).edges) ∧
        (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (p i).edges) := by
    obtain ⟨c,K,edge,con⟩ := extract (cayley S) 0 w test
    have six (x : A) : (cayley S).degree x = 6 :=
      (cayley_degree_eq h0 hs x).trans h6
    exact assemble _ c K edge
      (fun i => (con i s(0,0)).mono (deleteEdges_le _))
      (regular _ six c K edge con)
  by_cases hp : ∀ a ∈ S, a ≠ -a
  · by_cases gen : ∀ a ∈ S, (cayley {a,-a}).Connected
    · exact steps S h0 hs h6 hp gen
    push Not at gen
    obtain ⟨U,W,hw⟩ := h1 r d hprime hn S h0 hs h6 hg hp gen
    exact solve (fun e i => if (i = 0 ∧ e ∈ U) ∨ (i = 1 ∧ e ∈ W) ∨ i = 2 then 1 else 0) hw
  · push Not at hp
    obtain ⟨U,W,hw⟩ := h2 r d hprime hn S h0 hs h6 hg hp
    exact solve (fun e i => if (i = 0 ∧ e ∈ U) ∨ (i = 1 ∧ e ∈ W) ∨ i = 2 then 1 else 0) hw

end OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1_H1_R1
