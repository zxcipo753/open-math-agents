import OMAStatements.S_opg_decomposing_an_eulerian_graph_into_cycles

/-!
# Reduction `opg-decomposing-an-eulerian-graph-into-cycles.R2`

Reduces Hajós' cycle-decomposition conjecture for connected Eulerian simple graphs
(`2 * D.card ≤ |V| - 1`) by:
1. Discharging `|V| = 1` (`D = ∅`) and proving `|V| = 2` is impossible for connected Eulerian
   graphs.
2. Proving unconditionally `|V| = 3` (`G = K_3`, decomposed into one 3-cycle) and `|V| = 4`
   (every connected Eulerian 4-vertex graph is 2-regular hence isomorphic to `C_4`, decomposed
   into one 4-cycle).
3. Splitting the remaining `5 ≤ Fintype.card V` connected Eulerian graphs by bipartiteness:
   - `H1`: bipartite connected Eulerian graphs (`G.Colorable 2`), and
   - `H2`: non-bipartite connected Eulerian graphs (`¬ G.Colorable 2`).
-/

namespace OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R2

open OMA.S_opg_decomposing_an_eulerian_graph_into_cycles

private lemma deg_pos_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) (v : V) : 0 < G.degree v := by
  have hex : ∃ w : V, w ≠ v := by
    by_contra hall
    push Not at hall
    have hsub : Subsingleton V := ⟨fun x y => (hall x).trans (hall y).symm⟩
    have hle := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  obtain ⟨w, hwv⟩ := hex
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact absurd rfl hwv
  | cons hadj _ =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset G v _).mpr hadj⟩

private lemma case_card_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (heven : ∀ v, Even (G.degree v)) (h3 : Fintype.card V = 3) :
    ∃ D : Finset (Finset (Sym2 V)), (∀ S ∈ D, IsCycleEdgeSet G S) ∧
      (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.sup id = G.edgeFinset ∧
      2 * D.card ≤ Fintype.card V - 1 := by
  have hdeg2 : ∀ v : V, G.degree v = 2 := by
    intro v
    have hpos := deg_pos_of_connected hconn (by omega) v
    have hlt := G.degree_lt_card_verts v
    rcases heven v with ⟨m, hm⟩
    omega
  have hcomp : ∀ a b : V, G.Adj a b ↔ a ≠ b := by
    intro a b
    constructor
    · exact G.ne_of_adj
    · intro hab
      have hsub : G.neighborFinset a ⊆ Finset.univ.erase a := by
        intro w hw
        exact Finset.mem_erase.mpr
          ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G a w).mp hw)).symm, Finset.mem_univ w⟩
      have hcard : (G.neighborFinset a).card = (Finset.univ.erase a).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2 a,
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, h3]
      have hEq := Finset.eq_of_subset_of_card_le hsub hcard.ge
      exact (SimpleGraph.mem_neighborFinset G a b).mp
        (hEq.symm ▸ Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
  let e : Fin 3 ≃ V := (Fintype.equivFinOfCardEq h3).symm
  have hne : ∀ i j : Fin 3, i ≠ j → e i ≠ e j := fun i j hij h => hij (e.injective h)
  let c : G.Walk (e 0) (e 0) :=
    .cons ((hcomp _ _).mpr (hne 0 1 (by decide)))
      (.cons ((hcomp _ _).mpr (hne 1 2 (by decide)))
        (.cons ((hcomp _ _).mpr (hne 2 0 (by decide))) .nil))
  have hc_edges : c.edges = [s(e 0, e 1), s(e 1, e 2), s(e 2, e 0)] := rfl
  have hc_supp : c.support = [e 0, e 1, e 2, e 0] := rfl
  have hc_cyc : c.IsCycle := by
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · rw [hc_edges]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        Sym2.eq_iff, e.injective.eq_iff, List.nodup_nil, and_true]
      decide
    · intro hnil
      have hlen := congrArg SimpleGraph.Walk.length hnil
      simp [c] at hlen
    · rw [hc_supp]
      simp only [List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, e.injective.eq_iff, List.nodup_nil, and_true]
      decide
  have hEq : c.edges.toFinset = G.edgeFinset := by
    have hsub : c.edges.toFinset ⊆ G.edgeFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx
      rw [SimpleGraph.mem_edgeFinset]
      exact c.edges_subset_edgeSet hx
    have hcard_c : c.edges.toFinset.card = 3 := by
      rw [List.toFinset_card_of_nodup hc_cyc.isTrail.edges_nodup, hc_edges]
      rfl
    have hcard_G : G.edgeFinset.card = 3 := by
      have hhs := G.sum_degrees_eq_twice_card_edges
      have hsum : ∑ v : V, G.degree v = 6 := by
        simp only [hdeg2, Finset.sum_const, Finset.card_univ, h3, smul_eq_mul]
      omega
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨{G.edgeFinset}, ?_, ?_, ?_, ?_⟩
  · intro S hS
    rw [Finset.mem_singleton] at hS
    rw [hS]
    exact ⟨e 0, c, hc_cyc, hEq⟩
  · simp
  · simp
  · rw [Finset.card_singleton, h3]

private lemma case_card_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (heven : ∀ v, Even (G.degree v)) (h4 : Fintype.card V = 4) :
    ∃ D : Finset (Finset (Sym2 V)), (∀ S ∈ D, IsCycleEdgeSet G S) ∧
      (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.sup id = G.edgeFinset ∧
      2 * D.card ≤ Fintype.card V - 1 := by
  have hdeg2 : ∀ v : V, G.degree v = 2 := by
    intro v
    have hpos := deg_pos_of_connected hconn (by omega) v
    have hlt := G.degree_lt_card_verts v
    rcases heven v with ⟨m, hm⟩
    omega
  obtain ⟨v₀⟩ := hconn.nonempty
  have hcard_nb0 : (G.neighborFinset v₀).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2 v₀]
  obtain ⟨v₁, v₂, h12, hnb0⟩ := Finset.card_eq_two.mp hcard_nb0
  have h01 : G.Adj v₀ v₁ := (SimpleGraph.mem_neighborFinset G v₀ v₁).mp (by rw [hnb0]; simp)
  have h02 : G.Adj v₀ v₂ := (SimpleGraph.mem_neighborFinset G v₀ v₂).mp (by rw [hnb0]; simp)
  have hne01 : v₀ ≠ v₁ := G.ne_of_adj h01
  have hne02 : v₀ ≠ v₂ := G.ne_of_adj h02
  have hrest_card : (Finset.univ \ ({v₀, v₁, v₂} : Finset V)).card = 1 := by
    have hcard3 : ({v₀, v₁, v₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h12]
      · simp [hne01, hne02]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, h4, hcard3]
  obtain ⟨v₃, hv₃_eq⟩ := Finset.card_eq_one.mp hrest_card
  have hv₃_mem : v₃ ∈ Finset.univ \ ({v₀, v₁, v₂} : Finset V) := by rw [hv₃_eq]; simp
  have hv₃_not : v₃ ∉ ({v₀, v₁, v₂} : Finset V) := (Finset.mem_sdiff.mp hv₃_mem).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv₃_not
  rcases hv₃_not with ⟨hne30, hne31, hne32⟩
  have hcov : ∀ w : V, w = v₀ ∨ w = v₁ ∨ w = v₂ ∨ w = v₃ := by
    intro w
    by_cases hw : w ∈ ({v₀, v₁, v₂} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      tauto
    · have hw3 : w ∈ Finset.univ \ ({v₀, v₁, v₂} : Finset V) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
      rw [hv₃_eq, Finset.mem_singleton] at hw3
      exact Or.inr (Or.inr (Or.inr hw3))
  have hn03 : ¬ G.Adj v₀ v₃ := by
    intro hadj
    have hmem : v₃ ∈ G.neighborFinset v₀ := (SimpleGraph.mem_neighborFinset G v₀ v₃).mpr hadj
    rw [hnb0] at hmem
    simp [hne31, hne32] at hmem
  have hnb3_sub : G.neighborFinset v₃ ⊆ {v₁, v₂} := by
    intro w hw
    have hadj := (SimpleGraph.mem_neighborFinset G v₃ w).mp hw
    rcases hcov w with rfl | rfl | rfl | rfl
    · exact absurd hadj.symm hn03
    · simp
    · simp
    · exact absurd hadj G.irrefl
  have hnb3_eq : G.neighborFinset v₃ = {v₁, v₂} := by
    refine Finset.eq_of_subset_of_card_le hnb3_sub ?_
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2 v₃, Finset.card_pair h12]
  have h31 : G.Adj v₃ v₁ := (SimpleGraph.mem_neighborFinset G v₃ v₁).mp (by rw [hnb3_eq]; simp)
  have h32 : G.Adj v₃ v₂ := (SimpleGraph.mem_neighborFinset G v₃ v₂).mp (by rw [hnb3_eq]; simp)
  let c : G.Walk v₀ v₀ :=
    .cons h01 (.cons h31.symm (.cons h32 (.cons h02.symm .nil)))
  have hc_edges : c.edges = [s(v₀, v₁), s(v₁, v₃), s(v₃, v₂), s(v₂, v₀)] := rfl
  have hc_supp : c.support = [v₀, v₁, v₃, v₂, v₀] := rfl
  have hc_cyc : c.IsCycle := by
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · rw [hc_edges]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        Sym2.eq_iff, List.nodup_nil, and_true]
      tauto
    · intro hnil
      have hlen := congrArg SimpleGraph.Walk.length hnil
      simp [c] at hlen
    · rw [hc_supp]
      simp only [List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, and_true]
      tauto
  have hEq : c.edges.toFinset = G.edgeFinset := by
    have hsub : c.edges.toFinset ⊆ G.edgeFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx
      rw [SimpleGraph.mem_edgeFinset]
      exact c.edges_subset_edgeSet hx
    have hcard_c : c.edges.toFinset.card = 4 := by
      rw [List.toFinset_card_of_nodup hc_cyc.isTrail.edges_nodup, hc_edges]
      rfl
    have hcard_G : G.edgeFinset.card = 4 := by
      have hhs := G.sum_degrees_eq_twice_card_edges
      have hsum : ∑ v : V, G.degree v = 8 := by
        simp only [hdeg2, Finset.sum_const, Finset.card_univ, h4, smul_eq_mul]
      omega
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨{G.edgeFinset}, ?_, ?_, ?_, ?_⟩
  · intro S hS
    rw [Finset.mem_singleton] at hS
    rw [hS]
    exact ⟨v₀, c, hc_cyc, hEq⟩
  · simp
  · simp
  · rw [Finset.card_singleton, h4]
    norm_num

/-- Bipartite connected Eulerian graphs on `5 ≤ Fintype.card V` vertices satisfy Hajós' bound. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    5 ≤ Fintype.card V → G.Colorable 2 → G.Connected → (∀ v, Even (G.degree v)) →
      ∃ D : Finset (Finset (Sym2 V)), (∀ S ∈ D, IsCycleEdgeSet G S) ∧
        (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.sup id = G.edgeFinset ∧
        2 * D.card ≤ Fintype.card V - 1

/-- Non-bipartite connected Eulerian graphs on `5 ≤ Fintype.card V` vertices satisfy Hajós' bound. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    5 ≤ Fintype.card V → ¬ G.Colorable 2 → G.Connected → (∀ v, Even (G.degree v)) →
      ∃ D : Finset (Finset (Sym2 V)), (∀ S ∈ D, IsCycleEdgeSet G S) ∧
        (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.sup id = G.edgeFinset ∧
        2 * D.card ≤ Fintype.card V - 1

theorem main : H1 → H2 → type_of% @OMA.S_opg_decomposing_an_eulerian_graph_into_cycles.main := by
  intro hbip hnonbip V _ _ G _ hconn heven
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  by_cases h1 : Fintype.card V = 1
  · refine ⟨∅, by simp, by simp, ?_, by simp⟩
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    symm
    rw [Finset.sup_empty, Finset.bot_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      exact G.ne_of_adj he (hsub.elim a b)
  · by_cases h2 : Fintype.card V = 2
    · exfalso
      obtain ⟨v⟩ := hconn.nonempty
      have hpos_d := deg_pos_of_connected hconn (by omega) v
      have hlt_d := G.degree_lt_card_verts v
      rcases heven v with ⟨m, hm⟩
      omega
    · by_cases h3 : Fintype.card V = 3
      · exact case_card_three G hconn heven h3
      · by_cases h4 : Fintype.card V = 4
        · exact case_card_four G hconn heven h4
        · have h5 : 5 ≤ Fintype.card V := by omega
          by_cases hcol : G.Colorable 2
          · exact hbip V G h5 hcol hconn heven
          · exact hnonbip V G h5 hcol hconn heven

end OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R2
