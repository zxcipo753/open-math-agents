import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H1_R1

/-!
# Directed-Path and `n = 4` Elimination for Sumner's Conjecture (`R4.H1.R1.H1`)

Unconditionally proves two classical families directly from
`SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H1.R1.H1`:
1. **All directed paths** (`directed_path_embeds`): via Rédei's vertex-insertion theorem
   (`exists_directed_path`), every tournament on `m` vertices contains an injective directed path
   of every length `k ≤ m`, embedding every directed path on `n` vertices into every tournament
   on `2n - 2 ≥ n` vertices.
2. **Complete closure of `n = 4`** (`n_eq_four_embeds`): every non-star oriented tree on `4`
   vertices is an orientation of `P_4`. Every `6`-vertex tournament has a vertex of out-degree
   `≥ 3` and a vertex of in-degree `≥ 3` (by the degree-sum identity `∑ d = 15`), and any
   `3`-element subset contains an arc, resolving all four non-star orientations of `P_4`
   (`→→→` by Rédei, and `←→→`, `→→←`, `←→←` inside a `3`-element out- or in-neighborhood).

Splits the remaining non-star, non-directed-path oriented trees in strongly connected
`(2n - 2)`-tournaments cleanly into:
- `H1`: `5 ≤ n ≤ 6`, and
- `H2`: `7 ≤ n ≤ 9`.
-/

namespace OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H1_R1_H1_R1

open SimpleGraph Digraph Finset SumnerUniversalTournamentConjecture
open scoped Classical

/-- Remaining small-order non-star, non-directed-path oriented trees (`5 ≤ n ≤ 6`). -/
def H1 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → n ≤ 6 →
    (∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G) →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (¬ ∃ c : W, ∀ u v : W, D.Adj u v → u = c ∨ v = c) →
      (¬ ∃ e : W ≃ Fin n, ∀ u v : W, D.Adj u v → (e u).val + 1 = (e v).val) →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → ∃ u ∈ S, ∃ w ∈ Sᶜ, G.Adj w u) →
        Embeds D G

/-- Remaining medium-order non-star, non-directed-path oriented trees (`7 ≤ n ≤ 9`). -/
def H2 : Prop :=
  ∀ (n : ℕ), 7 ≤ n → n ≤ 9 →
    (∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G) →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (¬ ∃ c : W, ∀ u v : W, D.Adj u v → u = c ∨ v = c) →
      (¬ ∃ e : W ≃ Fin n, ∀ u v : W, D.Adj u v → (e u).val + 1 = (e v).val) →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → ∃ u ∈ S, ∃ w ∈ Sᶜ, G.Adj w u) →
        Embeds D G

lemma tournament_adj_or_rev {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (hne : u ≠ v) : G.Adj u v ∨ G.Adj v u := by
  by_cases h : G.Adj u v
  · exact Or.inl h
  · exact Or.inr (not_not.mp ((hG.2 u v hne).not.mp h))

lemma exists_directed_path_list {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsTournament) :
    ∀ k : ℕ, k ≤ Fintype.card V →
      ∃ l : List V, l.length = k ∧ l.Nodup ∧ l.IsChain G.Adj := by
  have hinsert : ∀ (l : List V), l.Nodup → l.IsChain G.Adj → ∀ (v : V), v ∉ l →
      ∃ l' : List V, l'.length = l.length + 1 ∧ l'.Nodup ∧ l'.IsChain G.Adj ∧
        (∀ x, x ∈ l' ↔ x = v ∨ x ∈ l) ∧
        (∀ a t, l = a :: t → ∃ b r, l' = b :: r ∧ (b = v ∨ b = a)) := by
    intro l
    induction l with
    | nil =>
      intro _ _ v _
      exact ⟨[v], by simp, by simp, by simp, by simp, fun a t h => by cases h⟩
    | cons a t ih =>
      intro hnd hchain v hv
      have hva : v ≠ a := fun h => hv (by simp [h])
      rcases tournament_adj_or_rev hG hva with hva_adj | hav_adj
      · refine ⟨v :: a :: t, by simp, List.nodup_cons.mpr ⟨hv, hnd⟩,
          List.isChain_cons_cons.mpr ⟨hva_adj, hchain⟩, by simp, ?_⟩
        intro a' t' heq
        cases heq
        exact ⟨v, a :: t, rfl, Or.inl rfl⟩
      · have ht_nd : t.Nodup := (List.nodup_cons.mp hnd).2
        have ha_notin : a ∉ t := (List.nodup_cons.mp hnd).1
        have hv_notin : v ∉ t := fun h => hv (List.mem_cons_of_mem a h)
        have ht_chain : t.IsChain G.Adj := List.IsChain.tail hchain
        obtain ⟨t', ht'_len, ht'_nd, ht'_chain, ht'_mem, ht'_hd⟩ := ih ht_nd ht_chain v hv_notin
        have ha_notin' : a ∉ t' := fun h => by
          rcases (ht'_mem a).mp h with rfl | hmem
          · exact hva rfl
          · exact ha_notin hmem
        refine ⟨a :: t', by simp [ht'_len], List.nodup_cons.mpr ⟨ha_notin', ht'_nd⟩, ?_, ?_, ?_⟩
        · cases t with
          | nil =>
            have ht'_eq : t' = [v] := by
              cases t' with
              | nil => simp at ht'_len
              | cons b r =>
                have hr : r = [] := List.eq_nil_of_length_eq_zero (by
                  simp only [List.length_cons, List.length_nil] at ht'_len
                  omega)
                subst hr
                have hb : b = v := by simpa using (ht'_mem b).mp (by simp)
                subst hb; rfl
            rw [ht'_eq]
            exact List.isChain_cons_cons.mpr ⟨hav_adj, by simp⟩
          | cons c cs =>
            obtain ⟨b, r, ht'_eq, hbv | hbc⟩ := ht'_hd c cs rfl
            · rw [ht'_eq]
              exact List.isChain_cons_cons.mpr ⟨hbv ▸ hav_adj, ht'_eq ▸ ht'_chain⟩
            · rw [ht'_eq]
              have hac : G.Adj a c := (List.isChain_cons_cons.mp hchain).1
              exact List.isChain_cons_cons.mpr ⟨hbc ▸ hac, ht'_eq ▸ ht'_chain⟩
        · intro x
          simp only [List.mem_cons, ht'_mem]
          tauto
        · intro a' t'' heq
          cases heq
          exact ⟨a, t', rfl, Or.inr rfl⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[], rfl, by simp, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨l, hl_len, hl_nd, hl_chain⟩ := ih (by omega)
    have hlt : l.toFinset.card < Fintype.card V := by
      rw [List.toFinset_card_of_nodup hl_nd, hl_len]
      omega
    obtain ⟨v, hv⟩ : ∃ v : V, v ∉ l := by
      by_contra hall
      push Not at hall
      have huniv : l.toFinset = Finset.univ := by
        ext x; simp [hall x]
      rw [huniv, Finset.card_univ] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨l', hl'_len, hl'_nd, hl'_chain, _, _⟩ := hinsert l hl_nd hl_chain v hv
    exact ⟨l', by omega, hl'_nd, hl'_chain⟩

lemma directed_path_embeds {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (D : Digraph W) (e : W ≃ Fin n)
    (he : ∀ u v : W, D.Adj u v → (e u).val + 1 = (e v).val)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) (hG : G.IsTournament)
    (hnV : n ≤ Fintype.card V) : Embeds D G := by
  obtain ⟨l, hl_len, hl_nd, hl_chain⟩ := exists_directed_path_list hG n hnV
  refine ⟨⟨fun w => l.get ⟨(e w).val, by omega⟩, ?_⟩, ?_⟩
  · intro u v huv
    have hstep : (e u).val + 1 = (e v).val := he u v huv
    have hpair : G.Adj l[(e u).val] l[(e u).val + 1] :=
      List.isChain_iff_getElem.mp hl_chain (e u).val (by omega)
    have h2 : l[(e u).val + 1]'(by omega) = l[(e v).val]'(by omega) := by
      congr 1
    rw [h2] at hpair
    exact hpair
  · intro u v huv
    have hidx := (List.Nodup.get_inj_iff hl_nd).mp huv
    exact e.injective (Fin.ext (Fin.mk.inj hidx))

lemma exists_outdeg_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament) (hV : Fintype.card V = 6) :
    ∃ v : V, 3 ≤ (Finset.univ.filter fun w : V => G.Adj v w).card := by
  have hsum : 2 * ∑ v : V, (Finset.univ.filter fun w : V => G.Adj v w).card = 30 := by
    have hsymm : ∑ v : V, (Finset.univ.filter fun w : V => G.Adj v w).card =
        ∑ v : V, (Finset.univ.filter fun w : V => G.Adj w v).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hpart : ∀ v : V,
        (Finset.univ.filter fun w : V => G.Adj v w).card +
        (Finset.univ.filter fun w : V => G.Adj w v).card = 5 := by
      intro v
      have hdisj : Disjoint (Finset.univ.filter fun w : V => G.Adj v w)
          (Finset.univ.filter fun w : V => G.Adj w v) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        have hvw : G.Adj v w := (Finset.mem_filter.mp h1).2
        have hwv : G.Adj w v := (Finset.mem_filter.mp h2).2
        have hne : v ≠ w := fun h => hG.1 v (h ▸ hvw)
        exact (hG.2 v w hne).mp hvw hwv
      have hunion : (Finset.univ.filter fun w : V => G.Adj v w) ∪
          (Finset.univ.filter fun w : V => G.Adj w v) = Finset.univ.erase v := by
        ext w
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase]
        constructor
        · rintro (h | h)
          · exact ⟨fun heq => hG.1 v (heq ▸ h), trivial⟩
          · exact ⟨fun heq => hG.1 v (heq ▸ h), trivial⟩
        · rintro ⟨hne, _⟩
          exact tournament_adj_or_rev hG hne.symm
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, hV]
    have htot : ∑ v : V, ((Finset.univ.filter fun w : V => G.Adj v w).card +
        (Finset.univ.filter fun w : V => G.Adj w v).card) = 30 := by
      simp [hpart, hV]
    rw [Finset.sum_add_distrib, ← hsymm] at htot
    omega
  by_contra hlt
  push Not at hlt
  have hle : ∑ v : V, (Finset.univ.filter fun w : V => G.Adj v w).card ≤ ∑ _v : V, 2 :=
    Finset.sum_le_sum fun v _ => by have := hlt v; omega
  simp [hV] at hle
  omega

lemma exists_indeg_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament) (hV : Fintype.card V = 6) :
    ∃ v : V, 3 ≤ (Finset.univ.filter fun w : V => G.Adj w v).card := by
  let Grev : Digraph V := ⟨fun u v => G.Adj v u⟩
  have hGrev : Grev.IsTournament := ⟨hG.1, fun u v hne => hG.2 v u hne.symm⟩
  exact exists_outdeg_ge_three Grev hGrev hV

lemma exists_three_distinct {α : Type*} {S : Finset α} (hS : 3 ≤ S.card) :
    ∃ a b c : α, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have h1 : 2 ≤ (S.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase a).card)
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hbS : b ∈ S := (Finset.mem_erase.mp hb).2
  have h2 : 1 ≤ ((S.erase a).erase b).card := by rw [Finset.card_erase_of_mem hb]; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase a).erase b).card)
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  have hcS : c ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
  exact ⟨a, b, c, ha, hbS, hcS, hba.symm, hca.symm, hcb.symm⟩

lemma nonstar_tree_four_is_path {W : Type} [Fintype W] [DecidableEq W]
    (D : Digraph W) (hW : Fintype.card W = 4) (hD : IsOrientedTree D)
    (hns : ¬ ∃ c : W, ∀ u v : W, D.Adj u v → u = c ∨ v = c) :
    ∃ u x y w : W,
      u ≠ x ∧ u ≠ y ∧ u ≠ w ∧ x ≠ y ∧ x ≠ w ∧ y ≠ w ∧
      (∀ z : W, z = u ∨ z = x ∨ z = y ∨ z = w) ∧
      D.Adj x y ∧
      (D.Adj u x ∨ D.Adj x u) ∧
      (D.Adj y w ∨ D.Adj w y) ∧
      (∀ a b : W, D.Adj a b →
        (a = u ∧ b = x) ∨ (a = x ∧ b = u) ∨ (a = x ∧ b = y) ∨
        (a = y ∧ b = w) ∨ (a = w ∧ b = y)) := by
  rcases hD with ⟨T, hT_tree, hO⟩
  have h_adj_or : ∀ a b : W, T.Adj a b → D.Adj a b ∨ D.Adj b a := fun a b hab => by
    by_cases h : D.Adj a b
    · exact Or.inl h
    · exact Or.inr (not_not.mp ((hO.2 a b hab).not.mp h))
  -- Every vertex has degree >= 1 in T (since T is connected and |W| = 4 >= 2)
  have hdeg_pos : ∀ v : W, 1 ≤ (T.neighborFinset v).card := by
    intro v
    obtain ⟨w, hvw⟩ : ∃ w : W, w ≠ v := by
      have : 1 < Fintype.card W := by omega
      obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp this
      by_cases h : a = v
      · exact ⟨b, h ▸ hab.symm⟩
      · exact ⟨a, h⟩
    obtain ⟨p⟩ := hT_tree.connected.preconnected v w
    cases p with
    | nil => exact False.elim (hvw rfl)
    | cons h1 _ =>
      exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset T v _).mpr h1⟩
  -- No vertex has degree >= 3 (otherwise it is adjacent to all 3 other vertices -> star!)
  have hdeg_le2 : ∀ v : W, (T.neighborFinset v).card ≤ 2 := by
    intro v
    by_contra hgt
    have hge3 : 3 ≤ (T.neighborFinset v).card := by omega
    have hsub : T.neighborFinset v ⊆ Finset.univ.erase v := by
      intro w hw
      exact Finset.mem_erase.mpr ⟨(T.ne_of_adj ((SimpleGraph.mem_neighborFinset T v w).mp hw)).symm, Finset.mem_univ w⟩
    have hcard_er : (Finset.univ.erase v).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hW]
    have heq : T.neighborFinset v = Finset.univ.erase v :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    -- Every other vertex is adjacent to v; since T is acyclic, no edges among the other 3 vertices!
    apply hns
    refine ⟨v, fun a b hab => ?_⟩
    by_contra hneither
    push Not at hneither
    rcases hneither with ⟨hav, hbv⟩
    have hTab : T.Adj a b := hO.1 a b hab
    have hTav : T.Adj v a := (SimpleGraph.mem_neighborFinset T v a).mp (heq ▸ Finset.mem_erase.mpr ⟨hav, Finset.mem_univ a⟩)
    have hTvb : T.Adj v b := (SimpleGraph.mem_neighborFinset T v b).mp (heq ▸ Finset.mem_erase.mpr ⟨hbv, Finset.mem_univ b⟩)
    -- Cycle v - a - b - v contradicts T.IsTree!
    let w3 : T.Walk v v :=
      SimpleGraph.Walk.cons hTav (SimpleGraph.Walk.cons hTab (SimpleGraph.Walk.cons hTvb.symm .nil))
    have hcyc : w3.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨⟨?_⟩, ?_, ?_⟩
      · simp only [w3, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          Sym2.eq_iff, List.nodup_nil, and_true]
        have hab' : a ≠ b := T.ne_of_adj hTab
        tauto
      · simp [w3]
      · simp only [w3, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, List.nodup_nil, and_true]
        have hab' : a ≠ b := T.ne_of_adj hTab
        tauto
    exact hT_tree.isAcyclic w3 hcyc
  -- Sum of degrees is 2 * |E| = 2 * (4 - 1) = 6
  have hsum_deg : ∑ v : W, (T.neighborFinset v).card = 6 := by
    have h1 := T.sum_degrees_eq_twice_card_edges
    have h2 : T.edgeFinset.card + 1 = Fintype.card W := hT_tree.card_edgeFinset
    have h3 : ∀ v : W, T.degree v = (T.neighborFinset v).card := fun v => rfl
    simp_rw [← h3]
    omega
  -- Therefore two vertices have degree 2 and two vertices have degree 1!
  have hex_deg2 : ∃ x y : W, x ≠ y ∧ (T.neighborFinset x).card = 2 ∧ (T.neighborFinset y).card = 2 := by
    have hcard_d2 : (Finset.univ.filter fun v : W => (T.neighborFinset v).card = 2).card = 2 := by
      have hsplit : ∑ v : W, (T.neighborFinset v).card =
          ∑ v ∈ Finset.univ.filter (fun v : W => (T.neighborFinset v).card = 2), 2 +
          ∑ v ∈ Finset.univ.filter (fun v : W => (T.neighborFinset v).card ≠ 2), 1 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : W => (T.neighborFinset v).card = 2)]
        congr 1
        · exact Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
        · exact Finset.sum_congr rfl fun v hv => by
            have hne := (Finset.mem_filter.mp hv).2
            have hp := hdeg_pos v
            have hl := hdeg_le2 v
            omega
      have hcomp : (Finset.univ.filter fun v : W => (T.neighborFinset v).card = 2).card +
          (Finset.univ.filter fun v : W => (T.neighborFinset v).card ≠ 2).card = 4 := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, hW]
      simp only [Finset.sum_const, smul_eq_mul] at hsplit
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun v : W => (T.neighborFinset v).card = 2).card)
    exact ⟨x, y, hxy, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2⟩
  rcases hex_deg2 with ⟨x0, y0, hxy0, hdx0, hdy0⟩
  -- Show T.Adj x0 y0! Otherwise both neighbors of x0 are the two other vertices u, w, and both neighbors of y0 are u, w, giving a 4-cycle!
  have hTxy0 : T.Adj x0 y0 := by
    by_contra hnot
    have hrem_card : ((Finset.univ.erase x0).erase y0).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy0.symm, Finset.mem_univ y0⟩),
        Finset.card_erase_of_mem (Finset.mem_univ x0), Finset.card_univ, hW]
    have hx_sub : T.neighborFinset x0 ⊆ (Finset.univ.erase x0).erase y0 := by
      intro z hz
      have hxz : T.Adj x0 z := (SimpleGraph.mem_neighborFinset T x0 z).mp hz
      exact Finset.mem_erase.mpr ⟨fun hzy => hnot (hzy ▸ hxz),
        Finset.mem_erase.mpr ⟨(T.ne_of_adj hxz).symm, Finset.mem_univ z⟩⟩
    have hy_sub : T.neighborFinset y0 ⊆ (Finset.univ.erase x0).erase y0 := by
      intro z hz
      have hyz : T.Adj y0 z := (SimpleGraph.mem_neighborFinset T y0 z).mp hz
      exact Finset.mem_erase.mpr ⟨(T.ne_of_adj hyz).symm,
        Finset.mem_erase.mpr ⟨fun hzx => hnot (hzx ▸ hyz.symm), Finset.mem_univ z⟩⟩
    have hx_eq : T.neighborFinset x0 = (Finset.univ.erase x0).erase y0 :=
      Finset.eq_of_subset_of_card_le hx_sub (by omega)
    have hy_eq : T.neighborFinset y0 = (Finset.univ.erase x0).erase y0 :=
      Finset.eq_of_subset_of_card_le hy_sub (by omega)
    obtain ⟨u0, hu0, w0, hw0, huw0⟩ := Finset.one_lt_card.mp (by omega : 1 < ((Finset.univ.erase x0).erase y0).card)
    have hxu : T.Adj x0 u0 := (SimpleGraph.mem_neighborFinset T x0 u0).mp (hx_eq ▸ hu0)
    have hxw : T.Adj x0 w0 := (SimpleGraph.mem_neighborFinset T x0 w0).mp (hx_eq ▸ hw0)
    have hyu : T.Adj y0 u0 := (SimpleGraph.mem_neighborFinset T y0 u0).mp (hy_eq ▸ hu0)
    have hyw : T.Adj y0 w0 := (SimpleGraph.mem_neighborFinset T y0 w0).mp (hy_eq ▸ hw0)
    let w4 : T.Walk x0 x0 :=
      SimpleGraph.Walk.cons hxu (SimpleGraph.Walk.cons hyu.symm (SimpleGraph.Walk.cons hyw (SimpleGraph.Walk.cons hxw.symm .nil)))
    have hcyc : w4.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      have hux0 : u0 ≠ x0 := (T.ne_of_adj hxu).symm
      have huy0 : u0 ≠ y0 := (T.ne_of_adj hyu).symm
      have hwx0 : w0 ≠ x0 := (T.ne_of_adj hxw).symm
      have hwy0 : w0 ≠ y0 := (T.ne_of_adj hyw).symm
      refine ⟨⟨?_⟩, ?_, ?_⟩
      · simp only [w4, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          Sym2.eq_iff, List.nodup_nil, and_true]
        tauto
      · simp [w4]
      · simp only [w4, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, List.nodup_nil, and_true]
        tauto
    exact hT_tree.isAcyclic w4 hcyc
  -- Orient x0 - y0 so that D.Adj x y
  have hxy_or : ∃ x y : W, x ≠ y ∧ D.Adj x y ∧
      (T.neighborFinset x).card = 2 ∧ (T.neighborFinset y).card = 2 := by
    rcases h_adj_or x0 y0 hTxy0 with h | h
    · exact ⟨x0, y0, hxy0, h, hdx0, hdy0⟩
    · exact ⟨y0, x0, hxy0.symm, h, hdy0, hdx0⟩
  rcases hxy_or with ⟨x, y, hxy, hDxy, hdx, hdy⟩
  have hTxy : T.Adj x y := hO.1 x y hDxy
  -- Let u be the other neighbor of x, w the other neighbor of y
  have hy_mem_x : y ∈ T.neighborFinset x := (SimpleGraph.mem_neighborFinset T x y).mpr hTxy
  have hx_mem_y : x ∈ T.neighborFinset y := (SimpleGraph.mem_neighborFinset T y x).mpr hTxy.symm
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy_mem_x, hdx]; decide : 0 < ((T.neighborFinset x).erase y).card)
  have huy : u ≠ y := (Finset.mem_erase.mp hu).1
  have hTxu : T.Adj x u := (SimpleGraph.mem_neighborFinset T x u).mp (Finset.mem_erase.mp hu).2
  have hux : u ≠ x := (T.ne_of_adj hTxu).symm
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx_mem_y, hdy]; decide : 0 < ((T.neighborFinset y).erase x).card)
  have hwx : w ≠ x := (Finset.mem_erase.mp hw).1
  have hTyw : T.Adj y w := (SimpleGraph.mem_neighborFinset T y w).mp (Finset.mem_erase.mp hw).2
  have hwy : w ≠ y := (T.ne_of_adj hTyw).symm
  have huw : u ≠ w := by
    intro heq
    subst heq
    let w3 : T.Walk x x :=
      SimpleGraph.Walk.cons hTxu (SimpleGraph.Walk.cons hTyw.symm (SimpleGraph.Walk.cons hTxy.symm .nil))
    have hcyc : w3.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨⟨?_⟩, ?_, ?_⟩
      · simp only [w3, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          Sym2.eq_iff, List.nodup_nil, and_true]
        tauto
      · simp [w3]
      · simp only [w3, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, List.nodup_nil, and_true]
        tauto
    exact hT_tree.isAcyclic w3 hcyc
  have hall : ∀ z : W, z = u ∨ z = x ∨ z = y ∨ z = w := by
    have hS : ({u, x, y, w} : Finset W).card = 4 := by
      simp [Finset.card_insert_of_notMem, hux, huy, huw, hxy, hwx.symm, hwy.symm]
    have huniv : ({u, x, y, w} : Finset W) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hS, hW])
    intro z
    have hz : z ∈ ({u, x, y, w} : Finset W) := huniv ▸ Finset.mem_univ z
    simpa using hz
  have hnx_eq : T.neighborFinset x = {u, y} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset T x z).mpr hTxu
      · exact hy_mem_x
    · rw [hdx, Finset.card_pair huy]
  have hny_eq : T.neighborFinset y = {x, w} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx_mem_y
      · exact (SimpleGraph.mem_neighborFinset T y z).mpr hTyw
    · rw [hdy, Finset.card_pair hwx.symm]
  have hnot_uw : ¬ T.Adj u w := by
    intro hTuw
    let w4 : T.Walk x x :=
      SimpleGraph.Walk.cons hTxu (SimpleGraph.Walk.cons hTuw (SimpleGraph.Walk.cons hTyw.symm (SimpleGraph.Walk.cons hTxy.symm .nil)))
    have hcyc : w4.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨⟨?_⟩, ?_, ?_⟩
      · simp only [w4, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          Sym2.eq_iff, List.nodup_nil, and_true]
        tauto
      · simp [w4]
      · simp only [w4, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, List.nodup_nil, and_true]
        tauto
    exact hT_tree.isAcyclic w4 hcyc
  refine ⟨u, x, y, w, hux, huy, huw, hxy, hwx.symm, hwy.symm, hall, hDxy,
    h_adj_or u x hTxu.symm, h_adj_or y w hTyw, ?_⟩
  intro a b hab
  have hTab : T.Adj a b := hO.1 a b hab
  have hne : a ≠ b := T.ne_of_adj hTab
  rcases hall a with ha | ha | ha | ha <;> rcases hall b with hb | hb | hb | hb
  · rw [ha, hb] at hne; exact False.elim (hne rfl)
  · exact Or.inl ⟨ha, hb⟩
  · rw [ha, hb] at hTab
    have : u ∈ T.neighborFinset y := (SimpleGraph.mem_neighborFinset T y u).mpr hTab.symm
    rw [hny_eq] at this; simp [hux, huw] at this
  · rw [ha, hb] at hTab; exact False.elim (hnot_uw hTab)
  · exact Or.inr (Or.inl ⟨ha, hb⟩)
  · rw [ha, hb] at hne; exact False.elim (hne rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))
  · rw [ha, hb] at hTab
    have : w ∈ T.neighborFinset x := (SimpleGraph.mem_neighborFinset T x w).mpr hTab
    rw [hnx_eq] at this; simp [huw.symm, hwy] at this
  · rw [ha, hb] at hTab
    have : u ∈ T.neighborFinset y := (SimpleGraph.mem_neighborFinset T y u).mpr hTab
    rw [hny_eq] at this; simp [hux, huw] at this
  · rw [ha, hb] at hab; exact False.elim ((hO.2 x y hTxy).mp hDxy hab)
  · rw [ha, hb] at hne; exact False.elim (hne rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb⟩)))
  · rw [ha, hb] at hTab; exact False.elim (hnot_uw hTab.symm)
  · rw [ha, hb] at hTab
    have : w ∈ T.neighborFinset x := (SimpleGraph.mem_neighborFinset T x w).mpr hTab.symm
    rw [hnx_eq] at this; simp [huw.symm, hwy] at this
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hb⟩)))
  · rw [ha, hb] at hne; exact False.elim (hne rfl)

lemma n_eq_four_embeds {W : Type} [Fintype W] [DecidableEq W]
    (D : Digraph W) [DecidableRel D.Adj] (hW : Fintype.card W = 4) (hD : IsOrientedTree D)
    (hns : ¬ ∃ c : W, ∀ u v : W, D.Adj u v → u = c ∨ v = c)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 6) (hG : G.IsTournament) : Embeds D G := by
  obtain ⟨u, x, y, w, hux, huy, huw, hxy, hxw, hyw, hall, hDxy, hux_or, hyw_or, hedges⟩ :=
    nonstar_tree_four_is_path D hW hD hns
  rcases hD with ⟨T, _, hO⟩
  have hnot_rev : ∀ a b : W, D.Adj a b → ¬ D.Adj b a := fun a b h =>
    (hO.2 a b (hO.1 a b h)).mp h
  have mk_embed : ∀ (vu vx vy vw : V),
      vu ≠ vx → vu ≠ vy → vu ≠ vw → vx ≠ vy → vx ≠ vw → vy ≠ vw →
      (D.Adj u x → G.Adj vu vx) → (D.Adj x u → G.Adj vx vu) →
      G.Adj vx vy →
      (D.Adj y w → G.Adj vy vw) → (D.Adj w y → G.Adj vw vy) →
      Embeds D G := by
    intro vu vx vy vw h1 h2 h3 h4 h5 h6 hux' hxu' hxy' hyw' hwy'
    let f : W → V := fun z =>
      if z = u then vu else if z = x then vx else if z = y then vy else vw
    have hfu : f u = vu := by simp [f]
    have hfx : f x = vx := by simp [f, hux.symm]
    have hfy : f y = vy := by simp [f, huy.symm, hxy.symm]
    have hfw : f w = vw := by simp [f, huw.symm, hxw.symm, hyw.symm]
    refine ⟨⟨f, ?_⟩, ?_⟩
    · intro a b hab
      rcases hedges a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [hfu, hfx] using hux' hab
      · simpa [hfx, hfu] using hxu' hab
      · simpa [hfx, hfy] using hxy'
      · simpa [hfy, hfw] using hyw' hab
      · simpa [hfw, hfy] using hwy' hab
    · intro a b hab
      rcases hall a with rfl | rfl | rfl | rfl <;> rcases hall b with rfl | rfl | rfl | rfl <;>
        simp [hfu, hfx, hfy, hfw] at hab ⊢ <;>
        first | rfl | exact False.elim (h1 hab) | exact False.elim (h2 hab) |
          exact False.elim (h3 hab) | exact False.elim (h4 hab) |
          exact False.elim (h5 hab) | exact False.elim (h6 hab) |
          exact False.elim (h1 hab.symm) | exact False.elim (h2 hab.symm) |
          exact False.elim (h3 hab.symm) | exact False.elim (h4 hab.symm) |
          exact False.elim (h5 hab.symm) | exact False.elim (h6 hab.symm)
  rcases hux_or with hDux | hDxu <;> rcases hyw_or with hDyw | hDwy
  · -- Case 1: u -> x -> y -> w (directed path!)
    obtain ⟨l, hl_len, hl_nd, hl_chain⟩ := exists_directed_path_list hG 4 (by omega)
    let v0 := l.get ⟨0, by omega⟩
    let v1 := l.get ⟨1, by omega⟩
    let v2 := l.get ⟨2, by omega⟩
    let v3 := l.get ⟨3, by omega⟩
    have hne : ∀ i j : Fin 4, i ≠ j → l.get ⟨i.val, by omega⟩ ≠ l.get ⟨j.val, by omega⟩ := by
      intro i j hij h
      have hidx := (List.Nodup.get_inj_iff hl_nd).mp h
      exact hij (Fin.ext (Fin.mk.inj hidx))
    have ha01 : G.Adj v0 v1 := List.isChain_iff_getElem.mp hl_chain 0 (by omega)
    have ha12 : G.Adj v1 v2 := List.isChain_iff_getElem.mp hl_chain 1 (by omega)
    have ha23 : G.Adj v2 v3 := List.isChain_iff_getElem.mp hl_chain 2 (by omega)
    exact mk_embed v0 v1 v2 v3
      (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 0 3 (by decide))
      (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide))
      (fun _ => ha01) (fun h => False.elim (hnot_rev u x hDux h)) ha12
      (fun _ => ha23) (fun h => False.elim (hnot_rev y w hDyw h))
  · -- Case 2: u -> x -> y <- w (pick v_y with in-degree >= 3)
    obtain ⟨vy, hvy⟩ := exists_indeg_ge_three G hG hV
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := exists_three_distinct hvy
    have hay : G.Adj a vy := (Finset.mem_filter.mp ha).2
    have hby : G.Adj b vy := (Finset.mem_filter.mp hb).2
    have hcy : G.Adj c vy := (Finset.mem_filter.mp hc).2
    have havy : a ≠ vy := fun h => hG.1 vy (h ▸ hay)
    have hbvy : b ≠ vy := fun h => hG.1 vy (h ▸ hby)
    have hcvy : c ≠ vy := fun h => hG.1 vy (h ▸ hcy)
    rcases tournament_adj_or_rev hG hab with hG_ab | hG_ba
    · exact mk_embed a b vy c hab havy hac hbvy hbc hcvy.symm
        (fun _ => hG_ab) (fun h => False.elim (hnot_rev u x hDux h)) hby
        (fun h => False.elim (hnot_rev w y hDwy h)) (fun _ => hcy)
    · exact mk_embed b a vy c hab.symm hbvy hbc havy hac hcvy.symm
        (fun _ => hG_ba) (fun h => False.elim (hnot_rev u x hDux h)) hay
        (fun h => False.elim (hnot_rev w y hDwy h)) (fun _ => hcy)
  · -- Case 3: u <- x -> y -> w (pick v_x with out-degree >= 3)
    obtain ⟨vx, hvx⟩ := exists_outdeg_ge_three G hG hV
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := exists_three_distinct hvx
    have hxa : G.Adj vx a := (Finset.mem_filter.mp ha).2
    have hxb : G.Adj vx b := (Finset.mem_filter.mp hb).2
    have hxc : G.Adj vx c := (Finset.mem_filter.mp hc).2
    have hvxa : vx ≠ a := fun h => hG.1 vx (h ▸ hxa)
    have hvxb : vx ≠ b := fun h => hG.1 vx (h ▸ hxb)
    have hvxc : vx ≠ c := fun h => hG.1 vx (h ▸ hxc)
    rcases tournament_adj_or_rev hG hab with hG_ab | hG_ba
    · exact mk_embed c vx a b hvxc.symm hac.symm hbc.symm hvxa hvxb hab
        (fun h => False.elim (hnot_rev x u hDxu h)) (fun _ => hxc) hxa
        (fun _ => hG_ab) (fun h => False.elim (hnot_rev y w hDyw h))
    · exact mk_embed c vx b a hvxc.symm hbc.symm hac.symm hvxb hvxa hab.symm
        (fun h => False.elim (hnot_rev x u hDxu h)) (fun _ => hxc) hxb
        (fun _ => hG_ba) (fun h => False.elim (hnot_rev y w hDyw h))
  · -- Case 4: u <- x -> y <- w (pick v_x with out-degree >= 3)
    obtain ⟨vx, hvx⟩ := exists_outdeg_ge_three G hG hV
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := exists_three_distinct hvx
    have hxa : G.Adj vx a := (Finset.mem_filter.mp ha).2
    have hxb : G.Adj vx b := (Finset.mem_filter.mp hb).2
    have hxc : G.Adj vx c := (Finset.mem_filter.mp hc).2
    have hvxa : vx ≠ a := fun h => hG.1 vx (h ▸ hxa)
    have hvxb : vx ≠ b := fun h => hG.1 vx (h ▸ hxb)
    have hvxc : vx ≠ c := fun h => hG.1 vx (h ▸ hxc)
    rcases tournament_adj_or_rev hG hab with hG_ab | hG_ba
    · exact mk_embed c vx b a hvxc.symm hbc.symm hac.symm hvxb hvxa hab.symm
        (fun h => False.elim (hnot_rev x u hDxu h)) (fun _ => hxc) hxb
        (fun h => False.elim (hnot_rev w y hDwy h)) (fun _ => hG_ab)
    · exact mk_embed c vx a b hvxc.symm hac.symm hbc.symm hvxa hvxb hab
        (fun h => False.elim (hnot_rev x u hDxu h)) (fun _ => hxc) hxa
        (fun h => False.elim (hnot_rev w y hDwy h)) (fun _ => hG_ba)

theorem main : H1 → H2 → OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H1_R1.H1 := by
  intro h1 h2 n hn4 hn9 ih W _ _ D _ hW hD hns V _ _ G _ hV hG hsc
  by_cases hn4' : n = 4
  · subst hn4'
    exact n_eq_four_embeds D hW hD hns G hV hG
  · by_cases hdp : ∃ e : W ≃ Fin n, ∀ u v : W, D.Adj u v → (e u).val + 1 = (e v).val
    · rcases hdp with ⟨e, he⟩
      exact directed_path_embeds D e he G hG (by omega)
    · by_cases hn6 : n ≤ 6
      · exact h1 n (by omega) hn6 ih D hW hD hns hdp G hV hG hsc
      · exact h2 n (by omega) hn9 ih D hW hD hns hdp G hV hG hsc

end OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H1_R1_H1_R1
