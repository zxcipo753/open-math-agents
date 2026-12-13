import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1

/-!
Choose a smallest induced set whose sum of local independence numbers exceeds
the target. Deletion of a vertex costs its own contribution and at most one
for each incident edge outside triangles. Indeed, in a square-free graph a
triangle supplies a replacement in the other endpoint's independent set.

A second restriction comes from packing ordered pairs. The pairs in the
chosen independent neighborhoods have unique middle vertices and avoid
all edges. This gives a quadratic lower bound on the size of the set.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R3

open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1
open scoped Classical

variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

omit [DecidableEq V] in
private lemma common (h : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) {x y u v : V} (hne : x ≠ y)
    (a : G.Adj x u) (b : G.Adj y u) (c : G.Adj x v) (d : G.Adj y v) : u = v := by
  by_contra huv
  exact h ⟨x, u, y, v, a.ne, hne, c.ne, b.ne.symm, huv, d.ne, a, b.symm, d, c.symm⟩

omit [DecidableEq V] in
private lemma best (S : Finset V) (x : V) :
    ∃ A, ((A ⊆ S ∧ (∀ y ∈ A, G.Adj x y) ∧ G.IsIndepSet (A : Set V)) ∧
      ∀ D : Finset V, (D ⊆ S ∧ (∀ y ∈ D, G.Adj x y) ∧ G.IsIndepSet (D : Set V)) → D.card ≤ A.card) := by
  let F := S.powerset.filter (fun A : Finset V => (A ⊆ S ∧ (∀ y ∈ A, G.Adj x y) ∧ G.IsIndepSet (A : Set V)))
  have h : ∅ ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), empty_subset _, by simp, ?_⟩
    intro a ha
    simp at ha
  obtain ⟨A, ha, hm⟩ := exists_max_image F Finset.card ⟨∅, h⟩
  exact ⟨A, (mem_filter.mp ha).2, fun B hb =>
    hm B (mem_filter.mpr ⟨mem_powerset.mpr hb.1, hb⟩)⟩

omit [DecidableEq V] in
private lemma bare_le {S : Finset V} {v : V} {A : Finset V}
    (ha : ((A ⊆ S ∧ (∀ y ∈ A, G.Adj v y) ∧ G.IsIndepSet (A : Set V)) ∧
      ∀ D : Finset V, (D ⊆ S ∧ (∀ y ∈ D, G.Adj v y) ∧ G.IsIndepSet (D : Set V)) → D.card ≤ A.card)) :
    ((S.filter fun u => G.Adj v u ∧ ¬ ∃ z ∈ S, G.Adj v z ∧ G.Adj u z)).card ≤ A.card := by
  apply ha.2
  refine ⟨filter_subset _ _, fun x hx => (mem_filter.mp hx).2.1, ?_⟩
  intro x hx y hy _ hxy
  exact (mem_filter.mp hx).2.2 ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hy).2.1, hxy⟩

private lemma deletion (h : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) {S : Finset V} {v x : V} {A B : Finset V}
    (hxs : x ∈ S) (ha : (A ⊆ S ∧ (∀ y ∈ A, G.Adj x y) ∧ G.IsIndepSet (A : Set V)))
    (hb : ((B ⊆ (S.erase v) ∧ (∀ y ∈ B, G.Adj x y) ∧ G.IsIndepSet (B : Set V)) ∧
      ∀ D : Finset V, (D ⊆ (S.erase v) ∧ (∀ y ∈ D, G.Adj x y) ∧ G.IsIndepSet (D : Set V)) →
        D.card ≤ B.card)) :
    A.card ≤ B.card +
      if x ∈ (S.filter fun u => G.Adj v u ∧ ¬ ∃ z ∈ S, G.Adj v z ∧ G.Adj u z) then 1 else 0 := by
  have he : ((A.erase v) ⊆ (S.erase v) ∧ (∀ y ∈ (A.erase v), G.Adj x y) ∧
      G.IsIndepSet ((A.erase v) : Set V)) := by
    refine ⟨erase_subset_erase v ha.1, fun y hy => ha.2.1 y (mem_of_mem_erase hy), ?_⟩
    intro y hy z hz
    exact ha.2.2 (mem_of_mem_erase hy) (mem_of_mem_erase hz)
  by_cases hv : v ∈ A
  · have hvx := (ha.2.1 v hv).symm
    have hc := card_erase_add_one hv
    by_cases ht : ∃ z ∈ S, G.Adj v z ∧ G.Adj x z
    · obtain ⟨z, hz, hvz, hxz⟩ := ht
      have hzA : z ∉ A := fun hza => ha.2.2 hv hza hvz.ne hvz
      have hf : ∀ y ∈ A.erase v, ¬ G.Adj z y := by
        intro y hy hzy
        exact (mem_erase.mp hy).1
          (common G h hxz.ne (ha.2.1 y (mem_of_mem_erase hy)) hzy hvx.symm hvz.symm)
      have hi : ((insert z (A.erase v)) ⊆ (S.erase v) ∧
          (∀ y ∈ (insert z (A.erase v)), G.Adj x y) ∧ G.IsIndepSet ((insert z (A.erase v) : Finset V) : Set V)) := by
        refine ⟨insert_subset (mem_erase.mpr ⟨hvz.ne.symm, hz⟩) he.1, ?_, ?_⟩
        · intro y hy
          rcases mem_insert.mp hy with rfl | hy
          · exact hxz
          · exact he.2.1 y hy
        · intro a ha' b hb' hab
          rcases mem_insert.mp ha' with rfl | ha₀ <;> rcases mem_insert.mp hb' with rfl | hb₀
          · exact (hab rfl).elim
          · exact hf b hb₀
          · exact fun e => hf a ha₀ e.symm
          · exact he.2.2 ha₀ hb₀ hab
      have hle := hb.2 _ hi
      rw [card_insert_of_notMem (fun hz' => hzA (mem_of_mem_erase hz'))] at hle
      omega
    · rw [if_pos (show x ∈ (S.filter fun u => G.Adj v u ∧ ¬ ∃ z ∈ S, G.Adj v z ∧ G.Adj u z) from
        mem_filter.mpr ⟨hxs, hvx, ht⟩)]
      have := hb.2 _ he
      omega
  · rw [erase_eq_of_notMem hv] at he
    exact (hb.2 _ he).trans (Nat.le_add_right _ _)

/-- Count both ordered two-edge paths through independent neighbors and
oriented edges. The former have nonadjacent endpoints. -/
private lemma packing (h : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) {S : Finset V} {I : V → Finset V}
    (hi : ∀ x ∈ S, ((I x) ⊆ S ∧ (∀ y ∈ (I x), G.Adj x y) ∧ G.IsIndepSet ((I x) : Set V))) :
    (∑ x ∈ S, (I x).card ^ 2) ≤ S.card * S.card - S.card := by
  let F := fun x => (I x).offDiag ∪ ({x} ×ˢ I x)
  have edge (x : V) (hx : x ∈ S) (p : V × V) (hp : p ∈ ({x} ×ˢ I x)) :
      p.1 = x ∧ G.Adj p.1 p.2 := by
    obtain ⟨a, b⟩ := mem_product.mp hp
    have e := mem_singleton.mp a
    exact ⟨e, e.symm ▸ (hi x hx).2.1 _ b⟩
  have nonedge (x : V) (hx : x ∈ S) (p : V × V) (hp : p ∈ (I x).offDiag) :
      ¬ G.Adj p.1 p.2 := by
    obtain ⟨a,b,c⟩ := mem_offDiag.mp hp
    exact (hi x hx).2.2 a b c
  have hd : (S : Set V).PairwiseDisjoint F := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro p hp hq
    rcases mem_union.mp hp with a | a <;> rcases mem_union.mp hq with b | b
    · obtain ⟨u,v,w⟩ := mem_offDiag.mp a
      obtain ⟨r,s,_⟩ := mem_offDiag.mp b
      exact hxy (common G h w ((hi x hx).2.1 _ u).symm ((hi x hx).2.1 _ v).symm
        ((hi y hy).2.1 _ r).symm ((hi y hy).2.1 _ s).symm)
    · exact nonedge x hx p a (edge y hy p b).2
    · exact nonedge y hy p b (edge x hx p a).2
    · exact hxy ((edge x hx p a).1.symm.trans (edge y hy p b).1)
  have sub : S.biUnion F ⊆ S.offDiag := by
    intro p hp
    obtain ⟨x,hx,hp⟩ := mem_biUnion.mp hp
    apply mem_offDiag.mpr
    rcases mem_union.mp hp with a | a
    · obtain ⟨u,v,w⟩ := mem_offDiag.mp a
      exact ⟨(hi x hx).1 u, (hi x hx).1 v, w⟩
    · obtain ⟨e,f⟩ := edge x hx p a
      exact ⟨e.symm ▸ hx, (hi x hx).1 (mem_product.mp a).2, f.ne⟩
  have hc := card_le_card sub
  rw [card_biUnion hd, offDiag_card] at hc
  refine le_trans (sum_le_sum ?_) hc
  intro x hx
  have dj : Disjoint (I x).offDiag ({x} ×ˢ I x) :=
    Finset.disjoint_left.mpr fun p a b => nonedge x hx p a (edge x hx p b).2
  dsimp [F]
  rw [card_union_of_disjoint dj, offDiag_card, card_product, card_singleton, one_mul, sq]
  omega

omit [DecidableEq V] in
private lemma order_bound {k : ℕ} (hk : 0 < k) {S : Finset V} {I : V → Finset V}
    (hm : k * S.card < ∑ x ∈ S, (I x).card)
    (hp : (∑ x ∈ S, (I x).card ^ 2) ≤ S.card * S.card - S.card) :
    k ^ 2 + 2 ≤ S.card := by
  have hn : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (by
    intro he
    simp [he] at hm))
  have hr : ∑ x ∈ S, 2 * k * (I x).card ≤
      ∑ x ∈ S, ((I x).card ^ 2 + k ^ 2) :=
    sum_le_sum fun x _ => by nlinarith [sq_nonneg ((I x).card - (k : ℤ))]
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at hr
  have ht : S.card ≤ S.card * S.card := Nat.le_mul_of_pos_left _ hn
  have hb := Nat.mul_lt_mul_of_pos_left hm (show 0 < 2 * k by omega)
  have he := Nat.sub_add_cancel ht
  by_contra! hl
  have hl' : S.card ≤ k ^ 2 + 1 := by omega
  nlinarith [Nat.mul_le_mul_left S.card hl']

/- A set of minimum order violating the target bound is sparse on
every proper subset, even when the independent sets are chosen anew. -/
private lemma local_bound (h : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) {k : ℕ} {S : Finset V} {I : V → Finset V}
    (hs : ∀ T ⊂ S, (∀ J : V → Finset V, (∀ y ∈ T, J y ⊆ T ∧
      (∀ z ∈ J y, G.Adj y z) ∧ G.IsIndepSet (J y : Set V)) →
      (∑ y ∈ T, (J y).card) ≤ k * T.card))
    (hi : ∀ x ∈ S, (((I x) ⊆ S ∧ (∀ y ∈ (I x), G.Adj x y) ∧ G.IsIndepSet ((I x) : Set V)) ∧
      ∀ D : Finset V, (D ⊆ S ∧ (∀ y ∈ D, G.Adj x y) ∧ G.IsIndepSet (D : Set V)) →
        D.card ≤ (I x).card))
    (hm : k * S.card < ∑ x ∈ S, (I x).card) {v : V} (hv : v ∈ S) :
    k < (I v).card + ((S.filter fun u => G.Adj v u ∧ ¬ ∃ z ∈ S, G.Adj v z ∧ G.Adj u z)).card := by
  choose J hj using best G (S.erase v)
  have hsmall := hs _ (erase_ssubset hv) J (fun x _ => (hj x).1)
  let B := S.filter fun u => G.Adj v u ∧ ¬ ∃ z ∈ S, G.Adj v z ∧ G.Adj u z
  have hsum : ∑ x ∈ S.erase v, (I x).card ≤
      ∑ x ∈ S.erase v, ((J x).card + if x ∈ B then 1 else 0) := by
    apply sum_le_sum
    intro x hx
    have hx' := mem_of_mem_erase hx
    exact deletion G h hx' (hi x hx').1 (hj x)
  rw [sum_add_distrib, ← card_filter] at hsum
  have hf : ((S.erase v).filter fun x => x ∈ B) ⊆ B :=
    fun _ hx => (mem_filter.mp hx).2
  have hle := card_le_card hf
  rw [← sum_erase_add S (fun x => (I x).card) hv] at hm
  have he : k * (S.erase v).card + k = k * S.card := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, card_erase_add_one hv]
  change k < (I v).card + B.card
  omega

/-- This extraction works at any positive threshold, independently of
the radius and without a connectivity condition. -/
theorem extract (h : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) {k : ℕ} (hk : 0 < k) {U : Finset V}
    (hu : ¬ (∀ J : V → Finset V, (∀ y ∈ U, J y ⊆ U ∧
      (∀ z ∈ J y, G.Adj y z) ∧ G.IsIndepSet (J y : Set V)) →
      (∑ y ∈ U, (J y).card) ≤ k * U.card)) :
    ∃ (S : Finset V) (I : V → Finset V), S ⊆ U ∧ k ^ 2 + 2 ≤ S.card ∧
      (∀ T ⊂ S, (∀ J : V → Finset V, (∀ y ∈ T, J y ⊆ T ∧
      (∀ z ∈ J y, G.Adj y z) ∧ G.IsIndepSet (J y : Set V)) →
      (∑ y ∈ T, (J y).card) ≤ k * T.card)) ∧
      (∀ x ∈ S, (((I x) ⊆ S ∧ (∀ y ∈ (I x), G.Adj x y) ∧ G.IsIndepSet ((I x) : Set V)) ∧
      ∀ D : Finset V, (D ⊆ S ∧ (∀ y ∈ D, G.Adj x y) ∧ G.IsIndepSet (D : Set V)) →
        D.card ≤ (I x).card)) ∧
      k * S.card < (∑ x ∈ S, (I x).card) ∧
      (∀ x ∈ S, k < (I x).card + ((S.filter fun u => G.Adj x u ∧ ¬ ∃ z ∈ S, G.Adj x z ∧ G.Adj u z)).card ∧
        k < 2 * (I x).card) ∧
      (∑ x ∈ S, (I x).card ^ 2) ≤ S.card * S.card - S.card := by
  let F := U.powerset.filter fun T => ¬ (∀ J : V → Finset V, (∀ y ∈ T, J y ⊆ T ∧
      (∀ z ∈ J y, G.Adj y z) ∧ G.IsIndepSet (J y : Set V)) →
      (∑ y ∈ T, (J y).card) ≤ k * T.card)
  have hf : U ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hu⟩
  obtain ⟨S, hs, hmin⟩ := exists_min_image F Finset.card ⟨U, hf⟩
  obtain ⟨hsub, hn⟩ := mem_filter.mp hs
  have hsu := mem_powerset.mp hsub
  have ht : ∀ T ⊂ S, (∀ J : V → Finset V, (∀ y ∈ T, J y ⊆ T ∧
      (∀ z ∈ J y, G.Adj y z) ∧ G.IsIndepSet (J y : Set V)) →
      (∑ y ∈ T, (J y).card) ≤ k * T.card) := by
    intro T hts
    by_contra hbad
    exact (card_lt_card hts).not_ge (hmin T
      (mem_filter.mpr ⟨mem_powerset.mpr (hts.1.trans hsu), hbad⟩))
  choose I hi using best G S
  have hm : k * S.card < ∑ x ∈ S, (I x).card := by
    by_contra! hle
    exact hn fun J hj => (sum_le_sum fun x hx => (hi x).2 _ (hj x hx)).trans hle
  have hp := packing G h (S := S) (I := I) (fun x _ => (hi x).1)
  refine ⟨S, I, hsu, order_bound hk hm hp, ht, fun x _ => hi x, hm, ?_, hp⟩
  intro x hx
  have hl := local_bound G h ht (fun y _ => hi y) hm hx
  have := bare_le G (hi x)
  exact ⟨hl, by omega⟩

variable [Fintype V]

private lemma positive_gap [Nontrivial V] (hc : G.Connected) :
    G.radius.toNat < G.path := by
  obtain ⟨u⟩ := hc.nonempty
  obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite u
  have hr : G.radius.toNat ≤ G.dist u v := by
    have h : G.radius ≤ G.edist u v := hv.symm ▸ G.radius_le_eccent
    exact ENat.toNat_le_toNat h (edist_ne_top_iff_reachable.mpr (hc.preconnected u v))
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist u v
  have hd (i : ℕ) (hi : i ≤ p.length) : G.dist u (p.getVert i) = i := by
    have h₁ := dist_le (p.take i)
    have h₂ := dist_le (p.drop i)
    rw [Walk.take_length] at h₁
    rw [Walk.drop_length] at h₂
    have := hc.dist_triangle (u := u) (v := p.getVert i) (w := v)
    omega
  have hi : G.isInducedPath p.support := by
    constructor
    · rw [List.nodup_iff_injective_get]
      intro i j hij
      rw [List.get_eq_getElem, List.get_eq_getElem, Walk.support_getElem_eq_getVert,
        Walk.support_getElem_eq_getVert] at hij
      have hs := p.length_support
      apply Fin.ext
      exact (hd i (by omega)).symm.trans ((congrArg (G.dist u) hij).trans (hd j (by omega)))
    · intro i j
      have hs := p.length_support
      rw [List.get_eq_getElem, List.get_eq_getElem, Walk.support_getElem_eq_getVert,
        Walk.support_getElem_eq_getVert]
      constructor
      · intro a
        have h₁ := hc.dist_triangle (u := u) (v := p.getVert i) (w := p.getVert j)
        have h₂ := hc.dist_triangle (u := u) (v := p.getVert j) (w := p.getVert i)
        rw [hd i (by omega), hd j (by omega), dist_eq_one_iff_adj.mpr a] at h₁
        rw [hd i (by omega), hd j (by omega), dist_eq_one_iff_adj.mpr a.symm] at h₂
        have ne : i.val ≠ j.val := fun e => a.ne (congrArg p.getVert e)
        omega
      · rintro (e | e)
        · rw [← e]; exact p.adj_getVert_succ (by omega)
        · rw [← e]; exact (p.adj_getVert_succ (by omega)).symm
  have hl := length_le_path_of_isInducedPath G p.support hi
  rw [Walk.length_support] at hl
  omega

private lemma average_bound [Nonempty V] {k : ℕ} (hs : (∀ J : V → Finset V, (∀ y ∈ univ, J y ⊆ univ ∧
      (∀ z ∈ J y, G.Adj y z) ∧ G.IsIndepSet (J y : Set V)) →
      (∑ y ∈ univ, (J y).card) ≤ k * (univ : Finset V).card)) :
    G.l ≤ (k : ℝ) := by
  choose I hi using exists_indepNeighbors G
  have ht := hs I fun x _ => ⟨subset_univ _, (hi x).1, (hi x).2.1⟩
  simp_rw [fun x => (hi x).2.2, card_univ] at ht
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold SimpleGraph.l averageIndepNeighbors indepNeighbors
  rw [div_le_iff₀ hn]
  exact_mod_cast ht

omit [Fintype V] [DecidableEq V] in
private lemma full_neighbors {S T : Finset V}
    (ht : ¬ (∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x)) (hs : T ⊆ S)
    {x : V} (hx : x ∈ T) : ((T.filter (G.Adj x)) ⊆ T ∧ (∀ y ∈ (T.filter (G.Adj x)), G.Adj x y) ∧
      G.IsIndepSet ((T.filter (G.Adj x)) : Set V)) := by
  refine ⟨filter_subset _ _, fun _ hy => (mem_filter.mp hy).2, ?_⟩
  intro y hy z hz _ e
  exact ht ⟨x, hs hx, y, hs (mem_filter.mp hy).1, z, hs (mem_filter.mp hz).1,
    (mem_filter.mp hy).2, e, (mem_filter.mp hz).2.symm⟩

/-- The triangle-free induced set has a degree sum above the threshold,
but every proper subset has degree sum at most the threshold. -/
def H1 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (F : SimpleGraph α),
    F.Connected → (¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      F.Adj a b ∧ F.Adj b c ∧ F.Adj c d ∧ F.Adj d a) →
    let k := F.path - F.radius.toNat
    let d := fun (T : Finset α) (x : α) => (T.filter (F.Adj x)).card
    ∀ S : Finset α, (¬ ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, F.Adj x y ∧ F.Adj y z ∧ F.Adj z x) →
      k ^ 2 + 2 ≤ S.card →
      (∀ T ⊂ S, (∑ x ∈ T, d T x) ≤ k * T.card) →
      (∀ x ∈ S, k < 2 * d S x) →
      k * S.card < (∑ x ∈ S, d S x) →
      (∑ x ∈ S, d S x ^ 2) ≤ S.card * S.card - S.card →
      (F.radius.toNat : ℝ) + F.l ≤ (F.path : ℝ)

/-- When there is a triangle in the induced set, only neighbors on
edges outside triangles count towards the second term in the local bound. -/
def H2 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (F : SimpleGraph α),
    F.Connected → (¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      F.Adj a b ∧ F.Adj b c ∧ F.Adj c d ∧ F.Adj d a) →
    let k := F.path - F.radius.toNat
    let good := fun (T : Finset α) (x : α) (A : Finset α) =>
      A ⊆ T ∧ (∀ y ∈ A, F.Adj x y) ∧ F.IsIndepSet (A : Set α)
    ∀ (S : Finset α) (I : α → Finset α),
      let b := fun x => S.filter fun y =>
        F.Adj x y ∧ ¬ ∃ z ∈ S, F.Adj x z ∧ F.Adj y z
      (∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, F.Adj x y ∧ F.Adj y z ∧ F.Adj z x) →
      k ^ 2 + 2 ≤ S.card →
      (∀ T ⊂ S, ∀ J : α → Finset α, (∀ x ∈ T, good T x (J x)) →
        (∑ x ∈ T, (J x).card) ≤ k * T.card) →
      (∀ x ∈ S, good S x (I x) ∧ ∀ A, good S x A → A.card ≤ (I x).card) →
      k * S.card < (∑ x ∈ S, (I x).card) →
      (∀ x ∈ S, k < (I x).card + (b x).card ∧ k < 2 * (I x).card) →
      (∑ x ∈ S, (I x).card ^ 2) ≤ S.card * S.card - S.card →
      (F.radius.toNat : ℝ) + F.l ≤ (F.path : ℝ)

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1.H1 := by
  intro h₁ h₂ α _ _ _ F hc h
  let k := F.path - F.radius.toNat
  have hg := positive_gap F hc
  have hk : 0 < k := Nat.sub_pos_of_lt hg
  by_cases hs : (∀ J : α → Finset α, (∀ y ∈ univ, J y ⊆ univ ∧
      (∀ z ∈ J y, F.Adj y z) ∧ F.IsIndepSet (J y : Set α)) →
      (∑ y ∈ univ, (J y).card) ≤ k * (univ : Finset α).card)
  · have hl := average_bound F hs
    dsimp only [k] at hl
    rw [Nat.cast_sub hg.le] at hl
    linarith
  obtain ⟨S,I,_,hn,ht,hi,hm,hl,hp⟩ := extract F h hk hs
  by_cases htri : (∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, F.Adj x y ∧ F.Adj y z ∧ F.Adj z x)
  · exact h₂ F hc h S I htri hn ht hi hm hl hp
  have he (x : α) (hx : x ∈ S) : (S.filter (F.Adj x)).card = (I x).card := by
    refine le_antisymm ((hi x hx).2 _ (full_neighbors F htri (Subset.refl _) hx)) ?_
    exact card_le_card fun y hy => mem_filter.mpr
      ⟨(hi x hx).1.1 hy, (hi x hx).1.2.1 y hy⟩
  refine h₁ F hc h S htri hn ?_ ?_ ?_ ?_
  · intro T hts
    exact ht T hts (fun x => T.filter (F.Adj x))
      (fun _ hx => full_neighbors F htri hts.1 hx)
  · intro x hx
    change k < 2 * (S.filter (F.Adj x)).card
    rw [he x hx]
    exact (hl x hx).2
  · rw [sum_congr rfl he]
    exact hm
  · exact (sum_congr rfl (fun x hx => congrArg (fun a : ℕ => a ^ 2) (he x hx))).le.trans hp

end OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R3
