import OMAReductions.R_vizing_independence_critical_graphs_R1

/-!
Delete an edge xy and then forget the colors on the whole star at x.
Each neighbor now has a list of available colors. A fan rooted at y
forces a very special obstruction in these lists. On a minimal closed
fan, each color in the union occurs exactly twice, and every proper
subfamily satisfies the marriage inequalities. Thus the colors act as
the edges of a tree on the rows.

The two inputs concern respectively the elementary fan lemma and
finding one deletion coloring avoiding such a tree. The latter only
needs to be tested on independent sets with a one-vertex neighborhood
deficit and no smaller deficient subset.
-/

namespace OMA.R_vizing_independence_critical_graphs_R1_H2_R2

open Classical Finset OMA.S_vizing_independence_critical_graphs

variable {n : ℕ}

private def ProperOff (G : SimpleGraph (Fin n)) (x y : Fin n)
    (c : Sym2 (Fin n) → Fin G.maxDegree) : Prop :=
  ∀ u v w, G.Adj u v → G.Adj u w → s(u,v) ≠ s(x,y) → s(u,w) ≠ s(x,y) →
    c s(u,v) = c s(u,w) → v = w

open Classical in
private noncomputable def available (G : SimpleGraph (Fin n)) (x : Fin n)
    (c : Sym2 (Fin n) → Fin G.maxDegree) (v : Fin n) : Finset (Fin G.maxDegree) :=
  univ.filter fun a => ∀ w, G.Adj v w → w ≠ x → c s(v,w) ≠ a

/-- No proper part containing the root is closed under following a
missing color to its holder. -/
private def Rooted {V C : Type} (y : V) (p : V → C) (L : V → Finset C) (U : Finset V) : Prop :=
  y ∈ U ∧ ∀ W ⊂ U, y ∈ W → ∃ v ∈ W, ∃ z ∈ U, z ∉ W ∧ p z ∈ L v

/-- Elementarity of the fan. Colors still missing at its rows occur on
the punctured star and cannot be missing at two distinct rows. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ IsEdgeColorable G G.maxDegree →
    ∀ x y, G.Adj x y → ∀ c, ProperOff G x y c →
    let N := (G.neighborFinset x).erase y
    let p := fun z => c s(x,z)
    let L := available G x c
    ∀ U ⊆ G.neighborFinset x, Rooted y p L U →
      ∀ a, ∀ v ∈ U, a ∈ L v → (v = y ∨ p v ≠ a) →
        (∃ z ∈ N, p z = a) ∧
        ∀ w ∈ U, a ∈ L w → (w = y ∨ p w ≠ a) → w = v

private def ListTree {V C : Type} [DecidableEq C] (L : V → Finset C) (U : Finset V) : Prop :=
  (U.biUnion L).card + 1 = U.card ∧
  (∀ W ⊂ U, W.card ≤ (W.biUnion L).card) ∧
  ∀ a ∈ U.biUnion L, (U.filter fun v => a ∈ L v).card = 2

/-- Find a puncture where the row of the deleted edge belongs to no
tree of available colors. No extension of the coloring is requested. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    (∀ e ∈ G.edgeSet, IsEdgeColorable (G.deleteEdges {e}) G.maxDegree) →
    7 ≤ G.maxDegree → G.maxDegree + 1 ≤ n → (∀ v, 2 ≤ G.degree v) →
    G.edgeFinset.card ≤ G.maxDegree * (n / 2) →
    ∀ X : Finset (Fin n), (∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) →
    (X.biUnion (fun v => G.neighborFinset v)).card + 1 = X.card →
    (∀ Z ⊂ X, Z.card ≤ (Z.biUnion (fun v => G.neighborFinset v)).card) →
    ∃ x ∈ X, ∃ y, G.Adj x y ∧ ∃ c, ProperOff G x y c ∧
      ∀ U ⊆ G.neighborFinset x, y ∈ U → ¬ ListTree (available G x c) U

section
variable {V C : Type} [DecidableEq V] [DecidableEq C]

private theorem tight (S : Finset V) (L : V → Finset C)
    (h : (S.biUnion L).card < S.card) :
    ∃ X ⊆ S, (X.biUnion L).card + 1 = X.card ∧
      ∀ Z ⊂ X, Z.card ≤ (Z.biUnion L).card := by
  let F := S.powerset.filter fun X => (X.biUnion L).card < X.card
  obtain ⟨X, hx, hm⟩ := F.exists_min_image Finset.card
    ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl), h⟩⟩
  obtain ⟨hs, hd⟩ := mem_filter.mp hx
  have xs := mem_powerset.mp hs
  have good (Z : Finset V) (hz : Z ⊂ X) : Z.card ≤ (Z.biUnion L).card := by
    by_contra! bad
    exact (card_lt_card hz).not_ge (hm Z (mem_filter.mpr
      ⟨mem_powerset.mpr (hz.1.trans xs), bad⟩))
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.zero_lt_of_lt hd)
  have le := (good _ (erase_ssubset hv)).trans
    (card_le_card (biUnion_subset_biUnion_of_subset_left L (erase_subset v X)))
  rw [card_erase_of_mem hv] at le
  exact ⟨X, xs, by omega, good⟩

private theorem closeFan (S : Finset V) (y : V) (hy : y ∈ S)
    (p : V → C) (L : V → Finset C) :
    ∃ U ⊆ S, Rooted y p L U ∧
      ∀ v ∈ U, ∀ z ∈ S, p z ∈ L v → z ∈ U := by
  classical
  let F := S.powerset.filter fun U =>
    y ∈ U ∧ ∀ v ∈ U, ∀ z ∈ S, p z ∈ L v → z ∈ U
  obtain ⟨U,hu,hm⟩ := F.exists_min_image Finset.card ⟨S, mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.rfl), hy, fun _ _ _ hz _ => hz⟩⟩
  obtain ⟨hs, hroot, closed⟩ := mem_filter.mp hu
  have us := mem_powerset.mp hs
  refine ⟨U, us, ⟨hroot, ?_⟩, closed⟩
  intro W hw hyw
  by_contra bad
  apply (card_lt_card hw).not_ge
  apply hm
  refine mem_filter.mpr ⟨mem_powerset.mpr (hw.1.trans us), hyw, ?_⟩
  intro v hv z hz ha
  by_contra hn
  exact bad ⟨v,hv,z,closed v (hw.1 hv) z hz ha,hn,ha⟩

private theorem fanTree (S : Finset V) (y : V) (hy : y ∈ S)
    (p : V → C) (L : V → Finset C)
    (inj : Set.InjOn p ↑(S.erase y))
    (own : ∀ v ∈ S.erase y, p v ∈ L v)
    (elem : ∀ U ⊆ S, Rooted y p L U →
      ∀ a, ∀ v ∈ U, a ∈ L v → (v = y ∨ p v ≠ a) →
        (∃ z ∈ S.erase y, p z = a) ∧
        ∀ w ∈ U, a ∈ L w → (w = y ∨ p w ≠ a) → w = v) :
    ∃ U ⊆ S, y ∈ U ∧ ListTree L U := by
  obtain ⟨U,us,root,cl⟩ := closeFan S y hy p L
  have sub {W : Finset V} (hw : W ⊆ U) : W.erase y ⊆ S.erase y :=
    erase_subset_erase y (hw.trans us)
  have bound {W : Finset V} (hw : W ⊆ U) :
      (W.erase y).image p ⊆ W.biUnion L := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    exact mem_biUnion.mpr ⟨v,(mem_erase.mp hv).2,own v (sub hw hv)⟩
  have palette : U.biUnion L = (U.erase y).image p := by
    refine Subset.antisymm ?_ (bound (Subset.rfl))
    intro a ha
    obtain ⟨v,hv,hav⟩ := mem_biUnion.mp ha
    by_cases h : v = y ∨ p v ≠ a
    · obtain ⟨z,hz,rfl⟩ := (elem U us root a v hv hav h).1
      obtain ⟨hne,hzs⟩ := mem_erase.mp hz
      exact mem_image.mpr ⟨z,mem_erase.mpr ⟨hne,cl v hv z hzs hav⟩,rfl⟩
    · push Not at h
      exact mem_image.mpr ⟨v,mem_erase.mpr ⟨h.1,hv⟩,h.2⟩
  refine ⟨U,us,root.1,?_,?_,?_⟩
  · rw [palette, card_image_of_injOn (inj.mono (sub (Subset.rfl : U ⊆ U))),
      card_erase_of_mem root.1]
    have := card_pos.mpr ⟨y,root.1⟩
    omega
  · intro W hw
    have eq := card_image_of_injOn (inj.mono (sub hw.1))
    by_cases hyw : y ∈ W
    · obtain ⟨v,hv,z,hz,hn,hp⟩ := root.2 W hw hyw
      have hlt : (W.erase y).image p ⊂ W.biUnion L := by
        refine (ssubset_iff_of_subset (bound hw.1)).mpr
          ⟨p z,mem_biUnion.mpr ⟨v,hv,hp⟩,?_⟩
        intro h
        obtain ⟨t,ht,he⟩ := mem_image.mp h
        have zy : z ≠ y := fun h => hn (h.symm ▸ hyw)
        have te := inj (sub hw.1 ht) (mem_erase.mpr ⟨zy,us hz⟩) he
        exact hn (te ▸ (mem_erase.mp ht).2)
      have := card_lt_card hlt
      rw [eq,card_erase_of_mem hyw] at this
      omega
    · have := card_le_card (bound hw.1)
      rwa [eq,erase_eq_of_notMem hyw] at this
  · intro a ha
    rw [palette] at ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    obtain ⟨zy,zu⟩ := mem_erase.mp hz
    obtain ⟨v,hv,t,ht,hn,hp⟩ := root.2 _ (erase_ssubset zu)
      (mem_erase.mpr ⟨Ne.symm zy,root.1⟩)
    have tz : t = z := by
      by_contra ne
      exact hn (mem_erase.mpr ⟨ne,ht⟩)
    subst t
    obtain ⟨vz,vu⟩ := mem_erase.mp hv
    have other (w : V) (hw : w ∈ U) (ne : w ≠ z) : w = y ∨ p w ≠ p z := by
      by_cases h : w = y
      · exact Or.inl h
      · exact Or.inr fun e => ne (inj (mem_erase.mpr ⟨h,us hw⟩) (sub Subset.rfl hz) e)
    have uniq := (elem U us root (p z) v vu hp (other v vu vz)).2
    refine card_eq_two.mpr ⟨v,z,vz,?_⟩
    ext w
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hw,ha⟩
      by_cases eq : w = z
      · exact Or.inr eq
      · exact Or.inl (uniq w hw ha (other w hw eq))
    · rintro (rfl | rfl)
      · exact ⟨vu,hp⟩
      · exact ⟨zu,own _ (sub Subset.rfl hz)⟩

end

theorem main : H1 → H2 → OMA.R_vizing_independence_critical_graphs_R1.H2 := by
  intro fan avoid n G crit hd hn hmin he S hi
  by_contra! large
  let N := fun v => G.neighborFinset v
  have ns : S.biUnion N ⊆ Sᶜ := by
    intro v hv
    obtain ⟨w,hw,ha⟩ := mem_biUnion.mp hv
    exact mem_compl.mpr fun h => hi w hw v h ((G.mem_neighborFinset w v).mp ha)
  have deficit : (S.biUnion N).card < S.card := by
    have := card_le_card ns
    rw [card_compl,Fintype.card_fin] at this
    omega
  obtain ⟨X,hx,one,proper⟩ := tight S N deficit
  obtain ⟨x,_,y,hxy,c,hc,free⟩ := avoid n G crit.1 crit.2.2 hd hn hmin he X
    (fun u hu v hv => hi u (hx hu) v (hx hv)) one proper
  let p := fun z => c s(x,z)
  have inj : Set.InjOn p ↑((N x).erase y) := by
    intro u hu v hv eq
    obtain ⟨uy,hu'⟩ := mem_erase.mp hu
    obtain ⟨vy,hv'⟩ := mem_erase.mp hv
    exact hc x u v ((G.mem_neighborFinset x u).mp hu') ((G.mem_neighborFinset x v).mp hv')
      (by simp [uy, hxy.ne]) (by simp [vy, hxy.ne]) eq
  have own (v) (hv : v ∈ (N x).erase y) : p v ∈ available G x c v := by
    obtain ⟨vy,hv'⟩ := mem_erase.mp hv
    have xv := (G.mem_neighborFinset x v).mp hv'
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    intro w vw wx eq
    have hvx : s(v,x) ≠ s(x,y) := by rw [Sym2.eq_swap]; simp [vy, hxy.ne]
    have hvw : s(v,w) ≠ s(x,y) := by
      intro h
      have hm : v ∈ s(x,y) := h ▸ Sym2.mem_mk_left v w
      exact (Sym2.mem_iff.mp hm).elim xv.ne.symm vy
    apply wx
    apply hc v w x vw xv.symm hvw hvx
    rw [show s(v,x) = s(x,v) from Sym2.eq_swap]
    exact eq
  obtain ⟨U,hu,hy,ht⟩ := fanTree (N x) y ((G.mem_neighborFinset x y).mpr hxy)
    p (available G x c) inj own (fan n G crit.2.1 x y hxy c hc)
  exact free U hu hy ht

end OMA.R_vizing_independence_critical_graphs_R1_H2_R2
