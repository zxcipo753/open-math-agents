import OMAReductions.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R1

/-!
Choose two disjoint groups on one side of the bipartition. For each group a
vertex on the other side is usable if it has two arcs back into that group.
Retain any k usable successors per group member and discard repeated rows.
A row asks for two points of its own colour. Same-colour demands cooperate,
so only intersections with rows of the other colour enter the local bound.

We prove the lifting step and extract an inclusion-minimal obstruction.
Counting forces exponentially many distinct signed rows. In addition, at
most one point of each row can lie outside all opposite rows, since two
such points would repair that row without damaging any other demand.
-/

namespace OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R1_H1_R1

open Finset
open OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R1

variable {V : Type} [Fintype V] [DecidableEq V]

private def Fits (F G : Finset (Finset V)) : Prop :=
  ∃ C : Finset V, (∀ s ∈ F, 2 ≤ (C ∩ s).card) ∧ ∀ t ∈ G, 2 ≤ (Cᶜ ∩ t).card

private theorem flip {F G : Finset (Finset V)} (h : Fits F G) : Fits G F := by
  obtain ⟨C, hC, hD⟩ := h
  exact ⟨Cᶜ, hD, by rwa [compl_compl]⟩

private theorem repair {F G : Finset (Finset V)} (bad : ¬ Fits F G)
    {s : Finset V} (rest : Fits (F.erase s) G) :
    (s \ G.biUnion id).card ≤ 1 := by
  obtain ⟨C, hC, hD⟩ := rest
  let U := s \ G.biUnion id
  by_contra! large
  apply bad
  refine ⟨C ∪ U, ?_, ?_⟩
  · intro t ht
    by_cases e : t = s
    · subst t
      exact le_trans (show 2 ≤ U.card from large) (card_le_card fun x hx =>
        mem_inter.mpr ⟨mem_union_right _ hx, (mem_sdiff.mp hx).1⟩)
    exact (hC t (mem_erase.mpr ⟨e, ht⟩)).trans (card_le_card fun x hx =>
      mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩)
  · intro t ht
    refine (hD t ht).trans (card_le_card ?_)
    intro x hx
    obtain ⟨hc, hxt⟩ := mem_inter.mp hx
    refine mem_inter.mpr ⟨mem_compl.mpr ?_, hxt⟩
    intro hu
    rcases mem_union.mp hu with h|h
    · exact mem_compl.mp hc h
    · exact (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨t, ht, hxt⟩)

private theorem many {F G : Finset (Finset V)} {k : ℕ}
    (hf : ∀ s ∈ F, s.card = k) (hg : ∀ s ∈ G, s.card = k)
    (bad : ¬ Fits F G) : 2^k ≤ (F.card + G.card) * (1+k) := by
  let B (s : Finset V) := univ.filter fun C : Finset V => (C ∩ s).card < 2
  let D (s : Finset V) := (B s).image (fun C => Cᶜ)
  let n := Fintype.card V
  let b := (1+k) * 2^(n-k)
  have bound (s : Finset V) (hs : s.card = k) : (B s).card ≤ b := by
    simpa only [B, b, n, hs, sum_range_succ, sum_range_zero, zero_add,
      Nat.choose_zero_right, Nat.choose_one_right] using sparse_choices s 2
  have cover : (univ : Finset (Finset V)) ⊆ F.biUnion B ∪ G.biUnion D := by
    intro C _
    by_contra h
    apply bad
    refine ⟨C, ?_, ?_⟩
    · intro s hs
      exact le_of_not_gt fun he => h (mem_union_left _ (mem_biUnion.mpr
        ⟨s, hs, mem_filter.mpr ⟨mem_univ _, he⟩⟩))
    · intro s hs
      exact le_of_not_gt fun he => h (mem_union_right _ (mem_biUnion.mpr
        ⟨s, hs, mem_image.mpr ⟨Cᶜ, mem_filter.mpr ⟨mem_univ _, he⟩, compl_compl _⟩⟩))
  have small := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_biUnion_le_card_mul F B b (fun s hs => bound s (hf s hs)))
      (card_biUnion_le_card_mul G D b (fun s hs =>
        card_image_le.trans (bound s (hg s hs))))))
  rw [card_univ, Fintype.card_finset, ← add_mul] at small
  have kn : k ≤ n := by
    by_contra! bigger
    exact bad ⟨∅, fun s hs => False.elim (bigger.not_ge ((hf s hs) ▸ card_le_univ s)),
      fun s hs => False.elim (bigger.not_ge ((hg s hs) ▸ card_le_univ s))⟩
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(n-k))
  rw [← pow_add, Nat.add_sub_of_le kn, mul_assoc]
  exact small

private def Crowded (k : ℕ) (F G : Finset (Finset V)) : Prop :=
  ∃ s ∈ F, 2^k < 6*(1+k)*((G.filter fun t => ¬ Disjoint s t).card + 1)

private theorem extract (avoid :
    ∀ (W : Type) [Fintype W] [DecidableEq W] (k : ℕ) (F G : Finset (Finset W)),
    16 ≤ k → (∀ s ∈ F, s.card = k) → (∀ s ∈ G, s.card = k) →
    (∀ s ∈ F, 6*(1+k)*((G.filter fun t => ¬ Disjoint s t).card + 1) ≤ 2^k) →
    (∀ t ∈ G, 6*(1+k)*((F.filter fun s => ¬ Disjoint t s).card + 1) ≤ 2^k) →
    ∃ C : Finset W, (∀ s ∈ F, 2 ≤ (C ∩ s).card) ∧
      ∀ t ∈ G, 2 ≤ (Cᶜ ∩ t).card) {k : ℕ} (hk : 16 ≤ k)
    {X Y : Finset (Finset V)} (hx : ∀ s ∈ X, s.card = k) (hy : ∀ s ∈ Y, s.card = k)
    (bad : ¬ Fits X Y) :
    ∃ F ⊆ X, ∃ G ⊆ Y, 2^k ≤ (F.card + G.card) * (1+k) ∧
      (∀ s ∈ F, (s \ G.biUnion id).card ≤ 1) ∧
      (∀ t ∈ G, (t \ F.biUnion id).card ≤ 1) ∧
      (Crowded k F G ∨ Crowded k G F) := by
  classical
  let pairs := (X.powerset ×ˢ Y.powerset).filter fun p => ¬ Fits p.1 p.2
  have hp (F G : Finset (Finset V)) :
      (F,G) ∈ pairs ↔ (F ⊆ X ∧ G ⊆ Y) ∧ ¬ Fits F G := by
    simp only [pairs, mem_filter, mem_product, mem_powerset]
  obtain ⟨⟨F,G⟩, hfg, least⟩ := pairs.exists_min_image (fun p => p.1.card + p.2.card)
    ⟨(X,Y), (hp X Y).mpr ⟨⟨le_rfl, le_rfl⟩, bad⟩⟩
  obtain ⟨⟨f,g⟩, no⟩ := (hp F G).mp hfg
  have hf (s) (hs : s ∈ F) := hx s (f hs)
  have hg (s) (hs : s ∈ G) := hy s (g hs)
  refine ⟨F, f, G, g, many hf hg no, ?_, ?_, ?_⟩
  · intro s hs
    apply repair no
    by_contra h
    have lt := card_lt_card (erase_ssubset hs)
    have le := least (F.erase s,G)
      ((hp _ _).mpr ⟨⟨(erase_subset _ _).trans f,g⟩, h⟩)
    dsimp only at le
    omega
  · intro t ht
    apply repair (fun h => no (flip h) : ¬ Fits G F)
    apply flip
    by_contra h
    have lt := card_lt_card (erase_ssubset ht)
    have le := least (F,G.erase t)
      ((hp _ _).mpr ⟨⟨f,(erase_subset _ _).trans g⟩, h⟩)
    dsimp only at le
    omega
  · by_contra h
    exact no (avoid V k F G hk hf hg
      (fun s hs => le_of_not_gt fun e => h (.inl ⟨s,hs,e⟩))
      (fun t ht => le_of_not_gt fun e => h (.inr ⟨t,ht,e⟩)))

omit [Fintype V] in
private theorem grow {D : Digraph V} [DecidableRel D.Adj] {k : ℕ}
    {L A C : Finset V} {f : V → Finset V}
    (side : ∀ x y, D.Adj x y → (x ∈ L ↔ y ∉ L)) (ha : A ⊆ L)
    (rows : ∀ x ∈ A, (f x).card = k ∧ ∀ y ∈ f x, D.Adj x y ∧ 2 ≤ (A.filter (D.Adj y)).card) (good : ∀ s ∈ A.image f, 2 ≤ (C ∩ s).card) :
    ∃ P : Finset V, A ⊆ P ∧ (∀ y ∈ P, y ∈ A ∨ (y ∉ L ∧ y ∈ C)) ∧
      ∀ v ∈ P, 2 ≤ (P.filter (D.Adj v)).card := by
  let P := A ∪ (C ∩ A.biUnion f)
  have sub : A ⊆ P := subset_union_left
  refine ⟨P, sub, ?_, ?_⟩
  · intro y hy
    rcases mem_union.mp hy with h|h
    · exact .inl h
    obtain ⟨hc, hu⟩ := mem_inter.mp h
    obtain ⟨x,hx,hyx⟩ := mem_biUnion.mp hu
    exact .inr ⟨(side x y ((rows x hx).2 y hyx).1).mp (ha hx), hc⟩
  · intro v hv
    rcases mem_union.mp hv with h|h
    · refine (good (f v) (mem_image_of_mem f h)).trans (card_le_card ?_)
      intro y hy
      obtain ⟨hc,hyv⟩ := mem_inter.mp hy
      exact mem_filter.mpr ⟨mem_union_right _ (mem_inter.mpr
        ⟨hc, mem_biUnion.mpr ⟨v,h,hyv⟩⟩), ((rows v h).2 y hyv).1⟩
    · obtain ⟨x,hx,hvx⟩ := mem_biUnion.mp (mem_inter.mp h).2
      exact ((rows x hx).2 v hvx).2.trans (card_le_card (filter_subset_filter _ sub))

/-- Signed uniform avoidance with a bound only on opposite-colour conflicts. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (k : ℕ) (F G : Finset (Finset W)),
    16 ≤ k → (∀ s ∈ F, s.card = k) → (∀ s ∈ G, s.card = k) →
    (∀ s ∈ F, 6*(1+k)*((G.filter fun t => ¬ Disjoint s t).card + 1) ≤ 2^k) →
    (∀ t ∈ G, 6*(1+k)*((F.filter fun s => ¬ Disjoint t s).card + 1) ≤ 2^k) →
    ∃ C : Finset W, (∀ s ∈ F, 2 ≤ (C ∩ s).card) ∧
      ∀ t ∈ G, 2 ≤ (Cᶜ ∩ t).card

/-- The residual packing problem. Every choice of two groups and every
trimming on either shore must exhibit a large family of conflicting rows. -/
def H2 : Prop := ∃ r : ℕ, 32 ≤ r ∧
  ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W] (D : Digraph W) [DecidableRel D.Adj],
    (∀ v, ¬ D.Adj v v) → (∀ v, (univ.filter (D.Adj v)).card = r) →
    (∃ L : Finset W, ∀ x y, D.Adj x y → (x ∈ L ↔ y ∉ L)) →
    2^r ≤ 2 * Fintype.card W * (1+r) →
    (∃ z, 2^r < 6*(r+1)*(r*(univ.filter (fun v => D.Adj v z)).card+1)) →
    (∀ L A B : Finset W, (∀ x y, D.Adj x y → (x ∈ L ↔ y ∉ L)) →
      A ⊆ L → B ⊆ L → A.Nonempty → B.Nonempty → Disjoint A B →
      ∀ (k : ℕ) (f g : W → Finset W), 16 ≤ k →
      (∀ x ∈ A, (f x).card = k ∧ ∀ y ∈ f x, D.Adj x y ∧ 2 ≤ (A.filter (D.Adj y)).card) →
      (∀ x ∈ B, (g x).card = k ∧ ∀ y ∈ g x, D.Adj x y ∧ 2 ≤ (B.filter (D.Adj y)).card) →
      ∃ F ⊆ A.image f, ∃ G ⊆ B.image g,
        2^k ≤ (F.card + G.card) * (1+k) ∧
        (∀ s ∈ F, (s \ G.biUnion id).card ≤ 1) ∧
        (∀ t ∈ G, (t \ F.biUnion id).card ≤ 1) ∧
        ((∃ s ∈ F, 2^k < 6*(1+k)*((G.filter fun t => ¬ Disjoint s t).card + 1)) ∨
         (∃ t ∈ G, 2^k < 6*(1+k)*((F.filter fun s => ¬ Disjoint t s).card + 1)))) →
    ∃ P Q : Finset W, P.Nonempty ∧ Q.Nonempty ∧ Disjoint P Q ∧
      (∀ v ∈ P, 2 ≤ (P.filter (D.Adj v)).card) ∧
      (∀ v ∈ Q, 2 ≤ (Q.filter (D.Adj v)).card)

theorem main : H1 → H2 →
    OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R1.H1 := by
  rintro avoid ⟨r,hr,pack⟩
  refine ⟨r,hr,?_⟩
  intro W _ _ _ D _ loop reg bip big hub
  by_contra no
  apply no
  apply pack W D loop reg bip big hub
  intro L A B side ha hb na nb ab k f g hk fa gb
  apply extract avoid hk
  · rintro _ hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact (fa x hx).1
  · rintro _ hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact (gb x hx).1
  rintro ⟨C, red, blue⟩
  obtain ⟨P,ap,rp,cp⟩ := grow side ha fa red
  obtain ⟨Q,bq,rq,cq⟩ := grow side hb gb blue
  apply no
  refine ⟨P,Q,na.mono ap,nb.mono bq,disjoint_left.mpr ?_,cp,cq⟩
  intro y yp yq
  rcases rp y yp with a|⟨l,c⟩ <;> rcases rq y yq with b|⟨m,d⟩
  · exact disjoint_left.mp ab a b
  · exact m (ha a)
  · exact l (hb b)
  · exact mem_compl.mp d c

end OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R1_H1_R1
