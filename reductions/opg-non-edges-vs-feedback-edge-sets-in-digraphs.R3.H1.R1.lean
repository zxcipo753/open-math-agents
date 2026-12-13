import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R3

/-!
# Saturation and two opposed cuts

First extend the arc set maximally without creating a short cycle.
Every missing pair then supports two oppositely directed two-step paths.
We repeat this completion inside each subproblem, since the intermediate
vertices of these paths need not survive restriction.

A cut with enough missing pairs lets us concatenate two rankings. If no
such cut exists and there are at least two vertices, every vertex has
at least two nonneighbors. Indeed, suppose v has sole nonneighbor x.
Put its closed in-neighborhood first in one cut and its closed
out-neighborhood last in another. Backward arcs must leave x in the
first cut and enter x in the second. Their other endpoints give a
rectangle of missing pairs across both cuts. With a and b returning
arcs respectively, the pair vx raises both counts to at least ab + 1,
which cannot be strictly less than both 2a and 2b.

The residual cases distinguish whether a triple is pairwise nonadjacent.
-/

namespace OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R3_H1_R1

open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs Finset
open scoped Classical

variable {V : Type} (R : V → V → Prop)

private def Free : Prop :=
  (∀ a, ¬ R a a) ∧ (∀ a b, R a b → ¬ R b a) ∧
  ∀ a b c, R a b → R b c → ¬ R c a

private def gap (a b : V) : Prop := a ≠ b ∧ ¬ R a b ∧ ¬ R b a

private noncomputable def holes (A B : Finset V) :=
  (A ×ˢ B).filter fun p => p.1 ≠ p.2 ∧ ¬ R p.1 p.2 ∧ ¬ R p.2 p.1

private noncomputable def arcs (A B : Finset V) :=
  (A ×ˢ B).filter fun p => R p.1 p.2

private noncomputable def bad (f : V → ℕ) (A B : Finset V) :=
  (A ×ˢ B).filter fun p => R p.1 p.2 ∧ f p.2 ≤ f p.1

private lemma in_bad [Fintype V] (f : V → ℕ) (p : V × V) :
    p ∈ bad R f univ univ ↔ R p.1 p.2 ∧ f p.2 ≤ f p.1 := by
  simp [bad]

private def Ranked (S : Finset V) : Prop :=
  ∃ f : V → ℕ, 4 * (bad R f S S).card ≤ (holes R S S).card

private def Tight (S : Finset V) : Prop :=
  ∀ A B : Finset V, Disjoint A B → A ∪ B = S → A.Nonempty → B.Nonempty →
    (holes R A B).card < 2 * (arcs R B A).card

private lemma extend {x y : V} (h : Free R) (hxy : gap R x y)
    (hn : ¬ ∃ z, R y z ∧ R z x) :
    Free (fun a b => R a b ∨ a = x ∧ b = y) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro a (ha | ⟨rfl,rfl⟩)
    · exact h.1 _ ha
    · exact hxy.1 rfl
  · rintro a b (hab | ⟨rfl,rfl⟩) (hba | ⟨h₁,h₂⟩) <;> subst_vars
    · exact h.2.1 _ _ hab hba
    · exact hxy.2.2 hab
    · exact hxy.2.2 hba
    · exact hxy.1 rfl
  · intro a b c hab hbc hca
    rcases hab with hab | ⟨rfl,rfl⟩ <;>
      rcases hbc with hbc | ⟨rfl,rfl⟩ <;>
      rcases hca with hca | ⟨h₁,h₂⟩ <;> subst_vars
    · exact h.2.2 _ _ _ hab hbc hca
    · exact hn ⟨_,hab,hbc⟩
    · exact hn ⟨_,hca,hab⟩
    · exact hxy.1 rfl
    · exact hn ⟨_,hbc,hca⟩
    all_goals exact hxy.1 rfl

private lemma saturate (S : Finset V) (h : Free R) :
    ∃ T : V → V → Prop, Free T ∧ (∀ x ∈ S, ∀ y ∈ S, R x y → T x y) ∧
      ∀ x ∈ S, ∀ y ∈ S, gap T x y → ∃ z ∈ S, T x z ∧ T z y := by
  let D := S ×ˢ S
  let C := D.powerset.filter fun F =>
    arcs R S S ⊆ F ∧ Free (fun x y => (x,y) ∈ F)
  have hC : arcs R S S ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), Subset.rfl, ?_⟩
    exact ⟨fun a ha => h.1 a (mem_filter.mp ha).2,
      fun a b ha hb => h.2.1 a b (mem_filter.mp ha).2 (mem_filter.mp hb).2,
      fun a b c ha hb hc => h.2.2 a b c (mem_filter.mp ha).2
        (mem_filter.mp hb).2 (mem_filter.mp hc).2⟩
  obtain ⟨F, hF, hm⟩ := exists_max_image C Finset.card ⟨_, hC⟩
  obtain ⟨hf, hsub, hfree⟩ := mem_filter.mp hF
  have hs := mem_powerset.mp hf
  let T := fun x y => (x,y) ∈ F
  refine ⟨T, hfree, fun x hx y hy e => hsub
    (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,e⟩), ?_⟩
  intro x hx y hy g
  by_contra hn
  have he := extend T (x := y) (y := x) hfree ⟨g.1.symm,g.2.2,g.2.1⟩
    (fun ⟨z,hz,hz'⟩ => hn ⟨z,(mem_product.mp (hs hz)).2,hz,hz'⟩)
  have hi : insert (y,x) F ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_product.mpr ⟨hy,hx⟩) hs),
      hsub.trans (subset_insert _ _), ?_⟩
    simpa only [mem_insert, Prod.mk.injEq, or_comm, T] using he
  have hle := hm _ hi
  rw [card_insert_of_notMem (show (y,x) ∉ F from g.2.2)] at hle
  omega

private lemma restrict (S : Finset V) {T : V → V → Prop}
    (h : ∀ x ∈ S, ∀ y ∈ S, R x y → T x y) (ht : Ranked T S) : Ranked R S := by
  obtain ⟨f,hf⟩ := ht
  refine ⟨f, le_trans (Nat.mul_le_mul_left 4 (card_le_card ?_)) (hf.trans (card_le_card ?_))⟩
  · intro p hp
    obtain ⟨e, a, b⟩ := mem_filter.mp hp
    obtain ⟨x,y⟩ := mem_product.mp e
    exact mem_filter.mpr ⟨e,h _ x _ y a,b⟩
  · intro p hp
    obtain ⟨e, ne, a, b⟩ := mem_filter.mp hp
    obtain ⟨x,y⟩ := mem_product.mp e
    exact mem_filter.mpr ⟨e, ne, mt (h _ x _ y) a, mt (h _ y _ x) b⟩

private lemma blocks (P : V × V → Prop) [DecidablePred P] {A B : Finset V} (hd : Disjoint A B) :
    (((A ∪ B) ×ˢ (A ∪ B)).filter P).card =
      ((A ×ˢ A).filter P).card + ((A ×ˢ B).filter P).card +
      (((B ×ˢ A).filter P).card + ((B ×ˢ B).filter P).card) := by
  have left (X : Finset V) : Disjoint ((A ×ˢ X).filter P) ((B ×ˢ X).filter P) :=
    disjoint_left.mpr fun _ ha hb => disjoint_left.mp hd
      (mem_product.mp (mem_filter.mp ha).1).1 (mem_product.mp (mem_filter.mp hb).1).1
  have right (X : Finset V) : Disjoint ((X ×ˢ A).filter P) ((X ×ˢ B).filter P) :=
    disjoint_left.mpr fun _ ha hb => disjoint_left.mp hd
      (mem_product.mp (mem_filter.mp ha).1).2 (mem_product.mp (mem_filter.mp hb).1).2
  rw [union_product, filter_union, card_union_of_disjoint (left _),
    product_union, product_union, filter_union, filter_union,
    card_union_of_disjoint (right _), card_union_of_disjoint (right _)]

private lemma swap_holes (A B : Finset V) : (holes R A B).card = (holes R B A).card := by
  have he : (holes R A B).map (Equiv.prodComm V V).toEmbedding = holes R B A := by
    ext ⟨x,y⟩
    simp [holes, ne_comm, and_comm]
  rw [← he, card_map]

private lemma glue {A B : Finset V} (hd : Disjoint A B)
    (hc : 2 * (arcs R B A).card ≤ (holes R A B).card)
    (ha : Ranked R A) (hb : Ranked R B) : Ranked R (A ∪ B) := by
  obtain ⟨f,hf⟩ := ha
  obtain ⟨g,hg⟩ := hb
  let k := A.sup f + 1
  let r := fun x => if x ∈ A then f x else g x + k
  have ra (a) (h : a ∈ A) : r a = f a := if_pos h
  have rb (b) (h : b ∈ B) : r b = g b + k :=
    if_neg fun h' => disjoint_left.mp hd h' h
  have aa : bad R r A A = bad R f A A := by
    apply filter_congr
    intro p hp
    rw [ra _ (mem_product.mp hp).1, ra _ (mem_product.mp hp).2]
  have bb : bad R r B B = bad R g B B := by
    apply filter_congr
    intro p hp
    rw [rb _ (mem_product.mp hp).1, rb _ (mem_product.mp hp).2, Nat.add_le_add_iff_right]
  have ab : bad R r A B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨e,_,h⟩ := mem_filter.mp hp
    obtain ⟨x,y⟩ := mem_product.mp e
    rw [ra _ x, rb _ y] at h
    have := le_sup (f := f) x
    unfold k at h
    omega
  have ba : (bad R r B A).card ≤ (arcs R B A).card :=
    card_le_card fun _ hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
  have hs := swap_holes R A B
  refine ⟨r, ?_⟩
  unfold bad at aa bb ab ba hf hg ⊢
  unfold holes at hc hf hg hs ⊢
  rw [blocks _ hd, blocks _ hd, aa, bb, ab, card_empty]
  omega

private lemma from_cuts (S : Finset V) (ih : ∀ A ⊂ S, Ranked R A)
    (hn : ¬ Ranked R S) : Tight R S := by
  intro A B hd he ha hb
  subst S
  by_contra! h
  have sa : A ⊂ A ∪ B := by
    obtain ⟨b,hb'⟩ := hb
    exact ⟨subset_union_left, fun e => disjoint_left.mp hd (e (mem_union_right _ hb')) hb'⟩
  have sb : B ⊂ A ∪ B := by
    obtain ⟨a,ha'⟩ := ha
    exact ⟨subset_union_right, fun e => disjoint_left.mp hd ha' (e (mem_union_left _ ha'))⟩
  exact hn (glue R hd h (ih A sa) (ih B sb))

private lemma reverse_tight {S : Finset V} (h : Tight R S) : Tight (flip R) S := by
  intro A B hd he ha hb
  have a : (arcs R A B).map (Equiv.prodComm V V).toEmbedding = arcs (flip R) B A := by
    ext ⟨x,y⟩
    simp only [arcs, mem_map, mem_filter, mem_product, Equiv.toEmbedding_apply,
      Equiv.prodComm_apply, Prod.exists]
    simp [flip, and_comm]
  have b : holes (flip R) A B = holes R A B := by
    ext ⟨x,y⟩
    simp [holes, flip, and_comm]
  rw [b, swap_holes, ← a, card_map]
  exact h B A hd.symm ((union_comm _ _).trans he) hb ha

private noncomputable def middle (S : Finset V) (x y : V) :=
  S.filter fun z => R x z ∧ R z y

/-- For the cut after the closed in-neighborhood, every returning arc
starts at a nonneighbor. -/
private lemma pivot {S : Finset V} {v : V} (hv : v ∈ S) (ht : Tight R S)
    (hf : Free R) (hs : 1 < S.card) :
    let A := S.filter fun a => a = v ∨ R a v
    let B := S \ A
    (holes R A B).card < 2 * (arcs R B A).card ∧
      ∀ p ∈ arcs R B A, p.1 ∈ S ∧ gap R v p.1 ∧ p.2 ∈ middle R S p.1 v := by
  intro A B
  have hvA : v ∈ A := mem_filter.mpr ⟨hv,Or.inl rfl⟩
  have hb : B.Nonempty := by
    have he : (S.erase v).Nonempty := by
      rw [← card_pos, card_erase_of_mem hv]
      omega
    have hc := ht (S.erase v) {v} (by simp) (by simp [hv]) he (singleton_nonempty _)
    obtain ⟨⟨a,b⟩,hp⟩ := card_pos.mp (show 0 < (arcs R {v} (S.erase v)).card by omega)
    obtain ⟨e,hab⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp e
    change a ∈ ({v} : Finset V) at ha
    rw [mem_singleton] at ha
    subst a
    obtain ⟨ne,hm⟩ := mem_erase.mp hb
    exact ⟨b,mem_sdiff.mpr ⟨hm,fun h => ((mem_filter.mp h).2).elim ne (hf.2.1 _ _ hab)⟩⟩
  refine ⟨ht A B disjoint_sdiff_self_right (union_sdiff_of_subset (filter_subset _ _))
    ⟨v,hvA⟩ hb, ?_⟩
  intro p hp
  obtain ⟨e,ha⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp e
  obtain ⟨hx,hn⟩ := mem_sdiff.mp h₁
  obtain ⟨hy,hd⟩ := mem_filter.mp h₂
  have no : ¬ R p.1 v := fun h => hn (mem_filter.mpr ⟨hx,Or.inr h⟩)
  have hr : R p.2 v := hd.resolve_left (fun h => no (h ▸ ha))
  exact ⟨hx, ⟨fun h => hn (mem_filter.mpr ⟨hx,Or.inl h.symm⟩),
    hf.2.2 _ _ _ ha hr,no⟩,mem_filter.mpr ⟨hy,ha,hr⟩⟩

private lemma rectangle {S : Finset V} {v x : V} (hv : v ∈ S) (hx : x ∈ S)
    (g : gap R v x) (hu : ∀ y ∈ S, gap R v y → y = x)
    (ht : Tight R S) (hf : Free R) (hs : 1 < S.card) :
    (middle R S x v).card * (middle R S v x).card + 1 < 2 * (middle R S x v).card := by
  let A := S.filter fun a => a = v ∨ R a v
  let B := S \ A
  let P := middle R S x v
  let Q := middle R S v x
  obtain ⟨bound,back⟩ := pivot R hv ht hf hs
  have upper : (arcs R B A).card ≤ P.card := by
    have sub : arcs R B A ⊆ {x} ×ˢ P := by
      intro p hp
      obtain ⟨hm,hn,he⟩ := back p hp
      have eq := hu _ hm hn
      rw [eq] at he
      exact mem_product.mpr ⟨mem_singleton.mpr eq,he⟩
    simpa using card_le_card sub
  have lower : insert (v,x) (P ×ˢ Q) ⊆ holes R A B := by
    intro p hp
    rcases mem_insert.mp hp with rfl | e
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hv,Or.inl rfl⟩,
        mem_sdiff.mpr ⟨hx,fun h => (mem_filter.mp h).2.elim g.1.symm g.2.2⟩⟩,g⟩
    obtain ⟨a,b⟩ := mem_product.mp e
    obtain ⟨ha,xa,av⟩ := mem_filter.mp a
    obtain ⟨hb,vb,bx⟩ := mem_filter.mp b
    have bn : p.2 ≠ v := fun h => hf.1 v (h ▸ vb)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨ha,Or.inr av⟩,
      mem_sdiff.mpr ⟨hb,fun h => (mem_filter.mp h).2.elim bn (hf.2.1 _ _ vb)⟩⟩, ?_⟩
    exact ⟨fun h => hf.2.1 _ _ vb (h ▸ av), hf.2.2 _ _ _ bx xa, hf.2.2 _ _ _ av vb⟩
  have hn : (v,x) ∉ P ×ˢ Q := fun h => g.2.2 (mem_filter.mp (mem_product.mp h).1).2.1
  have le := card_le_card lower
  rw [card_insert_of_notMem hn, card_product] at le
  exact lt_of_le_of_lt le (lt_of_lt_of_le bound (Nat.mul_le_mul_left _ upper))

private lemma two_gaps {S : Finset V} (ht : Tight R S) (hf : Free R)
    (hs : 1 < S.card) (v : V) (hv : v ∈ S) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ gap R v x ∧ gap R v y := by
  obtain ⟨ha,hb⟩ := pivot R hv ht hf hs
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) ha))
  obtain ⟨hx,g,_⟩ := hb p hp
  let x := p.1
  by_contra hn
  have hu : ∀ y ∈ S, gap R v y → y = x :=
    fun y hy gy => by_contra fun ne => hn ⟨x,hx,y,hy,Ne.symm ne,g,gy⟩
  have h₁ := rectangle R hv hx g hu ht hf hs
  have fr : Free (flip R) := ⟨hf.1,fun _ _ h => hf.2.1 _ _ h,
    fun _ _ _ a b => hf.2.2 _ _ _ b a⟩
  have h₂ := rectangle (flip R) hv hx ⟨g.1,g.2.2,g.2.1⟩
    (fun y hy gy => hu y hy ⟨gy.1,gy.2.2,gy.2.1⟩) (reverse_tight R ht) fr hs
  have hm (a b : V) : middle (flip R) S a b = middle R S b a := by
    apply filter_congr
    intro z _
    exact and_comm
  rw [hm,hm] at h₂
  generalize (middle R S x v).card = a at h₁ h₂
  generalize (middle R S v x).card = b at h₁ h₂
  have ha : a < 2 := by
    by_contra! h
    nlinarith
  have hb : b < 2 := by
    by_contra! h
    nlinarith
  have : a = 1 := by omega
  have : b = 1 := by omega
  subst a b
  omega

private lemma free_of_cycles (G : Digraph V)
    (hs : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) : Free G.Adj := by
  have no (a : V) : ¬ G.Adj a a := fun ha =>
    hs 1 (fun _ => a) (by decide) ⟨le_rfl, fun _ _ _ => Subsingleton.elim _ _,fun _ => ha⟩
  have ne {a b : V} (e : G.Adj a b) : a ≠ b := by
    rintro rfl
    exact no _ e
  refine ⟨no, ?_, ?_⟩
  · intro a b ab ba
    apply hs 2 ![a,b] (by decide)
    refine ⟨by decide, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [ne ab, ne ba]
    · intro i
      fin_cases i
      · exact ab
      · exact ba
  · intro a b c ab bc ca
    apply hs 3 ![a,b,c] (by decide)
    refine ⟨by decide, ?_, ?_⟩
    · intro i j
      have ac := (ne ca).symm
      have cb := (ne bc).symm
      have ba := (ne ab).symm
      fin_cases i <;> fin_cases j <;> simp [ne ab,ne bc,ne ca,ac,cb,ba]
    · intro i
      fin_cases i
      · exact ab
      · exact bc
      · exact ca

/-- Saturated instances of independence number two. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (E : W → W → Prop) (S : Finset W),
    let M := fun x y => x ≠ y ∧ ¬ E x y ∧ ¬ E y x
    (∀ a, ¬ E a a) → (∀ a b, E a b → ¬ E b a) →
    (∀ a b c, E a b → E b c → ¬ E c a) →
    1 < S.card →
    (∀ x ∈ S, ∀ y ∈ S, M x y → ∃ z ∈ S, E x z ∧ E z y) →
    (∀ v ∈ S, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ M v x ∧ M v y) →
    (∀ A B : Finset W, Disjoint A B → A ∪ B = S → A.Nonempty → B.Nonempty →
      ((A ×ˢ B).filter fun p => M p.1 p.2).card <
        2 * ((B ×ˢ A).filter fun p => E p.1 p.2).card) →
    (¬ (∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, M x y ∧ M y z ∧ M z x)) →
    ∃ f : W → ℕ, 4 * ((S ×ˢ S).filter fun p => E p.1 p.2 ∧ f p.2 ≤ f p.1).card ≤
      ((S ×ˢ S).filter fun p => M p.1 p.2).card

/-- Saturated instances with an independent triple. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (E : W → W → Prop) (S : Finset W),
    let M := fun x y => x ≠ y ∧ ¬ E x y ∧ ¬ E y x
    (∀ a, ¬ E a a) → (∀ a b, E a b → ¬ E b a) →
    (∀ a b c, E a b → E b c → ¬ E c a) →
    1 < S.card →
    (∀ x ∈ S, ∀ y ∈ S, M x y → ∃ z ∈ S, E x z ∧ E z y) →
    (∀ v ∈ S, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ M v x ∧ M v y) →
    (∀ A B : Finset W, Disjoint A B → A ∪ B = S → A.Nonempty → B.Nonempty →
      ((A ×ˢ B).filter fun p => M p.1 p.2).card <
        2 * ((B ×ˢ A).filter fun p => E p.1 p.2).card) →
    (∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, M x y ∧ M y z ∧ M z x) →
    ∃ f : W → ℕ, 4 * ((S ×ˢ S).filter fun p => E p.1 p.2 ∧ f p.2 ≤ f p.1).card ≤
      ((S ×ˢ S).filter fun p => M p.1 p.2).card

theorem main : H1 → H2 → OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R3.H1 := by
  intro h₁ h₂ W _ _ G _ hs _ _
  have ranking {V : Type} [Fintype V] (S : Finset V) :
      ∀ E : V → V → Prop, Free E → Ranked E S := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro E h
      obtain ⟨T,ht,he,hp⟩ := saturate E S h
      apply restrict E S he
      by_contra hn
      have hs : 1 < S.card := by
        by_contra! hsmall
        have empty : bad T (fun _ => 0) S S = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro p hq
          obtain ⟨e,a,_⟩ := mem_filter.mp hq
          obtain ⟨x,y⟩ := mem_product.mp e
          have eq := card_le_one.mp hsmall _ x _ y
          rw [eq] at a
          exact ht.1 _ a
        exact hn ⟨fun _ => 0, by rw [empty,card_empty]; omega⟩
      have cut := from_cuts T S (fun A ha => ih A ha T ht) hn
      have hg := two_gaps T cut ht hs
      by_cases hi : ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, gap T x y ∧ gap T y z ∧ gap T z x
      · exact hn (h₂ V T S ht.1 ht.2.1 ht.2.2 hs hp hg cut hi)
      · exact hn (h₁ V T S ht.1 ht.2.1 ht.2.2 hs hp hg cut hi)

  obtain ⟨f,hf⟩ := ranking univ G.Adj (free_of_cycles G hs)
  refine ⟨bad G.Adj f univ univ, fun p hp => ((in_bad G.Adj f p).mp hp).1, ?_, ?_⟩
  · intro m c hc
    have : Nonempty (Fin m) := ⟨⟨0,hc.1⟩⟩
    obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => f (c j)) univ_nonempty
    have e := hc.2.2 i
    exact e.2 ((in_bad G.Adj f _).mpr ⟨e.1,hi _ (mem_univ _)⟩)
  · refine hf.trans (card_le_card ?_)
    intro p hp
    simp only [holes, mem_filter, mem_product, mem_univ, true_and] at hp
    exact mem_filter.mpr ⟨mem_univ _, hp⟩

end OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R3_H1_R1
