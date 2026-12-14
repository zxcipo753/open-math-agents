import OMAStatements.S_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs

/-!
# Lifting spanning paths through homogeneous sets

A module is a set seen uniformly by each outside vertex. When the complement
is connected, intersecting proper modules have proper union. Otherwise use
the components of the complement. In both cases the resulting partition is
invariant, and edges between different classes form complete bipartite graphs.

Each pass through the quotient consumes one fresh vertex in every class.
Transitivity permits a new pass to start in a class adjacent to the last
one visited. No edges inside the classes are needed.
-/

namespace OMA.R_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs_R4

open SimpleGraph OMA.S_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs
open scoped Classical

variable {V : Type} {G : SimpleGraph V}

private def UniformSet (G : SimpleGraph V) (A : Set V) : Prop :=
  ∀ z ∉ A, ∀ x ∈ A, ∀ y ∈ A, G.Adj z x ↔ G.Adj z y

private lemma cross {S : Set V} (hc : G.Preconnected) {a b : V}
    (ha : a ∈ S) (hb : b ∉ S) : ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  by_contra bad
  apply hb
  have r := (reachable_iff_reflTransGen a b).mp (hc a b)
  clear hb
  induction r with
  | refl => exact ha
  | tail _ h ih => exact by_contradiction fun hn => bad ⟨_,ih,_,hn,h⟩

private lemma outside {A : Set V} (h : A ≠ Set.univ) : ∃ x, x ∉ A := by
  by_contra! ha
  exact h (Set.eq_univ_of_forall ha)

private lemma union_proper (hc : G.Preconnected) (hd : Gᶜ.Preconnected)
    {A B : Set V} (hA : UniformSet G A) (hB : UniformSet G B)
    (a : A ≠ Set.univ) (b : B ≠ Set.univ) {v : V} (va : v ∈ A) (vb : v ∈ B) :
    A ∪ B ≠ Set.univ := by
  intro hu
  have inside (x : V) (hx : x ∉ A) : x ∈ B :=
    (show x ∈ A ∪ B by rw [hu]; trivial).resolve_left hx
  obtain ⟨u,hu'⟩ := outside b
  obtain ⟨w,hw⟩ := outside a
  have ua : u ∈ A := by_contradiction fun h => hu' (inside u h)
  have fixed (x y : V) (hx : x ∈ A) (hy : y ∉ A) : G.Adj x y ↔ G.Adj u v := by
    rw [adj_comm, hA y hy x hx u ua, adj_comm, hB u hu' y (inside y hy) v vb]
  obtain ⟨x,hx,y,hy,h⟩ := cross hc va hw
  obtain ⟨p,hp,q,hq,k⟩ := cross hd va hw
  exact ((G.compl_adj p q).mp k).2 ((fixed p q hp hq).mpr ((fixed x y hx hy).mp h))

private lemma union_uniform {A B : Set V} (hA : UniformSet G A) (hB : UniformSet G B)
    {y : V} (hy : y ∈ A) (hy' : y ∈ B) : UniformSet G (A ∪ B) := by
  intro t ht
  have step (p : V) (hp : p ∈ A ∪ B) : G.Adj t p ↔ G.Adj t y := by
    rcases hp with hp | hp
    · exact hA t (fun h => ht (Or.inl h)) p hp y hy
    · exact hB t (fun h => ht (Or.inr h)) p hp y hy'
  exact fun p hp q hq => (step p hp).trans (step q hq).symm

private def Together (G : SimpleGraph V) (x y : V) : Prop :=
  ∃ A : Set V, A ≠ Set.univ ∧ UniformSet G A ∧ x ∈ A ∧ y ∈ A

private lemma together_equiv (hc : G.Preconnected) (hd : Gᶜ.Preconnected)
    (nt : ∃ x y : V, x ≠ y) : Equivalence (Together G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    refine ⟨{x}, ?_, by simp [UniformSet], rfl, rfl⟩
    obtain ⟨a,b,h⟩ := nt
    intro e
    have eq (y : V) : y = x := Set.mem_singleton_iff.mp (show y ∈ ({x} : Set V) by rw [e]; trivial)
    exact h ((eq a).trans (eq b).symm)
  · rintro x y ⟨A,a,h,hx,hy⟩
    exact ⟨A,a,h,hy,hx⟩
  · rintro x y z ⟨A,a,hA,hx,hy⟩ ⟨B,b,hB,hy',hz⟩
    refine ⟨A ∪ B, union_proper hc hd hA hB a b hy hy', ?_, Or.inl hx, Or.inr hz⟩
    exact union_uniform hA hB hy hy'

private lemma transport (f : G ≃g G) {x y : V} (h : Together G x y) :
    Together G (f x) (f y) := by
  obtain ⟨A,a,hA,hx,hy⟩ := h
  refine ⟨f.symm ⁻¹' A, ?_, ?_, by simpa, by simpa⟩
  · intro e
    apply a
    exact Set.eq_univ_of_forall fun z => by
      have hz : f z ∈ f.symm ⁻¹' A := by rw [e]; trivial
      simpa using hz
  · intro z hz p hp q hq
    simpa only [f.symm.map_adj_iff] using hA (f.symm z) hz (f.symm p) hp (f.symm q) hq

private structure Blocks (G : SimpleGraph V) where
  s : Setoid V
  inv : ∀ (f : G ≃g G) x y, s.r x y ↔ s.r (f x) (f y)
  uniform : ∀ x y z, s.r x y → ¬ s.r x z → (G.Adj x z ↔ G.Adj y z)
  merge : ∃ x y, x ≠ y ∧ s.r x y
  split : ∃ x y, ¬ s.r x y

private lemma of_module (hc : G.Preconnected) (hd : Gᶜ.Preconnected)
    (hm : ∃ x y : V, x ≠ y ∧ Together G x y) [Fintype V] :
    Nonempty (Blocks G) := by
  obtain ⟨x,y,hxy,h⟩ := hm
  let r : Setoid V := ⟨Together G, together_equiv hc hd ⟨x,y,hxy⟩⟩
  refine ⟨⟨r, ?_, ?_, ⟨x,y,hxy,h⟩, ?_⟩⟩
  · intro f a b
    change Together G a b ↔ Together G (f a) (f b)
    exact ⟨transport f, fun ht => by simpa using transport f.symm ht⟩
  · rintro a b z ⟨A,ha,hA,aa,ba⟩ hz
    have nz : z ∉ A := fun za => hz ⟨A,ha,hA,aa,za⟩
    rw [adj_comm, adj_comm (u := b)]
    exact hA z nz a aa b ba
  · obtain ⟨A,ha,hA,xa,_⟩ := h
    let F := Finset.univ.filter fun D : Set V => D ≠ Set.univ ∧ UniformSet G D ∧ x ∈ D
    obtain ⟨B,hB,hmax⟩ := Finset.exists_max_image F Set.ncard
      ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha,hA,xa⟩⟩
    obtain ⟨b,hb,xb⟩ := (Finset.mem_filter.mp hB).2
    obtain ⟨z,hz⟩ := outside b
    refine ⟨x,z,?_⟩
    rintro ⟨C,c,hc',xc,zc⟩
    have hu := union_uniform hb hc' xb xc
    have hlt : B ⊂ B ∪ C :=
      ⟨Set.subset_union_left, fun e => hz (e (Or.inr zc))⟩
    exact (Set.ncard_lt_ncard hlt).not_ge (hmax _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, union_proper hc hd hb hc' b c xb xc, hu, Or.inl xb⟩))

private lemma of_compl (hd : ¬ Gᶜ.Preconnected) (hn : ∃ x y, x ≠ y ∧ ¬ G.Adj x y) :
    Nonempty (Blocks G) := by
  let r : Setoid V := ⟨Gᶜ.Reachable,
    ⟨fun x => Reachable.refl x, fun h => h.symm, fun h k => h.trans k⟩⟩
  have act (f : G ≃g G) (x y : V) (h : Gᶜ.Reachable x y) : Gᶜ.Reachable (f x) (f y) := by
    let g : Gᶜ →g Gᶜ := ⟨f, by
      intro a b hab
      rw [compl_adj] at hab ⊢
      exact ⟨f.injective.ne hab.1, fun e => hab.2 (f.map_adj_iff.mp e)⟩⟩
    exact h.map g
  have full (x y : V) (h : ¬ r.r x y) : G.Adj x y := by
    by_contra ha
    have hn : x ≠ y := fun he => h (he ▸ r.refl x)
    exact h ((G.compl_adj x y).mpr ⟨hn,ha⟩).reachable
  obtain ⟨a,b,ne,na⟩ := hn
  refine ⟨⟨r, ?_, ?_, ⟨a,b,ne,((G.compl_adj a b).mpr ⟨ne,na⟩).reachable⟩, ?_⟩⟩
  · intro f x y
    change Gᶜ.Reachable x y ↔ Gᶜ.Reachable (f x) (f y)
    exact ⟨act f x y, fun h => by simpa using act f.symm _ _ h⟩
  · intro x y z xy xz
    exact iff_of_true (full _ _ xz) (full _ _ fun yz => xz (r.trans xy yz))
  · by_contra! bad
    exact hd bad

private lemma quotient_graph (B : Blocks G) (hc : G.Preconnected) (ht : IsVertexTransitive G) :
    ∃ Q : SimpleGraph (Quotient B.s), Q.Preconnected ∧ IsVertexTransitive Q ∧
    ∀ x y, Q.Adj (Quotient.mk B.s x) (Quotient.mk B.s y) ↔ ¬ B.s.r x y ∧ G.Adj x y := by
  let π := Quotient.mk B.s
  let Q := G.comap (Quotient.out : Quotient B.s → V)
  have spec (x y : V) : Q.Adj (π x) (π y) ↔ ¬ B.s.r x y ∧ G.Adj x y := by
    by_cases h : B.s.r x y
    · have e : π x = π y := Quotient.sound h
      simp [e,h]
    have hx : B.s.r x (π x).out := Quotient.exact (Quotient.out_eq (π x)).symm
    have hy : B.s.r y (π y).out := Quotient.exact (Quotient.out_eq (π y)).symm
    have hr : ¬ B.s.r y (π x).out := fun k => h (B.s.trans hx (B.s.symm k))
    change G.Adj (π x).out (π y).out ↔ _
    rw [and_iff_right h, B.uniform x _ y hx h, adj_comm, adj_comm (u := (π x).out) (v := y)]
    exact (B.uniform y _ _ hy hr).symm
  refine ⟨Q, ?_, ?_, spec⟩
  · intro a b
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective a
    obtain ⟨y,rfl⟩ := Quotient.mk_surjective b
    have path := (reachable_iff_reflTransGen x y).mp (hc x y)
    induction path with
    | refl => exact Reachable.refl _
    | @tail y z _ e ih =>
      by_cases h : B.s.r y z
      · rw [← Quotient.sound h]
        exact ih
      · exact ih.trans ((spec y z).mpr ⟨h,e⟩).reachable
  · intro a b
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective a
    obtain ⟨y,rfl⟩ := Quotient.mk_surjective b
    obtain ⟨f,hf⟩ := ht x y
    let e := Quotient.congr (ra := B.s) (rb := B.s) f.toEquiv (B.inv f)
    have adj : ∀ {u v}, Q.Adj (e u) (e v) ↔ Q.Adj u v := by
      intro u v
      obtain ⟨i,rfl⟩ := Quotient.mk_surjective u
      obtain ⟨j,rfl⟩ := Quotient.mk_surjective v
      change Q.Adj (π (f i)) (π (f j)) ↔ Q.Adj (π i) (π j)
      rw [spec, spec, ← B.inv f i j, f.map_adj_iff]
    exact ⟨⟨e,adj⟩, show π (f x) = π y by rw [hf]⟩

private lemma passes {W I : Type} [DecidableEq W] {Q : SimpleGraph W}
    (hc : Q.Preconnected) (ht : IsVertexTransitive Q) (nt : ∃ x y : W, x ≠ y)
    (path : ∃ a b, ∃ p : Q.Walk a b, p.IsHamiltonian)
    (f : I → W → V) (hf : ∀ i j x y, f i x = f j y → i = j ∧ x = y)
    (step : ∀ i j x y, Q.Adj x y → G.Adj (f i x) (f j y))
    (S : Finset I) (hs : S.Nonempty) :
    ∃ a b, ∃ p : G.Walk a b, p.IsPath ∧ ∀ v, v ∈ p.support ↔ ∃ i ∈ S, ∃ x, f i x = v := by
  obtain ⟨u,v,p,hp⟩ := path
  have one (i : I) (a : W) : ∃ b, ∃ q : G.Walk (f i a) b, q.IsPath ∧
      ∀ z, z ∈ q.support ↔ ∃ x, f i x = z := by
    obtain ⟨e,he⟩ := ht u a
    subst a
    let g : Q →g G := ⟨fun x => f i (e x), fun h => step i i _ _ (e.map_adj_iff.mpr h)⟩
    refine ⟨_, p.map g, hp.isPath.map (f := g) (fun x y h => e.injective (hf i i _ _ h).2), ?_⟩
    intro z
    rw [Walk.support_map,List.mem_map]
    constructor
    · rintro ⟨x,_,rfl⟩
      exact ⟨e x,rfl⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := e.surjective x
      exact ⟨y,hp.mem_support _,rfl⟩
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert i S hi ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨a,b,q,hq,hmem⟩ := ih hn
      obtain ⟨j,hj,x,hx⟩ := (hmem b).mp q.end_mem_support
      obtain ⟨y,hy⟩ : ∃ y, y ≠ x := by
        obtain ⟨c,d,ne⟩ := nt
        by_cases h : c = x
        · exact ⟨d, h ▸ ne.symm⟩
        exact ⟨c,h⟩
      obtain ⟨t,ht'⟩ : ∃ t, Q.Adj x t := by
        obtain ⟨w⟩ := hc x y
        cases w with
        | nil => exact (hy rfl).elim
        | cons e _ => exact ⟨_,e⟩
      obtain ⟨d,r,hr,hrmem⟩ := one i t
      have edge : G.Adj b (f i t) := hx ▸ step j i _ _ ht'
      let w := q.append (Walk.cons edge r)
      have sup : w.support = q.support ++ r.support := by simp [w, Walk.support_append]
      refine ⟨a,d,w,Walk.IsPath.mk' ?_,?_⟩
      · rw [sup,List.nodup_append]
        refine ⟨hq.support_nodup,hr.support_nodup,?_⟩
        intro z hz l hl he
        obtain ⟨k,hk,s,hs'⟩ := (hmem z).mp hz
        obtain ⟨m,hm⟩ := (hrmem l).mp hl
        have eq := (hf i k m s (hm.trans (he.symm.trans hs'.symm))).1
        exact hi (eq.symm ▸ hk)
      · intro z
        rw [sup,List.mem_append,hmem,hrmem,Finset.exists_mem_insert]
        exact or_comm
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      obtain ⟨b,q,hq,hm⟩ := one i u
      exact ⟨_,b,q,hq,fun z => by simpa using hm z⟩

private lemma lift_quotient [Fintype V] [DecidableEq V] (B : Blocks G)
    (ht : IsVertexTransitive G) (v : V) (Q : SimpleGraph (Quotient B.s))
    [DecidableEq (Quotient B.s)] (hc : Q.Preconnected) (htq : IsVertexTransitive Q)
    (spec : ∀ x y, Q.Adj (Quotient.mk B.s x) (Quotient.mk B.s y) ↔ ¬ B.s.r x y ∧ G.Adj x y)
    (path : ∃ a b, ∃ p : Q.Walk a b, p.IsHamiltonian) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian := by
  let π := Quotient.mk B.s
  let I := {x : V // π x = π v}
  have equal (w : Quotient B.s) : Nonempty (I ≃ {x : V // π x = w}) := by
    obtain ⟨u,rfl⟩ := Quotient.mk_surjective w
    obtain ⟨e,he⟩ := ht v u
    refine ⟨e.toEquiv.subtypeEquiv ?_⟩
    intro x
    change π x = π v ↔ π (e x) = π u
    rw [← he, Quotient.eq, Quotient.eq]
    exact B.inv e x v
  let E (w : Quotient B.s) := (equal w).some
  let f (i : I) (w : Quotient B.s) := (E w i).val
  have proj (i w) : π (f i w) = w := (E w i).property
  have inj (i j : I) (x y) (h : f i x = f j y) : i = j ∧ x = y := by
    have eq : x = y := (proj i x).symm.trans ((congrArg π h).trans (proj j y))
    subst y
    exact ⟨(E x).injective (Subtype.ext h),rfl⟩
  have step (i j : I) (x y) (h : Q.Adj x y) : G.Adj (f i x) (f j y) := by
    apply ((spec _ _).mp ?_).2
    change Q.Adj (π (f i x)) (π (f j y))
    rwa [proj,proj]
  obtain ⟨x,y,h⟩ := B.split
  have nt : ∃ a b : Quotient B.s, a ≠ b := ⟨π x,π y,fun e => h (Quotient.exact e)⟩
  have hn : (Finset.univ : Finset I).Nonempty := ⟨⟨v,rfl⟩,Finset.mem_univ _⟩
  obtain ⟨a,b,p,hp,hm⟩ := passes hc htq nt path f inj step _ hn
  refine ⟨a,b,p,hp.isHamiltonian_of_mem fun z => (hm z).mpr ?_⟩
  obtain ⟨i,hi⟩ := (E (π z)).surjective ⟨z,rfl⟩
  exact ⟨i,Finset.mem_univ _,π z,congrArg Subtype.val hi⟩

private lemma complete_case [Fintype V] [DecidableEq V] (v : V)
    (h : ∀ x y, x ≠ y → G.Adj x y) : ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have aux (S : Finset V) (hs : S.Nonempty) :
      ∃ a b, ∃ p : G.Walk a b, p.IsPath ∧ ∀ x, x ∈ p.support ↔ x ∈ S := by
    induction S using Finset.induction_on with
    | empty => simp at hs
    | @insert i S hi ih =>
      by_cases hn : S.Nonempty
      · obtain ⟨a,b,p,hp,hm⟩ := ih hn
        have na : i ≠ a := fun e => hi (e.symm ▸ (hm a).mp p.start_mem_support)
        refine ⟨i,b,Walk.cons (h i a na) p,Walk.IsPath.mk' ?_,?_⟩
        · rw [Walk.support_cons, List.nodup_cons,hm]
          exact ⟨hi,hp.support_nodup⟩
        · intro x
          rw [Walk.support_cons,List.mem_cons,Finset.mem_insert,hm]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
        exact ⟨i,i,Walk.nil,Walk.IsPath.mk' (by simp),by simp⟩
  obtain ⟨a,b,p,hp,hm⟩ := aux Finset.univ ⟨v,Finset.mem_univ _⟩
  exact ⟨a,b,p,hp.isHamiltonian_of_mem fun x => (hm x).mpr (Finset.mem_univ _)⟩

/-- The triangle-free case with no proper module containing two vertices. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Preconnected → Nonempty V → IsVertexTransitive G → Gᶜ.Preconnected →
    (∀ A : Set V, A ≠ Set.univ →
      (∀ z ∉ A, ∀ x ∈ A, ∀ y ∈ A, G.Adj z x ↔ G.Adj z y) → A.Subsingleton) →
    G.CliqueFree 3 → ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian

/-- The case with triangles and no proper module containing two vertices. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Preconnected → Nonempty V → IsVertexTransitive G → Gᶜ.Preconnected →
    (∀ A : Set V, A ≠ Set.univ →
      (∀ z ∉ A, ∀ x ∈ A, ∀ y ∈ A, G.Adj z x ↔ G.Adj z y) → A.Subsingleton) →
    ¬ G.CliqueFree 3 → ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main : H1 → H2 → type_of% @OMA.S_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs.main := by
  intro h1 h2
  suffices total : ∀ n : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = n → G.Preconnected → Nonempty V → IsVertexTransitive G →
      ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian by
    intro V _ _ G
    exact total _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G hn hc hv ht
    obtain ⟨v⟩ := hv
    have descend (B : Blocks G) : ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian := by
      let : Fintype (Quotient B.s) := Fintype.ofSurjective _ (Quotient.mk_surjective (s := B.s))
      have lt : Fintype.card (Quotient B.s) < n := by
        rw [← hn]
        apply Fintype.card_lt_of_surjective_not_injective (Quotient.mk B.s) Quotient.mk_surjective
        obtain ⟨x,y,hxy,h⟩ := B.merge
        exact fun inj => hxy (inj (Quotient.sound h))
      obtain ⟨Q,c,t,s⟩ := quotient_graph B hc ht
      exact lift_quotient B ht v Q c t s (ih _ lt Q rfl c ⟨Quotient.mk B.s v⟩ t)
    by_cases hd : Gᶜ.Preconnected
    · by_cases hm : ∃ x y : V, x ≠ y ∧ Together G x y
      · exact descend (of_module hc hd hm).some
      have prime : ∀ A : Set V, A ≠ Set.univ → UniformSet G A → A.Subsingleton := by
        intro A ha hu x hx y hy
        exact by_contradiction fun he => hm ⟨x,y,he,A,ha,hu,hx,hy⟩
      by_cases tri : G.CliqueFree 3
      · exact h1 G hc ⟨v⟩ ht hd prime tri
      · exact h2 G hc ⟨v⟩ ht hd prime tri
    · by_cases full : ∀ x y, x ≠ y → G.Adj x y
      · exact complete_case v full
      push Not at full
      exact descend (of_compl hd full).some

end OMA.R_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs_R4
