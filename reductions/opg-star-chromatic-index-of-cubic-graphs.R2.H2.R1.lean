import OMAReductions.R_opg_star_chromatic_index_of_cubic_graphs_R2

/-!
# Separators in the line graph of a cubic multigraph

Use the six colors on the edges themselves. A trace at a separator edge p
records which neighbors x already have another neighbor with the color of p.
Such an x forbids its own color on the other side at p. These local tests in
both directions suffice even when two consecutive edges lie in the separator.

At a single separating edge the two palettes around it can always be made
disjoint by a permutation fixing its color, since together they use at most
four slots. Thus a smallest obstruction has no separator of size zero or one.
Only the trace problem for a pair and the case of connectivity at least three
remain. All subproblems use subsets of the original edge set.
-/

namespace OMA.R_opg_star_chromatic_index_of_cubic_graphs_R2_H2_R1

open Finset OMA.S_opg_star_chromatic_index_of_cubic_graphs
open scoped Classical


variable {E : Type} [DecidableEq E] (R : E → E → Prop)

/-- The two end pairs of an alternating sequence cannot both repeat.
The inequalities exclude immediate returns. -/
private def Good (S : Finset E) (f : E → Fin 6) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, R x y → f x ≠ f y) ∧
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    R a b → R b c → R c d → a ≠ c → b ≠ d → f a = f c → f b ≠ f d

/-- Every adjacency of the union is covered by one of the two sides. -/
private def Split (S A B : Finset E) : Prop :=
  A ∪ B = S ∧ A ⊂ S ∧ B ⊂ S ∧
  ∀ x ∈ S, ∀ y ∈ S, R x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)

private def Across (A B : Finset E) (f g : E → Fin 6) : Prop :=
  ∀ p ∈ A ∩ B, ∀ x ∈ A, R x p →
    (∃ a ∈ A, a ≠ p ∧ R a x ∧ f a = f p) →
    ∀ y ∈ B, y ≠ x → R p y → g y ≠ f x

variable {R} {S A B : Finset E} {f g : E → Fin 6}

omit [DecidableEq E] in
private lemma permute (h : Good R S f) (π : Equiv.Perm (Fin 6)) :
    Good R S (π ∘ f) := by
  refine ⟨fun x hx y hy hxy h' => h.1 x hx y hy hxy (π.injective h'), ?_⟩
  intro a ha b hb c hc d hd hab hbc hcd hac hbd he he'
  exact h.2 a ha b hb c hc d hd hab hbc hcd hac hbd (π.injective he) (π.injective he')

private lemma glue (sym : ∀ {x y}, R x y → R y x)
    (sep : Split R S A B) (hf : Good R A f) (hg : Good R B g)
    (eq : ∀ p ∈ A ∩ B, f p = g p) (ab : Across R A B f g) (ba : Across R B A g f) :
    ∃ h, Good R S h := by
  let h : E → Fin 6 := fun x => if x ∈ A then f x else g x
  have left (x) (hx : x ∈ A) : h x = f x := if_pos hx
  have right (x) (hx : x ∈ B) : h x = g x := by
    by_cases ha : x ∈ A
    · exact (left x ha).trans (eq x (mem_inter.mpr ⟨ha,hx⟩))
    · exact if_neg ha
  refine ⟨h, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases sep.2.2.2 x hx y hy hxy with ⟨u,v⟩ | ⟨u,v⟩
    · rw [left x u, left y v]
      exact hf.1 x u y v hxy
    · rw [right x u, right y v]
      exact hg.1 x u y v hxy
  · intro a ha b hb c hc d hd rab rbc rcd ac bd eac ebd
    rcases sep.2.2.2 a ha b hb rab with ⟨aa,bb⟩ | ⟨aa,bb⟩ <;>
      rcases sep.2.2.2 c hc d hd rcd with ⟨cc,dd⟩ | ⟨cc,dd⟩
    · rw [left a aa, left c cc] at eac
      rw [left b bb, left d dd] at ebd
      exact hf.2 a aa b bb c cc d dd rab rbc rcd ac bd eac ebd
    · rcases sep.2.2.2 b hb c hc rbc with ⟨_,ca⟩ | ⟨br,_⟩
      · rw [left a aa, left c ca] at eac
        rw [left b bb, right d dd] at ebd
        exact ab c (mem_inter.mpr ⟨ca,cc⟩) b bb rbc ⟨a,aa,ac,rab,eac⟩ d dd bd.symm rcd ebd.symm
      · rw [left a aa, right c cc] at eac
        rw [right b br, right d dd] at ebd
        exact ba b (mem_inter.mpr ⟨br,bb⟩) c cc (sym rbc)
          ⟨d,dd,bd.symm,sym rcd,ebd.symm⟩ a aa ac (sym rab) eac
    · rcases sep.2.2.2 b hb c hc rbc with ⟨br,_⟩ | ⟨_,ca⟩
      · rw [right a aa, left c cc] at eac
        rw [left b br, left d dd] at ebd
        exact ab b (mem_inter.mpr ⟨br,bb⟩) c cc (sym rbc)
          ⟨d,dd,bd.symm,sym rcd,ebd.symm⟩ a aa ac (sym rab) eac
      · rw [right a aa, right c ca] at eac
        rw [right b bb, left d dd] at ebd
        exact ba c (mem_inter.mpr ⟨ca,cc⟩) b bb rbc ⟨a,aa,ac,rab,eac⟩ d dd bd.symm rcd ebd.symm
    · rw [right a aa, right c cc] at eac
      rw [right b bb, right d dd] at ebd
      exact hg.2 a aa b bb c cc d dd rab rbc rcd ac bd eac ebd

private lemma separateColors (X Y : Finset (Fin 6)) (p q : Fin 6)
    (hp : p ∉ X) (hq : q ∉ Y) (size : X.card + Y.card ≤ 5) :
    ∃ π : Equiv.Perm (Fin 6), π q = p ∧ ∀ y ∈ Y, π y ∉ X := by
  let σ := Equiv.swap q p
  have sq : σ q = p := Equiv.swap_apply_left _ _
  have hs : (Y.image σ).card = Y.card := card_image_of_injective _ σ.injective
  have ht : (Y.image σ).card ≤ (insert p X)ᶜ.card := by
    rw [hs, card_compl, card_insert_of_notMem hp]
    change Y.card ≤ 6 - (X.card + 1)
    omega
  obtain ⟨Z, hz, hz'⟩ := exists_subset_card_eq ht
  let e : ↥(Y.image σ) ≃ ↥Z := Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hz'])
  let τ := e.extendSubtype
  have sub (x) (hx : x ∈ Y.image σ) : τ x ∈ (insert p X)ᶜ := by
    rw [show τ x = (e ⟨x,hx⟩).val from Equiv.extendSubtype_apply_of_mem e x hx]
    exact hz (e ⟨x,hx⟩).property
  let ρ := Equiv.swap (τ p) p
  refine ⟨(σ.trans τ).trans ρ, ?_, ?_⟩
  · change ρ (τ (σ q)) = p
    rw [sq]
    exact Equiv.swap_apply_left _ _
  · intro y hy
    have h := mem_compl.mp (sub (σ y) (mem_image_of_mem σ hy))
    have neq : τ (σ y) ≠ τ p := fun he => hq (σ.injective ((τ.injective he).trans sq.symm) ▸ hy)
    change Equiv.swap (τ p) p (τ (σ y)) ∉ X
    rw [Equiv.swap_apply_of_ne_of_ne neq (fun h' => h (mem_insert.mpr (Or.inl h')))]
    exact fun hx => h (mem_insert_of_mem hx)

private lemma smallCut (sym : ∀ {x y}, R x y → R y x)
    (irr : ∀ x, ¬R x x) (deg : ∀ p, (S.filter (R p)).card ≤ 4)
    (sep : Split R S A B) (size : (A ∩ B).card ≤ 1)
    (hf : Good R A f) (hg : Good R B g) : ∃ h, Good R S h := by
  by_cases h : (A ∩ B).Nonempty
  · obtain ⟨p,hp⟩ := h
    have only := fun z hz => card_le_one.mp size z hz p hp
    obtain ⟨pa,pb⟩ := mem_inter.mp hp
    let L := A.filter (R p)
    let D := B.filter (R p)
    have dis : Disjoint L D := by
      refine disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨xa,rx⟩ := mem_filter.mp hx
      have xp := only x (mem_inter.mpr ⟨xa,(mem_filter.mp hy).1⟩)
      exact irr p (xp ▸ rx)
    have bound : L.card + D.card ≤ 4 := by
      rw [← card_union_of_disjoint dis]
      unfold L D
      rw [← filter_union, sep.1]
      exact deg p
    have nf : f p ∉ L.image f := by
      intro hh
      obtain ⟨x,hx,he⟩ := mem_image.mp hh
      obtain ⟨ha,hr⟩ := mem_filter.mp hx
      exact hf.1 p pa x ha hr he.symm
    have ng : g p ∉ D.image g := by
      intro hh
      obtain ⟨x,hx,he⟩ := mem_image.mp hh
      obtain ⟨hb,hr⟩ := mem_filter.mp hx
      exact hg.1 p pb x hb hr he.symm
    obtain ⟨π,fix,away⟩ := separateColors _ _ _ _ nf ng
      ((Nat.add_le_add card_image_le card_image_le).trans (bound.trans (by decide)))
    have diff (x) (hx : x ∈ A) (rx : R p x) (y) (hy : y ∈ B) (ry : R p y) :
        π (g y) ≠ f x := by
      intro he
      apply away (g y) (mem_image_of_mem g (show y ∈ D from mem_filter.mpr ⟨hy,ry⟩))
      rw [he]
      exact mem_image_of_mem f (show x ∈ L from mem_filter.mpr ⟨hx,rx⟩)
    refine glue sym sep hf (permute hg π) ?_ ?_ ?_
    · intro z hz
      rw [only z hz]
      exact fix.symm
    · intro z hz x hx rx _ y hy _ ry
      rw [only z hz] at rx ry
      exact diff x hx (sym rx) y hy ry
    · intro z hz x hx rx _ y hy _ ry
      rw [only z (by rwa [inter_comm])] at rx ry
      exact (diff y hy ry x hx (sym rx)).symm
  · refine glue sym sep hf hg (fun x hx => (h ⟨x,hx⟩).elim)
      (fun x hx => (h ⟨x,hx⟩).elim) ?_
    intro x hx
    exact (h ⟨x,by rwa [inter_comm]⟩).elim

private lemma tiny (irr : ∀ x, ¬ R x x) (hs : S.card ≤ 6) : ∃ h, Good R S h := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin 6) by simpa using hs)
  let f := fun x : E => if hx : x ∈ S then e ⟨x,hx⟩ else (0 : Fin 6)
  have inj (x) (hx : x ∈ S) (y) (hy : y ∈ S) (eq : f x = f y) : x = y := by
    simp only [f, dif_pos hx, dif_pos hy] at eq
    exact congrArg Subtype.val (e.injective eq)
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy r eq
    exact irr y (inj x hx y hy eq ▸ r)
  · intro a ha b _ c hc d _ _ _ _ ne _ eq
    exact (ne (inj a ha c hc eq)).elim

variable {n m : ℕ} (G : Graph (Fin n) (Fin m))

private def Touch (e f : G.edgeSet) : Prop :=
  e ≠ f ∧ ∃ v, G.Inc e.val v ∧ G.Inc f.val v

private lemma touch_sym {x y : G.edgeSet} (h : Touch G x y) : Touch G y x := by
  obtain ⟨ne,v,hx,hy⟩ := h
  exact ⟨ne.symm,v,hy,hx⟩

private lemma degree_bound (hd : ∀ v, (G.incidenceSet v).ncard = 3)
    (S : Finset G.edgeSet) (p : G.edgeSet) : (S.filter (Touch G p)).card ≤ 4 := by
  obtain ⟨u,v,hl⟩ := Graph.exists_isLink_of_mem_edgeSet p.property
  let D (x : Fin n) := G.incidenceSet x \ {p.val}
  have count (x) (hx : G.Inc p.val x) : (D x).ncard = 2 := by
    unfold D
    rw [Set.ncard_sdiff_singleton_of_mem ((Graph.mem_incidenceSet x p.val).mpr hx),hd]
  let U := S.filter (Touch G p)
  have sub : Subtype.val '' (U : Set G.edgeSet) ⊆ D u ∪ D v := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨ne,x,⟨z,hz⟩,hxy⟩ := (mem_filter.mp hy).2
    have mem : y.val ∈ D x :=
      ⟨(Graph.mem_incidenceSet _ _).mpr hxy, fun h => ne (Subtype.ext (Eq.symm h))⟩
    rcases hl.eq_and_eq_or_eq_and_eq hz with ⟨rfl,_⟩ | ⟨_,rfl⟩
    · exact Or.inl mem
    · exact Or.inr mem
  have b := (Set.ncard_le_ncard sub).trans (Set.ncard_union_le (D u) (D v))
  rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
    count u hl.inc_left, count v hl.inc_right] at b
  exact b

/-- A lower bound on separator size forces the same lower bound on degree. -/
private lemma lower (sym : ∀ {x y}, R x y → R y x)
    {k : ℕ} (hk : k < S.card) (cuts : ∀ A B, Split R S A B → k ≤ (A ∩ B).card)
    (x : E) (hx : x ∈ S) : k ≤ (S.filter (R x)).card := by
  by_contra! h
  let N := S.filter (R x)
  let A := insert x N
  let B := S.erase x
  have sub : A ⊆ S := insert_subset hx (filter_subset _ _)
  have small : A.card < S.card :=
    (card_insert_le _ _).trans_lt (lt_of_le_of_lt h hk)
  have cover (y) (hy : y ∈ S) (r : R x y) : y ∈ A :=
    mem_insert_of_mem (mem_filter.mpr ⟨hy,r⟩)
  have sep : Split R S A B := by
    refine ⟨Subset.antisymm (union_subset sub (erase_subset _ _)) ?_,
      ⟨sub,fun hi => small.not_ge (card_le_card hi)⟩, erase_ssubset hx, ?_⟩
    · intro y hy
      by_cases e : y = x
      · exact mem_union_left _ (mem_insert.mpr (Or.inl e))
      · exact mem_union_right _ (mem_erase.mpr ⟨e,hy⟩)
    · intro y hy z hz r
      by_cases e : y = x
      · subst y
        exact Or.inl ⟨mem_insert_self _ _,cover z hz r⟩
      by_cases d : z = x
      · subst z
        exact Or.inl ⟨cover y hy (sym r),mem_insert_self _ _⟩
      exact Or.inr ⟨mem_erase.mpr ⟨e,hy⟩,mem_erase.mpr ⟨d,hz⟩⟩
  have ss : A ∩ B ⊆ N := by
    intro y hy
    obtain ⟨ha,hb⟩ := mem_inter.mp hy
    exact (mem_insert.mp ha).resolve_left (mem_erase.mp hb).1
  exact h.not_ge ((cuts A B sep).trans (card_le_card ss))

/-- The case with no separator of size below three in the line graph.
Only sets for which all proper subsets work are needed. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)), G.Loopless →
    (∀ v, (G.incidenceSet v).ncard = 3) →
    let R (e f : G.edgeSet) := e ≠ f ∧ ∃ v, G.Inc e.val v ∧ G.Inc f.val v
    let good (U : Finset G.edgeSet) (f : G.edgeSet → Fin 6) :=
      (∀ x ∈ U, ∀ y ∈ U, R x y → f x ≠ f y) ∧
      ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
        R a b → R b c → R c d → a ≠ c → b ≠ d → f a = f c → f b ≠ f d
    let cut (T A B : Finset G.edgeSet) :=
      A ∪ B = T ∧ A ⊂ T ∧ B ⊂ T ∧
      ∀ x ∈ T, ∀ y ∈ T, R x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)
    ∀ S : Finset G.edgeSet, 7 ≤ S.card →
    (∀ T ⊂ S, ∃ f, good T f) →
    (∀ A B, cut S A B → 3 ≤ (A ∩ B).card) →
    (∀ x ∈ S, 3 ≤ (@Finset.filter _ (R x) (fun _ => Classical.propDecidable _) S).card) →
    ∃ f, good S f

/-- Matching the boundary traces on a smallest side of a two-vertex
separation of the line graph. Each side already has a coloring. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)), G.Loopless →
    (∀ v, (G.incidenceSet v).ncard = 3) →
    let R (e f : G.edgeSet) := e ≠ f ∧ ∃ v, G.Inc e.val v ∧ G.Inc f.val v
    let good (U : Finset G.edgeSet) (f : G.edgeSet → Fin 6) :=
      (∀ x ∈ U, ∀ y ∈ U, R x y → f x ≠ f y) ∧
      ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
        R a b → R b c → R c d → a ≠ c → b ≠ d → f a = f c → f b ≠ f d
    let cut (T A B : Finset G.edgeSet) :=
      A ∪ B = T ∧ A ⊂ T ∧ B ⊂ T ∧
      ∀ x ∈ T, ∀ y ∈ T, R x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)
    let across (A B : Finset G.edgeSet) (f g : G.edgeSet → Fin 6) :=
      ∀ p ∈ A ∩ B, ∀ x ∈ A, R x p →
        (∃ a ∈ A, a ≠ p ∧ R a x ∧ f a = f p) →
        ∀ y ∈ B, y ≠ x → R p y → g y ≠ f x
    ∀ S : Finset G.edgeSet, 7 ≤ S.card →
    (∀ T ⊂ S, ∃ f, good T f) →
    (∀ A B, cut S A B → 2 ≤ (A ∩ B).card) →
    (∀ x ∈ S, 2 ≤ (@Finset.filter _ (R x) (fun _ => Classical.propDecidable _) S).card) →
    ∀ A B, cut S A B → (A ∩ B).card = 2 →
    (∀ U W, cut S U W → (U ∩ W).card = 2 → A.card ≤ U.card) →
    ∃ f g, good A f ∧ good B g ∧
      (∀ p ∈ A ∩ B, f p = g p) ∧ across A B f g ∧ across B A g f

section

private theorem solve (h₁ : H1) (h₂ : H2) (hl : G.Loopless)
    (hd : ∀ v, (G.incidenceSet v).ncard = 3) (S : Finset G.edgeSet) :
    ∃ f, Good (Touch G) S f := by
  classical
  have irr : ∀ x, ¬Touch G x x := fun _ h => h.1 rfl
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.card ≤ 6
    · exact tiny irr hs
    have big : 7 ≤ S.card := by omega
    by_cases c : ∀ A B, Split (Touch G) S A B → 2 ≤ (A ∩ B).card
    · by_cases d : ∀ A B, Split (Touch G) S A B → 3 ≤ (A ∩ B).card
      · exact h₁ n m G hl hd S big ih d (lower (R := Touch G) (S := S) (k := 3) (touch_sym G) (by omega) d)
      push Not at d
      obtain ⟨A,B,sp,lt⟩ := d
      let F := S.powerset.filter fun U =>
        ∃ W, Split (Touch G) S U W ∧ (U ∩ W).card = 2
      have ne : F.Nonempty := ⟨A, mem_filter.mpr ⟨mem_powerset.mpr sp.2.1.1,
        B,sp,le_antisymm (Nat.le_of_lt_succ lt) (c A B sp)⟩⟩
      obtain ⟨U,u,minU⟩ := exists_min_image F card ne
      obtain ⟨W,sw,sz⟩ := (mem_filter.mp u).2
      obtain ⟨f,g,hf,hg,eq,ab,ba⟩ := h₂ n m G hl hd S big ih c
        (lower (R := Touch G) (S := S) (k := 2) (touch_sym G) (by omega) c) U W sw sz
        (fun X Y s e => minU X (mem_filter.mpr ⟨mem_powerset.mpr s.2.1.1,Y,s,e⟩))
      exact glue (touch_sym G) sw hf hg eq ab ba
    · push Not at c
      obtain ⟨A,B,sp,lt⟩ := c
      obtain ⟨f,hf⟩ := ih A sp.2.1
      obtain ⟨g,hg⟩ := ih B sp.2.2.1
      exact smallCut (touch_sym G) irr (degree_bound G hd S) sp (Nat.le_of_lt_succ lt) hf hg

private lemma three {e : Fin 4 → G.edgeSet} {c : G.edgeSet → Fin 6}
    (hc : Good (Touch G) univ c) (inj : Function.Injective e)
    (ab : Touch G (e 0) (e 1)) (bc : Touch G (e 1) (e 2)) (cd : Touch G (e 2) (e 3)) :
    3 ≤ (Set.range (c ∘ e)).ncard := by
  have ne := fun (i j : Fin 4) (h : Touch G (e i) (e j)) =>
    hc.1 _ (mem_univ _) _ (mem_univ _) h
  have mem (i) : c (e i) ∈ Set.range (c ∘ e) := ⟨i,rfl⟩
  apply (Set.two_lt_ncard_iff (Set.finite_range _)).mpr
  by_cases he : c (e 0) = c (e 2)
  · have h := hc.2 _ (mem_univ _) _ (mem_univ _) _ (mem_univ _) _ (mem_univ _)
      ab bc cd (inj.ne (by decide)) (inj.ne (by decide)) he
    exact ⟨_,_,_,mem 1,mem 2,mem 3,ne 1 2 bc,h,ne 2 3 cd⟩
  · exact ⟨_,_,_,mem 0,mem 1,mem 2,ne 0 1 ab,he,ne 1 2 bc⟩

end

theorem main : H1 → H2 → OMA.R_opg_star_chromatic_index_of_cubic_graphs_R2.H2 := by
  intro h₁ h₂ n m G _ hl hd
  obtain ⟨c,hc⟩ := solve G h₁ h₂ hl hd univ
  refine ⟨c,fun x y ne h => hc.1 x (mem_univ _) y (mem_univ _) ⟨ne,h⟩,?_,?_⟩
  · intro v e hv link
    have inj : Function.Injective e := by
      intro i j eq
      have h := link i
      rw [eq] at h
      rcases h.eq_and_eq_or_eq_and_eq (link j) with ⟨a,_⟩ | ⟨a,b⟩
      · exact Fin.ext (by simpa using congrArg Fin.val (hv a))
      · have ha := congrArg Fin.val (hv a)
        have hb := congrArg Fin.val (hv b)
        simp only [Fin.val_castSucc,Fin.val_succ] at ha hb
        omega
    exact three G hc inj
      ⟨inj.ne (by decide),v 1,(link 0).inc_right,(link 1).inc_left⟩
      ⟨inj.ne (by decide),v 2,(link 1).inc_right,(link 2).inc_left⟩
      ⟨inj.ne (by decide),v 3,(link 2).inc_right,(link 3).inc_left⟩
  · intro v e hv link
    have inj : Function.Injective e := by
      intro i j eq
      have h := link i
      rw [eq] at h
      rcases h.eq_and_eq_or_eq_and_eq (link j) with ⟨a,_⟩ | ⟨a,b⟩
      · exact hv a
      · have h' : j + 1 + 1 = j := by rw [← hv a,hv b]
        fin_cases j <;> simp at h'
    exact three G hc inj
      ⟨inj.ne (by decide),v 1,(link 0).inc_right,(link 1).inc_left⟩
      ⟨inj.ne (by decide),v 2,(link 1).inc_right,(link 2).inc_left⟩
      ⟨inj.ne (by decide),v 3,(link 2).inc_right,(link 3).inc_left⟩

end OMA.R_opg_star_chromatic_index_of_cubic_graphs_R2_H2_R1
