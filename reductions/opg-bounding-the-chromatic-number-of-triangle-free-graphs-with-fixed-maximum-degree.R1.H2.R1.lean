import OMAReductions.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R1

namespace OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R1_H2_R1

open SimpleGraph Finset


/-!
Removing a maximum independent set drops all degrees by one. The vertices
where the drop is insufficient have distinct private neighbors in that set.
Maximizing the degree sum in the choice of the set forces both endpoints
of each private edge to have maximum degree. Removing these exceptional
vertices as well drops the degree bound by two, saving a color by induction.

The two remaining problems concern recoloring the complement of the paired
vertices. On isolated pairs it suffices to avoid a common forced color.
In the interacting case delete from each exceptional vertex's list any
color forced on its partner, then color the exceptional graph from the lists.
-/

/-- The private pairs form an induced matching. -/
def H1 : Prop :=
  ∀ (p : ℕ), 3 ≤ p → p ≤ 262 → ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.CliqueFree 3 → G.maxDegree ≤ 2*p →
    ∀ (S P : Finset V) (t : V → V),
    (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) →
    (∀ T : Finset V, (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) → T.card ≤ S.card) →
    P = Sᶜ.filter (fun x => 2*p-1 ≤ (Sᶜ.filter (G.Adj x)).card) →
    P.Nonempty → Set.InjOn t P →
    (∀ x ∈ P, t x ∈ S ∧ G.degree x = 2*p ∧ G.degree (t x) = 2*p ∧
      ∀ y ∈ S, G.Adj x y ↔ y = t x) →
    (∃ c : V → Fin (p+1), ∀ x ∈ Sᶜ \ P, ∀ y ∈ Sᶜ \ P, G.Adj x y → c x ≠ c y) →
    (∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) →
    let B := (P ∪ P.image t)ᶜ
    let free (f : V → Fin (p+2)) (x : V) (i : Fin (p+2)) :=
      ∀ y ∈ B, G.Adj x y → i ≠ f y
    ∃ f : V → Fin (p+2), (∀ x ∈ B, ∀ y ∈ B, G.Adj x y → f x ≠ f y) ∧
      ∀ x ∈ P, ∃ i j, free f x i ∧ free f (t x) j ∧ i ≠ j

/-- Edges among the exceptional vertices impose additional list constraints. -/
def H2 : Prop :=
  ∀ (p : ℕ), 3 ≤ p → p ≤ 262 → ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.CliqueFree 3 → G.maxDegree ≤ 2*p →
    ∀ (S P : Finset V) (t : V → V),
    (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) →
    (∀ T : Finset V, (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) → T.card ≤ S.card) →
    P = Sᶜ.filter (fun x => 2*p-1 ≤ (Sᶜ.filter (G.Adj x)).card) →
    P.Nonempty → Set.InjOn t P →
    (∀ x ∈ P, t x ∈ S ∧ G.degree x = 2*p ∧ G.degree (t x) = 2*p ∧
      ∀ y ∈ S, G.Adj x y ↔ y = t x) →
    (∃ c : V → Fin (p+1), ∀ x ∈ Sᶜ \ P, ∀ y ∈ Sᶜ \ P, G.Adj x y → c x ≠ c y) →
    (∃ x ∈ P, ∃ y ∈ P, G.Adj x y) →
    let B := (P ∪ P.image t)ᶜ
    let free (f : V → Fin (p+2)) (x : V) (i : Fin (p+2)) :=
      ∀ y ∈ B, G.Adj x y → i ≠ f y
    ∃ f : V → Fin (p+2), (∀ x ∈ B, ∀ y ∈ B, G.Adj x y → f x ≠ f y) ∧
      ∃ g : V → Fin (p+2), (∀ x ∈ P, ∀ y ∈ P, G.Adj x y → g x ≠ g y) ∧
        ∀ x ∈ P, free f x (g x) ∧ ∃ j, free f (t x) j ∧ g x ≠ j

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma augment (G : SimpleGraph V) {S : Finset V}
    (hi : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (hm : ∀ T : Finset V, (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) → T.card ≤ S.card)
    (x : V) (hx : x ∉ S) : ∃ y ∈ S, G.Adj x y := by
  by_contra! hn
  have h := hm (insert x S) (by
    intro a ha b hb hab
    rcases mem_insert.mp ha with hax | ha' <;> rcases mem_insert.mp hb with hbx | hb' <;> subst_vars
    · exact G.irrefl hab
    · exact hn b hb' hab
    · exact hn a ha' hab.symm
    · exact hi a ha' b hb' hab)
  rw [card_insert_of_notMem hx] at h
  omega

private lemma privatePairs (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ)
    (htri : G.CliqueFree 3) (hd : G.maxDegree ≤ 2*p) :
    ∃ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) ∧
      (∀ T : Finset V, (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) → T.card ≤ S.card) ∧
      let P := Sᶜ.filter (fun x => 2*p-1 ≤ (Sᶜ.filter (G.Adj x)).card)
      ∃ t : V → V, Set.InjOn t P ∧
        ∀ x ∈ P, t x ∈ S ∧ G.degree x = 2*p ∧ G.degree (t x) = 2*p ∧
          ∀ y ∈ S, G.Adj x y ↔ y = t x := by
  classical
  let A := univ.filter (fun T : Finset V => ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y)
  obtain ⟨U, hu, hmax⟩ := exists_max_image A Finset.card ⟨∅, by simp [A]⟩
  obtain ⟨S, hs, hsum⟩ := exists_max_image (A.filter (fun T => T.card = U.card))
    (fun T => ∑ v ∈ T, G.degree v) ⟨U, mem_filter.mpr ⟨hu, rfl⟩⟩
  obtain ⟨hsA, he⟩ := mem_filter.mp hs
  have hi := (mem_filter.mp hsA).2
  have hm : ∀ T : Finset V, (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) → T.card ≤ S.card :=
    fun T hT => he.symm ▸ hmax T (mem_filter.mpr ⟨mem_univ _, hT⟩)
  refine ⟨S, hi, hm, ?_⟩
  intro P
  have ex : ∀ x, ∃ y, x ∈ P → y ∈ S ∧ G.Adj x y := by
    intro x
    by_cases hx : x ∈ P
    · obtain ⟨y, hy, ha⟩ := augment G hi hm x (mem_compl.mp (mem_filter.mp hx).1)
      exact ⟨y, fun _ => ⟨hy, ha⟩⟩
    · exact ⟨x, fun h => (hx h).elim⟩
  choose t ht using ex
  have spec (x : V) (hx : x ∈ P) : t x ∈ S ∧ G.degree x = 2*p ∧
      G.degree (t x) = 2*p ∧ ∀ y ∈ S, G.Adj x y ↔ y = t x := by
    obtain ⟨hsx, hl⟩ := mem_filter.mp hx
    obtain ⟨hts, htx⟩ := ht x hx
    have hpart : (S.filter (G.Adj x)).card + (Sᶜ.filter (G.Adj x)).card = G.degree x := by
      rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_compl_right),
        ← filter_union, union_compl]
      rw [← G.card_neighborFinset_eq_degree]
      congr 1
      ext v
      simp
    have hle := (G.degree_le_maxDegree x).trans hd
    have hp : t x ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨hts, htx⟩
    have hpos := card_pos.mpr (show (S.filter (G.Adj x)).Nonempty from ⟨_, hp⟩)
    have hone : (S.filter (G.Adj x)).card ≤ 1 := by omega
    have uniq : ∀ y ∈ S, G.Adj x y ↔ y = t x := by
      intro y hy
      exact ⟨fun ha => card_le_one.mp hone y (mem_filter.mpr ⟨hy, ha⟩) _ hp,
        fun h => h.symm ▸ htx⟩
    refine ⟨hts, by omega, ?_, uniq⟩
    have hn : x ∉ S.erase (t x) := fun h => mem_compl.mp hsx (mem_of_mem_erase h)
    have hnew : insert x (S.erase (t x)) ∈ A := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
      · exact G.irrefl hab
      · exact (mem_erase.mp hb).1 ((uniq b (mem_of_mem_erase hb)).mp hab)
      · exact (mem_erase.mp ha).1 ((uniq a (mem_of_mem_erase ha)).mp hab.symm)
      · exact hi a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab
    have hc : (insert x (S.erase (t x))).card = U.card := by
      rw [card_insert_of_notMem hn, card_erase_of_mem hts]
      have := card_pos.mpr (show S.Nonempty from ⟨_, hts⟩)
      omega
    have hsw := hsum _ (mem_filter.mpr ⟨hnew, hc⟩)
    rw [sum_insert hn, ← add_sum_erase S (fun v => G.degree v) hts] at hsw
    have := (G.degree_le_maxDegree (t x)).trans hd
    omega
  refine ⟨t, ?_, spec⟩
  intro x hx y hy heq
  by_contra hne
  have hxy : ¬ G.Adj x y :=
    OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R1.not_adj_of_triangleFree htri
      (ht x hx).2.symm (heq.symm ▸ (ht y hy).2.symm : G.Adj (t x) y)
  let T := insert x (S.erase (t x))
  have hxn : x ∉ S := mem_compl.mp (mem_filter.mp hx).1
  have hyn : y ∉ S := mem_compl.mp (mem_filter.mp hy).1
  have htx := (ht x hx).1
  have hT : T.card = S.card := by
    unfold T
    rw [card_insert_of_notMem (fun h => hxn (mem_of_mem_erase h)),
      card_erase_of_mem htx]
    have := card_pos.mpr (show S.Nonempty from ⟨_, htx⟩)
    omega
  have hTi : ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b := by
    intro a ha b hb hab
    have hu := (spec x hx).2.2.2
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
    · exact G.irrefl hab
    · exact (mem_erase.mp hb).1 ((hu b (mem_of_mem_erase hb)).mp hab)
    · exact (mem_erase.mp ha).1 ((hu a (mem_of_mem_erase ha)).mp hab.symm)
    · exact hi a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab
  have hyt : y ∉ T := fun h => (mem_insert.mp h).elim (Ne.symm hne) (fun h' => hyn (mem_of_mem_erase h'))
  obtain ⟨z, hz, haz⟩ := augment G hTi (fun A h => (hm A h).trans_eq hT.symm) y hyt
  rcases mem_insert.mp hz with rfl | hz
  · exact hxy haz.symm
  · exact (mem_erase.mp hz).1 ((((spec y hy).2.2.2 z (mem_of_mem_erase hz)).mp haz).trans heq.symm)

private lemma assemble {q : ℕ} (G : SimpleGraph V) (S P : Finset V) (t : V → V)
    (hi : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (hout : ∀ x ∈ P, x ∉ S) (hinj : Set.InjOn t P)
    (ht : ∀ x ∈ P, t x ∈ S ∧ ∀ y ∈ S, G.Adj x y → y = t x)
    (f g j : V → Fin q)
    (hg : ∀ x ∈ P, ∀ y ∈ P, G.Adj x y → g x ≠ g y)
    (hne : ∀ x ∈ P, g x ≠ j x)
    (hf : ∀ x ∈ (P ∪ P.image t)ᶜ, ∀ y ∈ (P ∪ P.image t)ᶜ, G.Adj x y → f x ≠ f y)
    (hfree : ∀ x ∈ P, ∀ y ∈ (P ∪ P.image t)ᶜ,
      (G.Adj x y → g x ≠ f y) ∧ (G.Adj (t x) y → j x ≠ f y)) :
    G.Colorable q := by
  classical
  let B := (P ∪ P.image t)ᶜ
  let c := fun v => if v ∈ P then g v else
    if h : ∃ x ∈ P, t x = v then j h.choose else f v
  have cg (x : V) (hx : x ∈ P) : c x = g x := by simp [c, hx]
  have cj (x : V) (hx : x ∈ P) : c (t x) = j x := by
    have hn : t x ∉ P := fun h => hout _ h (ht x hx).1
    have he : ∃ z ∈ P, t z = t x := ⟨x, hx, rfl⟩
    unfold c
    rw [if_neg hn, dif_pos he, hinj he.choose_spec.1 hx he.choose_spec.2]
  have cf (x : V) (hx : x ∈ B) : c x = f x := by
    have hn := mem_compl.mp hx
    have hp : x ∉ P := fun h => hn (mem_union_left _ h)
    have he : ¬ ∃ z ∈ P, t z = x := fun h => hn (mem_union_right _ (mem_image.mpr h))
    unfold c
    rw [if_neg hp, dif_neg he]
  have casesV (x : V) : x ∈ B ∨ x ∈ P ∨ ∃ z ∈ P, t z = x := by
    by_cases h : x ∈ P ∪ P.image t
    · exact .inr ((mem_union.mp h).imp_right mem_image.mp)
    · exact .inl (mem_compl.mpr h)
  have cross (x : V) (hx : x ∈ P) (y : V) (hy : y ∈ P) (ha : G.Adj x (t y)) :
      c x ≠ c (t y) := by
    have e : y = x := hinj hy hx ((ht x hx).2 _ (ht y hy).1 ha)
    subst y
    rw [cg x hx, cj x hx]
    exact hne x hx
  have base (x : V) (hx : x ∈ B) (y : V) (ha : G.Adj y x) : c y ≠ c x := by
    rw [cf x hx]
    rcases casesV y with hy | hy | ⟨z, hz, rfl⟩
    · rw [cf y hy]
      exact hf y hy x hx ha
    · rw [cg y hy]
      exact (hfree y hy x hx).1 ha
    · rw [cj z hz]
      exact (hfree z hz x hx).2 ha
  refine ⟨Coloring.mk c ?_⟩
  intro x y ha
  rcases casesV x with hx | hx | ⟨a, haP, rfl⟩
  · exact (base x hx y ha.symm).symm
  · rcases casesV y with hy | hy | ⟨b, hbP, rfl⟩
    · exact base y hy x ha
    · rw [cg x hx, cg y hy]
      exact hg x hx y hy ha
    · exact cross x hx b hbP ha
  · rcases casesV y with hy | hy | ⟨b, hbP, rfl⟩
    · exact base y hy _ ha
    · exact (cross y hy a haP ha.symm).symm
    · exact (hi _ (ht a haP).1 _ (ht b hbP).1 ha).elim

private lemma residual (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ)
    (htri : G.CliqueFree 3) (S : Finset V)
    (ih : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.CliqueFree 3 → H.maxDegree ≤ 2*p → H.Colorable (p+2)) :
    let P := Sᶜ.filter (fun x => 2*(p+1)-1 ≤ (Sᶜ.filter (G.Adj x)).card)
    ∃ c : V → Fin (p+2), ∀ x ∈ Sᶜ \ P, ∀ y ∈ Sᶜ \ P, G.Adj x y → c x ≠ c y := by
  classical
  intro P
  let R := Sᶜ \ P
  let H := G.induce (R : Set V)
  have hcf : H.CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, d, hab, had, hbd, _⟩ := is3Clique_iff.mp hs
    exact OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R1.not_adj_of_triangleFree htri
      (show G.Adj a.val b.val from hab) (show G.Adj a.val d.val from had) hbd
  have hd : H.maxDegree ≤ 2*p := by
    apply OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R1.maxDegree_le_of_forall_degree_le
    intro x
    obtain ⟨hx, hn⟩ := mem_sdiff.mp (show x.val ∈ R from x.property)
    have hl : (Sᶜ.filter (G.Adj x.val)).card < 2*(p+1)-1 :=
      lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hx, h⟩)
    have hle : H.degree x ≤ (Sᶜ.filter (G.Adj x.val)).card := by
      rw [← H.card_neighborFinset_eq_degree]
      apply card_le_card_of_injOn (fun v => v.val)
      · intro v hv
        exact mem_filter.mpr ⟨(mem_sdiff.mp (show v.val ∈ R from v.property)).1,
          (H.mem_neighborFinset x v).mp hv⟩
      · exact Subtype.val_injective.injOn
    omega
  obtain ⟨c⟩ := ih _ H hcf hd
  refine ⟨fun x => if h : x ∈ R then c ⟨x, h⟩ else 0, ?_⟩
  intro x hx y hy ha
  simp only [R, dif_pos hx, dif_pos hy]
  exact c.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) ha

private theorem evenBound (h1 : H1) (h2 : H2) (n : ℕ) (hn : n+2 ≤ 262) :
    ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
      G.CliqueFree 3 → G.maxDegree ≤ 2*(n+2) → G.Colorable (n+2+2) := by
  induction n with
  | zero =>
    intro W _ _ G _ htri hd
    exact OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R1.triangleFree_colorable_of_maxDegree_le
      G htri (by decide) hd
  | succ n ih =>
    intro W _ _ G _ htri hd
    classical
    let p := n+2
    obtain ⟨S, hi, hm, hpairs⟩ := privatePairs G (p+1) htri hd
    let P := Sᶜ.filter (fun x => 2*(p+1)-1 ≤ (Sᶜ.filter (G.Adj x)).card)
    obtain ⟨t, hinj, ht⟩ := hpairs
    have hc := residual G p htri S (ih (by omega))
    by_cases hP : P.Nonempty
    · have hout : ∀ x ∈ P, x ∉ S := fun x hx => mem_compl.mp (mem_filter.mp hx).1
      have hmate : ∀ x ∈ P, t x ∈ S ∧ ∀ y ∈ S, G.Adj x y → y = t x :=
        fun x hx => ⟨(ht x hx).1, fun y hy => ((ht x hx).2.2.2 y hy).mp⟩
      by_cases hed : ∃ x ∈ P, ∃ y ∈ P, G.Adj x y
      · obtain ⟨f, hf, g, hg, hl⟩ :=
          h2 (p+1) (by omega) hn W G htri hd S P t hi hm rfl hP hinj ht hc hed
        have hj : ∀ x, ∃ j, x ∈ P →
            (∀ y ∈ (P ∪ P.image t)ᶜ, G.Adj (t x) y → j ≠ f y) ∧ g x ≠ j := by
          intro x
          by_cases hx : x ∈ P
          · obtain ⟨j, hj⟩ := (hl x hx).2
            exact ⟨j, fun _ => hj⟩
          · exact ⟨0, fun h => (hx h).elim⟩
        choose j hj' using hj
        exact assemble G S P t hi hout hinj hmate f g j hg (fun x hx => (hj' x hx).2)
          hf (fun x hx y hy => ⟨(hl x hx).1 y hy, (hj' x hx).1 y hy⟩)
      · push Not at hed
        obtain ⟨f, hf, hl⟩ :=
          h1 (p+1) (by omega) hn W G htri hd S P t hi hm rfl hP hinj ht hc hed
        have hp : ∀ x, ∃ i j : Fin (p+1+2), x ∈ P →
            (∀ y ∈ (P ∪ P.image t)ᶜ, G.Adj x y → i ≠ f y) ∧
            (∀ y ∈ (P ∪ P.image t)ᶜ, G.Adj (t x) y → j ≠ f y) ∧ i ≠ j := by
          intro x
          by_cases hx : x ∈ P
          · obtain ⟨i, j, hij⟩ := hl x hx
            exact ⟨i, j, fun _ => hij⟩
          · exact ⟨0, 0, fun h => (hx h).elim⟩
        choose g j hgj using hp
        exact assemble G S P t hi hout hinj hmate f g j
          (fun x hx y hy ha => (hed x hx y hy ha).elim)
          (fun x hx => (hgj x hx).2.2) hf
          (fun x hx y hy => ⟨(hgj x hx).1 y hy, (hgj x hx).2.1 y hy⟩)
    · obtain ⟨c, hc'⟩ := hc
      have hr (x : W) (hx : x ∉ S) : x ∈ Sᶜ \ P :=
        mem_sdiff.mpr ⟨mem_compl.mpr hx, fun h => hP ⟨x, h⟩⟩
      refine ⟨Coloring.mk (fun x => if x ∈ S then Fin.last (p+2) else (c x).castSucc) ?_⟩
      intro x y ha
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
      · exact (hi x hx y hy ha).elim
      · simp [hx, hy, Ne.symm (Fin.castSucc_ne_last (c y))]
      · simp [hx, hy, Fin.castSucc_ne_last (c x)]
      · simpa [hx, hy] using hc' x (hr x hx) y (hr y hy) ha

theorem main : H1 → H2 → OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R1.H2 := by
  intro h1 h2 m Δ G _ hlo hhi htri _ hd _ _ _
  let n := (Δ+1)/2 - 2
  have he : (Δ+1)/2 = n+2 := by omega
  rw [he]
  exact evenBound h1 h2 n (by omega) _ G htri (by omega)

end OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R1_H2_R1
