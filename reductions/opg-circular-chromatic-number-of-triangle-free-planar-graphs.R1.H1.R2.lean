import OMAReductions.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1

/-!
Use the three intervals of colors of sizes 7, 7, 6. On a walk with
classes 2, 0, 1, 2 the offset within the last interval strictly increases.
Conversely, if six such links cannot be concatenated, longest incoming
chains give the offsets on class 2. Two successive maxima propagate them
through classes 0 and 1.

A minimal uncolorable induced set has no cut of size at most one, since
one side can be rotated. If it is proper in the original connected cubic
graph it has a vertex with two internal neighbors. In this case it suffices
to find the three classes after deleting that vertex, with its two
neighbors in the same class.
-/

namespace OMA.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1_H1_R2

open SimpleGraph Finset
open OMA.S_opg_circular_chromatic_number_of_triangle_free_planar_graphs

variable {V : Type} (G : SimpleGraph V) (S : Finset V)

private def Link (f : V → Fin 3) (a b : V) : Prop :=
  a ∈ S ∧ b ∈ S ∧ f a = 2 ∧ f b = 2 ∧
    ∃ x ∈ S, ∃ y ∈ S, f x = 0 ∧ f y = 1 ∧ G.Adj a x ∧ G.Adj x y ∧ G.Adj y b

private def Chain (f : V → Fin 3) : ℕ → V → Prop
  | 0, v => v ∈ S ∧ f v = 2
  | k+1, v => ∃ u, Chain f k u ∧ Link G S f u v

private def Short (f : V → Fin 3) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y) ∧ ∀ v, ¬ Chain G S f 6 v

private def SixFree (f : V → Fin 3) : Prop :=
  let link := Link G S f
  (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y) ∧
    ¬ ∃ a b c d e g h, link a b ∧ link b c ∧ link c d ∧ link d e ∧ link e g ∧ link g h

private lemma sixFree_iff (f : V → Fin 3) : SixFree G S f ↔ Short G S f := by
  constructor
  · rintro ⟨hp,hs⟩
    refine ⟨hp, ?_⟩
    intro h hh
    change ∃ g, Chain G S f 5 g ∧ Link G S f g h at hh
    obtain ⟨g,hg,l₆⟩ := hh
    obtain ⟨e,he,l₅⟩ := hg
    obtain ⟨d,hd,l₄⟩ := he
    obtain ⟨c,hc,l₃⟩ := hd
    obtain ⟨b,hb,l₂⟩ := hc
    obtain ⟨a,_,l₁⟩ := hb
    exact hs ⟨a,b,c,d,e,g,h,l₁,l₂,l₃,l₄,l₅,l₆⟩
  · rintro ⟨hp,hs⟩
    refine ⟨hp, ?_⟩
    rintro ⟨a,b,c,d,e,g,h,l₁,l₂,l₃,l₄,l₅,l₆⟩
    apply hs h
    exact ⟨g,⟨e,⟨d,⟨c,⟨b,⟨a,⟨l₁.1,l₁.2.2.1⟩,l₁⟩,l₂⟩,l₃⟩,l₄⟩,l₅⟩,l₆⟩

private def fits (a b : ℕ) : Prop :=
  (a + 7 ≤ b ∧ b ≤ a + 13) ∨ (b + 7 ≤ a ∧ a ≤ b + 13)

private def Colored : Prop :=
  ∃ c : V → ℕ, (∀ x ∈ S, c x < 20) ∧
    ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → fits (c x) (c y)

private lemma fits_symm {a b : ℕ} (h : fits a b) : fits b a := by
  unfold fits at *
  exact h.symm

private lemma classes_of_colored (h : Colored G S) :
    ∃ f, Short G S f := by
  obtain ⟨c,hc,he⟩ := h
  let f : V → Fin 3 := fun x => if c x < 7 then 0 else if c x < 14 then 1 else 2
  have bounds (x) (hx : x ∈ S) :
      7 * (f x).val ≤ c x ∧ c x ≤ 7 * (f x).val + 6 := by
    have := hc x hx
    unfold f
    split_ifs <;> simp <;> omega
  have step (a b) (hab : Link G S f a b) : c a < c b := by
    obtain ⟨ha,hb,hfa,hfb,x,hx,y,hy,hfx,hfy,hax,hxy,hyb⟩ := hab
    have ha' := bounds a ha
    have hb' := bounds b hb
    have hx' := bounds x hx
    have hy' := bounds y hy
    simp only [hfa,hfb,hfx,hfy] at ha' hb' hx' hy'
    have h₁ := he a ha x hx hax
    have h₂ := he x hx y hy hxy
    have h₃ := he y hy b hb hyb
    unfold fits at *
    omega
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy hxy heq
    have h₁ := bounds x hx
    rw [heq] at h₁
    have h₂ := bounds y hy
    have h₃ := he x hx y hy hxy
    unfold fits at h₃
    omega
  · have rise (k : ℕ) (v : V) (hv : Chain G S f k v) : v ∈ S ∧ 14 + k ≤ c v := by
      induction k generalizing v with
      | zero =>
        rw [Chain] at hv
        have hb := bounds v hv.1
        rw [hv.2] at hb
        exact ⟨hv.1, by omega⟩
      | succ k ih =>
        rw [Chain] at hv
        obtain ⟨u,hu,hl⟩ := hv
        exact ⟨hl.2.1, by have := (ih u hu).2; have := step u v hl; omega⟩
    intro v hv
    obtain ⟨h₁,h₂⟩ := rise 6 v hv
    have := hc v h₁
    omega

private def opposite (i : Fin 3) : ℕ := if i = 0 then 13 else if i = 1 then 0 else 7

private lemma colored_of_classes (f : V → Fin 3) (hf : Short G S f) :
    ∃ c : V → ℕ, (∀ x ∈ S, c x < 20) ∧
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → fits (c x) (c y)) ∧
      ∀ x ∈ S, fits (c x) (opposite (f x)) := by
  classical
  let L := fun a => (range 6).filter (fun k => Chain G S f k a)
  let d := fun a => (L a).sup id
  have d5 (a) : d a ≤ 5 := by
    apply Finset.sup_le
    intro k hk
    exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1)
  have grows (a b) (hl : Link G S f a b) : d a + 1 ≤ d b := by
    have hne : (L a).Nonempty :=
      ⟨0, mem_filter.mpr ⟨by simp, by rw [Chain]; exact ⟨hl.1, hl.2.2.1⟩⟩⟩
    obtain ⟨k,hk,he⟩ := exists_mem_eq_sup (L a) hne id
    have hnext : Chain G S f (k+1) b := by
      rw [Chain]
      exact ⟨a,(mem_filter.mp hk).2,hl⟩
    have hlt : k + 1 < 6 := by
      have hk' := mem_range.mp (mem_filter.mp hk).1
      have : k + 1 ≠ 6 := fun h => hf.2 b (h ▸ hnext)
      omega
    change (L a).sup id + 1 ≤ _
    rw [he]
    exact le_sup (f := id) (show k+1 ∈ L b from mem_filter.mpr ⟨mem_range.mpr hlt,hnext⟩)
  let N := fun (i : Fin 3) (v : V) => S.filter fun w => f w = i ∧ G.Adj w v
  let p := fun x => (N 2 x).sup (fun a => d a + 1)
  let q := fun y => (N 0 y).sup p
  have p6 (x) : p x ≤ 6 := Finset.sup_le fun a _ => Nat.succ_le_succ (d5 a)
  have q6 (y) : q y ≤ 6 := Finset.sup_le fun x _ => p6 x
  have last (y b) (hy : y ∈ S) (hb : b ∈ S) (hfy : f y = 1) (hfb : f b = 2)
      (hyb : G.Adj y b) : q y ≤ d b := by
    apply Finset.sup_le
    intro x hx
    obtain ⟨hx,hfx,hxy⟩ := mem_filter.mp hx
    apply Finset.sup_le
    intro a ha
    obtain ⟨ha,hfa,hax⟩ := mem_filter.mp ha
    exact grows a b ⟨ha,hb,hfa,hfb,x,hx,y,hy,hfx,hfy,hax,hxy,hyb⟩
  let c := fun x => if f x = 0 then p x else if f x = 1 then 7 + q x else 14 + d x
  have forward (x y) (hx : x ∈ S) (hy : y ∈ S) (hxy : G.Adj x y)
      (h : f x < f y) : fits (c x) (c y) := by
    have px := p6 x
    have qy := q6 y
    have qx := q6 x
    have dy := d5 y
    unfold fits c
    rcases (show (f x = 0 ∧ f y = 1) ∨ (f x = 0 ∧ f y = 2) ∨
        (f x = 1 ∧ f y = 2) by omega) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · have : p x ≤ q y := le_sup (f := p) (show x ∈ N 0 y from mem_filter.mpr ⟨hx,h₁,hxy⟩)
      simp [h₁,h₂]
      omega
    · have : d y + 1 ≤ p x := le_sup (f := fun a => d a + 1)
        (show y ∈ N 2 x from mem_filter.mpr ⟨hy,h₂,hxy.symm⟩)
      simp [h₁,h₂]
      omega
    · have := last x y hx hy h₁ h₂ hxy
      simp [h₁,h₂]
      omega
  refine ⟨c, ?_, ?_, ?_⟩
  · intro x _
    have := p6 x
    have := q6 x
    have := d5 x
    unfold c
    split_ifs <;> omega
  · intro x hx y hy hxy
    rcases lt_or_gt_of_ne (hf.1 x hx y hy hxy) with h | h
    · exact forward x y hx hy hxy h
    · exact fits_symm (forward y x hy hx hxy.symm h)
  · intro x _
    have := p6 x
    have := q6 x
    have := d5 x
    unfold fits opposite c
    split_ifs <;> omega

private theorem colored_iff_short : Colored G S ↔ ∃ f, Short G S f :=
  ⟨classes_of_colored G S, fun ⟨f,hf⟩ => by
    obtain ⟨c,hc,he,_⟩ := colored_of_classes G S f hf
    exact ⟨c,hc,he⟩⟩

/-- Each nontrivial cut has an edge distinct from any prescribed pair. -/
private def Tight : Prop :=
  ∀ A : Finset V, A ⊆ S → ∀ a ∈ A, ∀ b ∈ S, b ∉ A →
    ∃ x ∈ A, ∃ y ∈ S, y ∉ A ∧ G.Adj x y ∧ (x ≠ a ∨ y ≠ b)

private lemma rotate {x y t : ℕ}
    (h : fits x y) : fits ((x + t) % 20) ((y + t) % 20) := by
  unfold fits at *
  omega

private lemma glue [DecidableEq V] (A : Finset V) (a b : V)
    (ha : a ∈ A) (hb : b ∈ S) (hb' : b ∉ A)
    (cut : ∀ x ∈ A, ∀ y ∈ S, y ∉ A → G.Adj x y → x = a ∧ y = b)
    (hA : Colored G A) (hB : Colored G (S \ A)) : Colored G S := by
  obtain ⟨c,hc,ec⟩ := hA
  obtain ⟨d,hd,ed⟩ := hB
  let t := c a + 30 - d b
  have hb₀ := hd b (mem_sdiff.mpr ⟨hb,hb'⟩)
  have ha₀ := hc a ha
  let r := fun v => (d v + t) % 20
  have cross (x) (hx : x ∈ A) (y) (hy : y ∈ S) (hy' : y ∉ A) (hxy : G.Adj x y) :
      fits (c x) (r y) := by
    obtain ⟨rfl,rfl⟩ := cut x hx y hy hy' hxy
    unfold fits r t
    omega
  refine ⟨fun v => if v ∈ A then c v else r v, ?_, ?_⟩
  · intro v _
    dsimp only
    split
    · exact hc v ‹_›
    · exact Nat.mod_lt _ (by decide)
  · intro x hx y hy hxy
    dsimp only
    split_ifs with h₁ h₂ h₃
    · exact ec x h₁ y h₂ hxy
    · exact cross x h₁ y hy h₂ hxy
    · exact fits_symm (cross y h₃ x hx h₁ hxy.symm)
    · have mx : x ∈ S \ A := mem_sdiff.mpr ⟨hx,h₁⟩
      have my : y ∈ S \ A := mem_sdiff.mpr ⟨hy,h₃⟩
      exact rotate (t := t) (ed x mx y my hxy)

private lemma tight_of_minimal [DecidableEq V] (bad : ¬ Colored G S)
    (minimal : ∀ A : Finset V, A ⊂ S → Colored G A) : Tight G S := by
  intro A hs a ha b hb hb'
  by_contra! hc
  apply bad
  apply glue G S A a b ha hb hb'
  · intro x hx y hy hy' hxy
    have := hc x hx y hy hy' hxy
    tauto
  · exact minimal A ⟨hs, fun h => hb' (h hb)⟩
  · exact minimal _ ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (hs ha))).2 ha⟩

private lemma boundary [Fintype V] (h : G.Connected) (hn : S.Nonempty) (hs : S ≠ univ) :
    ∃ v ∈ S, ∃ w ∉ S, G.Adj v w := by
  by_contra! hc
  have closed (u v : V) (p : G.Walk u v) (hu : u ∈ S) : v ∈ S := by
    induction p with
    | nil => exact hu
    | @cons x y z hxy _ ih =>
      apply ih
      by_contra hy
      exact hc x hu y hy hxy
  obtain ⟨u,hu⟩ := hn
  apply hs
  apply eq_univ_of_forall
  intro v
  obtain ⟨p⟩ := h.preconnected u v
  exact closed u v p hu

private lemma extend [DecidableEq V] (v : V) (f : V → Fin 3)
    (hf : Short G (S.erase v) f) (i : Fin 3)
    (same : ∀ y ∈ S, G.Adj v y → f y = i) : Colored G S := by
  obtain ⟨c,hc,he,ho⟩ := colored_of_classes G (S.erase v) f hf
  refine ⟨fun x => if x = v then opposite i else c x, ?_, ?_⟩
  · intro x hx
    dsimp only
    split
    · unfold opposite
      split_ifs <;> decide
    · exact hc x (mem_erase.mpr ⟨‹_›,hx⟩)
  · intro x hx y hy hxy
    by_cases h₁ : x = v
    · subst x
      have h₂ := hxy.ne.symm
      simpa only [if_true, if_neg h₂, same y hy hxy] using
        fits_symm (ho y (mem_erase.mpr ⟨h₂,hy⟩))
    by_cases h₂ : y = v
    · subst y
      simpa only [if_true, if_neg h₁, same x hx hxy.symm] using
        ho x (mem_erase.mpr ⟨h₁,hx⟩)
    simpa only [if_neg h₁, if_neg h₂] using
      he x (mem_erase.mpr ⟨h₁,hx⟩) y (mem_erase.mpr ⟨h₂,hy⟩) hxy

/-- On a cubic graph without a cut of size at most one, find a proper
three-coloring with no six consecutive links. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (¬ ∃ f : Fin n → Bool, ∀ u v, G.Adj u v → f u ≠ f v) →
    IsPlanar G → G.CliqueFree 3 → (∀ v, G.degree v = 3) →
    let T : Finset (Fin n) := univ
    let short := fun f : Fin n → Fin 3 =>
      let link := fun a b : Fin n =>
        a ∈ T ∧ b ∈ T ∧ f a = 2 ∧ f b = 2 ∧
          ∃ x ∈ T, ∃ y ∈ T, f x = 0 ∧ f y = 1 ∧ G.Adj a x ∧ G.Adj x y ∧ G.Adj y b
      (∀ x ∈ T, ∀ y ∈ T, G.Adj x y → f x ≠ f y) ∧
        ¬ ∃ a b c d e g h, link a b ∧ link b c ∧ link c d ∧ link d e ∧ link e g ∧ link g h
    (∀ A : Finset (Fin n), A ⊆ T → ∀ a ∈ A, ∀ b ∈ T, b ∉ A →
      ∃ x ∈ A, ∃ y ∈ T, y ∉ A ∧ G.Adj x y ∧ (x ≠ a ∨ y ≠ b)) →
    ∃ f, short f

/-- Inside a proper induced block, delete a boundary vertex and place
its two remaining neighbors in a common class of a short coloring. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (¬ ∃ f : Fin n → Bool, ∀ u v, G.Adj u v → f u ≠ f v) →
    IsPlanar G → G.CliqueFree 3 → (∀ v, G.degree v = 3) →
    ∀ S : Finset (Fin n), S ≠ univ →
    (∀ A : Finset (Fin n), A ⊆ S → ∀ a ∈ A, ∀ b ∈ S, b ∉ A →
      ∃ x ∈ A, ∃ y ∈ S, y ∉ A ∧ G.Adj x y ∧ (x ≠ a ∨ y ≠ b)) →
    ∀ v ∈ S, ∀ a b, a ≠ b → a ∈ S → b ∈ S →
      (∀ y ∈ S, G.Adj v y ↔ y = a ∨ y = b) →
    let T := S.erase v
    let short := fun f : Fin n → Fin 3 =>
      let link := fun a b : Fin n =>
        a ∈ T ∧ b ∈ T ∧ f a = 2 ∧ f b = 2 ∧
          ∃ x ∈ T, ∃ y ∈ T, f x = 0 ∧ f y = 1 ∧ G.Adj a x ∧ G.Adj x y ∧ G.Adj y b
      (∀ x ∈ T, ∀ y ∈ T, G.Adj x y → f x ≠ f y) ∧
        ¬ ∃ a b c d e g h, link a b ∧ link b c ∧ link c d ∧ link d e ∧ link e g ∧ link g h
    (∃ f, short f) → ∃ f, short f ∧ f a = f b

theorem main : H1 → H2 →
    OMA.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1.H1 := by
  intro h₁ h₂ n G _ conn nb pl tf cub
  suffices Colored G univ by
    obtain ⟨c,hc,he⟩ := this
    refine ⟨c, fun v => hc v (mem_univ _), ?_⟩
    intro x y hxy
    have h := he x (mem_univ _) y (mem_univ _) hxy
    unfold fits at h
    rw [abs_eq_max_neg]
    omega
  by_contra h
  classical
  let B := (univ : Finset (Fin n)).powerset.filter (fun A => ¬ Colored G A)
  obtain ⟨S,hS,hm⟩ := B.exists_min_image Finset.card
    ⟨univ, mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),h⟩⟩
  have bad := (mem_filter.mp hS).2
  have minimal (A : Finset (Fin n)) (hlt : A ⊂ S) : Colored G A := by
    by_contra hn
    exact (not_le.mpr (card_lt_card hlt)) (hm A (mem_filter.mpr
      ⟨mem_powerset.mpr (subset_univ A),hn⟩))
  have tight := tight_of_minimal G S bad minimal
  by_cases hs : S = univ
  · subst S
    obtain ⟨f,hf⟩ := h₁ n G conn nb pl tf cub tight
    exact bad ((colored_iff_short G univ).mpr ⟨f,(sixFree_iff G univ f).mp hf⟩)
  have hn : S.Nonempty := by
    by_contra! he
    exact bad ⟨fun _ => 0, by simp, by simp [he]⟩
  obtain ⟨v,hv,w,hw,hvw⟩ := boundary G S conn hn hs
  have pair : ((G.neighborFinset v).erase w).card = 2 := by
    rw [card_erase_of_mem (show w ∈ G.neighborFinset v by
      simpa only [mem_neighborFinset] using hvw),
      card_neighborFinset_eq_degree, cub]
  obtain ⟨a,b,hab,hpair⟩ := card_eq_two.mp pair
  have adj (y) (hy : y ∈ S) : G.Adj v y ↔ y = a ∨ y = b := by
    have hyw : y ≠ w := fun h => hw (h ▸ hy)
    have hh : y ∈ (G.neighborFinset v).erase w ↔ y = a ∨ y = b := by
      rw [hpair, mem_insert, mem_singleton]
    rw [mem_erase, mem_neighborFinset] at hh
    exact (and_iff_right hyw).symm.trans hh
  have both : a ∈ S ∧ b ∈ S := by
    have other : ∃ u ∈ S, u ≠ v := by
      by_contra! he
      apply bad
      refine ⟨fun _ => 0, by simp, ?_⟩
      intro x hx y hy hxy
      exact (hxy.ne ((he x hx).trans (he y hy).symm)).elim
    obtain ⟨u,hu,hne⟩ := other
    have go (z) (hz : z ∈ S) (hzv : z ≠ v) :
        ∃ y ∈ S, y ≠ z ∧ G.Adj v y := by
      obtain ⟨x,hx,y,hy,_,hxy,hne'⟩ := tight {v} (singleton_subset_iff.mpr hv)
        v (mem_singleton_self v) z hz (by simpa using hzv)
      obtain rfl := mem_singleton.mp hx
      exact ⟨y,hy,hne'.resolve_left (not_not.mpr rfl),hxy⟩
    obtain ⟨x,hx,_,hvx⟩ := go u hu hne
    obtain ⟨y,hy,hyx,hvy⟩ := go x hx hvx.ne.symm
    rcases (adj x hx).mp hvx with rfl | rfl <;>
      rcases (adj y hy).mp hvy with rfl | rfl <;> grind
  obtain ⟨g,hg⟩ := (colored_iff_short G _).mp (minimal _ (erase_ssubset hv))
  obtain ⟨f,hf,heq⟩ := h₂ n G conn nb pl tf cub S hs tight v hv a b hab both.1 both.2
    adj ⟨g,(sixFree_iff G _ g).mpr hg⟩
  apply bad
  apply extend G S v f ((sixFree_iff G _ f).mp hf) (f b)
  intro y hy hvy
  rcases (adj y hy).mp hvy with rfl | rfl
  · exact heq
  · rfl

end OMA.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1_H1_R2
