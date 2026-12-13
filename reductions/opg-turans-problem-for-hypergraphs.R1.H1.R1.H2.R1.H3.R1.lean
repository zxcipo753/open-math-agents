import OMAReductions.R_opg_turans_problem_for_hypergraphs_R1_H1_R1_H2_R1

/-!
For each ordered balanced partition, compare the family with the cyclic
construction. Every extra triple has a whole part of possible fourth
vertices. Each of them forces a different absent template triple.

A minimal failure of the resulting matching condition has deficiency one.
Every missing triple in it has at least two neighbours, and one has more
than n. The remaining cases distinguish the possible peak pair degrees.
-/

namespace OMA.R_opg_turans_problem_for_hypergraphs_R1_H1_R1_H2_R1_H3_R1

open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

private structure Parts (n : ℕ) (A B C : Finset V) : Prop where
  sizeA : A.card = n
  sizeB : B.card = n
  sizeC : C.card = n
  ab : Disjoint A B
  ac : Disjoint A C
  bc : Disjoint B C
  cover : A ∪ B ∪ C = univ

variable {A B C : Finset V}

private theorem split_card (P : Parts n A B C) (e : Finset V) :
    (e ∩ A).card + (e ∩ B).card + (e ∩ C).card = e.card := by
  have ab := P.ab.mono (inter_subset_right (s₁ := e)) (inter_subset_right (s₁ := e))
  have abc : Disjoint (e ∩ A ∪ e ∩ B) (e ∩ C) :=
    disjoint_union_left.mpr ⟨P.ac.mono inter_subset_right inter_subset_right,
      P.bc.mono inter_subset_right inter_subset_right⟩
  rw [← card_union_of_disjoint ab, ← card_union_of_disjoint abc,
    ← inter_union_distrib_left, ← inter_union_distrib_left, P.cover, inter_univ]

private def good (a b c : ℕ) : Prop :=
  (a = 1 ∧ b = 1 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨
  (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 2)

private noncomputable def template (A B C : Finset V) : Finset (Finset V) :=
  (univ.powersetCard 3).filter fun e =>
        let a := (e ∩ A).card
        let b := (e ∩ B).card
        let c := (e ∩ C).card
        (a=1 ∧ b=1 ∧ c=1) ∨ (a=2 ∧ b=1 ∧ c=0) ∨ (a=0 ∧ b=2 ∧ c=1) ∨ (a=1 ∧ b=0 ∧ c=2)

private theorem size_bound (P : Parts n A B C) (hn : 5 ≤ n) :
    2 * (template A B C).card ≤ n^2 * (5*n-3) := by
  let block (i j k : ℕ) := (A.powersetCard i ×ˢ B.powersetCard j ×ˢ C.powersetCard k).image
    (fun t => t.1 ∪ t.2.1 ∪ t.2.2)
  have cost (i j k : ℕ) : (block i j k).card ≤ n.choose i * (n.choose j * n.choose k) := by
    apply le_trans card_image_le
    simp [card_product, card_powersetCard, P.sizeA, P.sizeB, P.sizeC]
  have sub : template A B C ⊆ block 1 1 1 ∪ block 2 1 0 ∪ block 0 2 1 ∪ block 1 0 2 := by
    intro e he
    have inside {i j k : ℕ} (h : (e ∩ A).card = i ∧ (e ∩ B).card = j ∧ (e ∩ C).card = k) :
        e ∈ block i j k := by
      refine mem_image.mpr ⟨(e ∩ A, e ∩ B, e ∩ C), mem_product.mpr
        ⟨mem_powersetCard.mpr ⟨inter_subset_right, h.1⟩, mem_product.mpr
        ⟨mem_powersetCard.mpr ⟨inter_subset_right, h.2.1⟩,
          mem_powersetCard.mpr ⟨inter_subset_right, h.2.2⟩⟩⟩, ?_⟩
      simp only [← inter_union_distrib_left, P.cover, inter_univ]
    simp only [mem_union]
    rcases (mem_filter.mp he).2 with h | h | h | h
    · exact .inl (.inl (.inl (inside h)))
    · exact .inl (.inl (.inr (inside h)))
    · exact .inl (.inr (inside h))
    · exact .inr (inside h)
  have bound := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (cost 1 1 1) (cost 2 1 0)))
        (cost 0 2 1))) (cost 1 0 2)))
  simp only [Nat.choose_one_right, Nat.choose_zero_right, mul_one, one_mul] at bound
  have h : 2 * n.choose 2 ≤ n * (n-1) := by rw [Nat.choose_two_right]; omega
  have aux := Nat.mul_le_mul_left n h
  have h1 : n-1+1 = n := by omega
  have h2 : 5*n-3+3 = 5*n := by omega
  nlinarith [congrArg (n^2 * ·) h1, congrArg (n^2 * ·) h2]

private theorem completions (P : Parts n A B C) {e : Finset V} (he : e.card = 3)
    (hout : e ∉ template A B C) :
    ∃ D : Finset V, D.card = n ∧ ∀ v ∈ D, v ∉ e ∧
      ∀ f ∈ (insert v e).powersetCard 3, f ≠ e → f ∈ template A B C := by
  have s := split_card P e
  have bad : ¬ good (e ∩ A).card (e ∩ B).card (e ∩ C).card :=
    fun h => hout (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,he⟩,h⟩)
  unfold good at bad
  have step (D : Finset V) (hd : D.card = n) (h0 : (e ∩ D).card = 0)
      (ok : ∀ v ∈ D, ∀ f : Finset V, v ∈ f → f ⊆ insert v e → f.card = 3 →
        good (f ∩ A).card (f ∩ B).card (f ∩ C).card) :
      D.card = n ∧ ∀ v ∈ D, v ∉ e ∧
        ∀ f ∈ (insert v e).powersetCard 3, f ≠ e → f ∈ template A B C := by
    refine ⟨hd, fun v hv => ⟨fun h => ?_, fun f hf hne => ?_⟩⟩
    · exact notMem_empty v (card_eq_zero.mp h0 ▸ (mem_inter.mpr ⟨h,hv⟩ : v ∈ e ∩ D))
    · obtain ⟨sub,hf3⟩ := mem_powersetCard.mp hf
      have hvf : v ∈ f := by
        by_contra h
        apply hne
        exact eq_of_subset_of_card_le (fun x hx => (mem_insert.mp (sub hx)).resolve_left
          (fun eq => h (eq ▸ hx))) (by omega)
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hf3⟩, ok v hv f hvf sub hf3⟩
  have avoid {v : V} {f D : Finset V} (sub : f ⊆ insert v e) (hv : v ∉ D) :
      (f ∩ D).card ≤ (e ∩ D).card := by
    apply card_le_card
    rw [← insert_inter_of_notMem (s₁ := e) hv]
    exact inter_subset_inter_right sub
  have single {v : V} {f D : Finset V} (sub : f ⊆ insert v e) (hv : v ∈ D)
      (hf : v ∈ f) (hz : (e ∩ D).card = 0) : (f ∩ D).card = 1 := by
    have h := card_le_card (show f ∩ D ⊆ insert v e ∩ D from inter_subset_inter_right sub)
    rw [insert_inter_of_mem hv, card_eq_zero.mp hz, card_insert_of_notMem (notMem_empty v), card_empty] at h
    have := card_pos.mpr (show (f ∩ D).Nonempty from ⟨v,mem_inter.mpr ⟨hf,hv⟩⟩)
    omega
  have casesD :
      ((e ∩ A).card = 0 ∧ (e ∩ B).card ≤ 1) ∨
      ((e ∩ B).card = 0 ∧ (e ∩ C).card ≤ 1) ∨
      ((e ∩ C).card = 0 ∧ (e ∩ A).card ≤ 1) := by omega
  rcases casesD with ha | hb | hc
  · refine ⟨A, step A P.sizeA ha.1 ?_⟩
    intro v hv f hf sub h3
    have := single sub hv hf ha.1
    have h := avoid sub (disjoint_left.mp P.ab hv)
    have sf := split_card P f
    unfold good
    omega
  · refine ⟨B, step B P.sizeB hb.1 ?_⟩
    intro v hv f hf sub h3
    have := single sub hv hf hb.1
    have h := avoid sub (disjoint_left.mp P.bc hv)
    have sf := split_card P f
    unfold good
    omega
  · refine ⟨C, step C P.sizeC hc.1 ?_⟩
    intro v hv f hf sub h3
    have := single sub hv hf hc.1
    have h := avoid sub (disjoint_left.mp P.ac.symm hv)
    have sf := split_card P f
    unfold good
    omega

/-- Missing triples that prevent a completion with just one extra edge. -/
private noncomputable def forced (T F : Finset (Finset V)) (e : Finset V) : Finset (Finset V) :=
  (T \ F).filter fun f => (f \ e).card = 1 ∧ ((e ∪ f).powersetCard 3).erase e ⊆ T

variable {F T : Finset (Finset V)}

private theorem many_forced (P : Parts n A B C)
    (hu : ∀ e ∈ F, e.card = 3)
    (hf : ∀ K : Finset V, K.card = 4 → ¬ K.powersetCard 3 ⊆ F)
    (e : Finset V) (he : e ∈ F \ template A B C) :
    n ≤ (forced (template A B C) F e).card := by
  obtain ⟨hin, hout⟩ := mem_sdiff.mp he
  have h3 := hu e hin
  obtain ⟨D, hd, extD⟩ := completions P h3 hout
  have get (v : V) (hv : v ∈ D) :
      ∃ f ∈ forced (template A B C) F e, f \ e = {v} := by
    obtain ⟨hne, hrest⟩ := extD v hv
    obtain ⟨f, hsub, hmiss⟩ := not_subset.mp
      (hf (insert v e) (by rw [card_insert_of_notMem hne, h3]))
    have hne' : f ≠ e := by rintro rfl; exact hmiss hin
    have hfe := (mem_powersetCard.mp hsub).1
    have hvf : v ∈ f := by
      by_contra h
      apply hne'
      apply eq_of_subset_of_card_le _ ((hu e hin).trans (mem_powersetCard.mp hsub).2.symm).le
      exact fun x hx => (mem_insert.mp (hfe hx)).resolve_left (fun eq => h (eq ▸ hx))
    have diff : f \ e = {v} := by
      ext x
      rw [mem_sdiff, mem_singleton]
      exact ⟨fun h => (mem_insert.mp (hfe h.1)).resolve_right h.2, by
        rintro rfl; exact ⟨hvf,hne⟩⟩
    refine ⟨f, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hrest f hsub hne',hmiss⟩,
      by rw [diff, card_singleton], ?_⟩,diff⟩
    intro g hg
    obtain ⟨hneG,hg⟩ := mem_erase.mp hg
    obtain ⟨hgs,hgc⟩ := mem_powersetCard.mp hg
    exact hrest g (mem_powersetCard.mpr
      ⟨hgs.trans (union_subset (subset_insert _ _) hfe), hgc⟩) hneG
  choose! f hmem hdiff using get
  rw [← hd]
  apply card_le_card_of_injOn f (fun v hv => hmem v hv)
  intro v hv w hw eq
  have h : ({v} : Finset V) = {w} := by rw [← hdiff v hv, eq, hdiff w hw]
  simpa using h

/-- A minimal obstruction to matching the extra edges into the missing ones.
Its right side consists only of triples participating in actual completions. -/
private structure Cluster (n : ℕ) (T F X Y : Finset (Finset V)) : Prop where
  extra : X ⊆ F \ T
  lost : Y ⊆ T \ F
  exactRight : Y = X.biUnion (forced T F)
  tight : X.card = Y.card + 1
  hall : ∀ Z ⊂ X, Z.card ≤ (Z.biUnion (forced T F)).card
  left : ∀ e ∈ X, n ≤ (forced T F e).card
  size : n ≤ Y.card
  shared : ∀ f ∈ Y, 2 ≤ (X.filter (fun e => f ∈ forced T F e)).card
  peak : ∃ f ∈ Y, n < (X.filter (fun e => f ∈ forced T F e)).card

omit [Fintype V] in
private theorem cluster_of_excess (hn : 5 ≤ n) (excess : T.card < F.card)
    (deg : ∀ e ∈ F \ T, n ≤ (forced T F e).card) :
    ∃ X Y, Cluster n T F X Y := by
  let N := forced T F
  have bound (X : Finset (Finset V)) : X.biUnion N ⊆ T \ F := by
    intro f hf
    obtain ⟨e,_,he⟩ := mem_biUnion.mp hf
    exact (mem_filter.mp he).1
  let bad := (F \ T).powerset.filter fun Z => (Z.biUnion N).card < Z.card
  have full : F \ T ∈ bad := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (by exact Subset.rfl), ?_⟩
    have h := card_sdiff_add_card_inter F T
    rw [inter_comm] at h
    have h' := card_sdiff_add_card_inter T F
    exact lt_of_le_of_lt (card_le_card (bound _)) (by omega)
  obtain ⟨X,hX,hmin⟩ := exists_min_image bad Finset.card ⟨_,full⟩
  obtain ⟨hsub,deficit⟩ := mem_filter.mp hX
  have sub := mem_powerset.mp hsub
  let Y := X.biUnion N
  change Y.card < X.card at deficit
  have hall (Z : Finset (Finset V)) (hz : Z ⊂ X) : Z.card ≤ (Z.biUnion N).card := by
    by_contra! lt
    exact (card_lt_card hz).not_ge (hmin Z (mem_filter.mpr
      ⟨mem_powerset.mpr (hz.1.trans sub),lt⟩))
  have mono {Z : Finset (Finset V)} (h : Z ⊆ X) : Z.biUnion N ⊆ Y := by
    intro f hf
    obtain ⟨e,he,hf⟩ := mem_biUnion.mp hf
    exact mem_biUnion.mpr ⟨e,h he,hf⟩
  have erase (e : Finset V) (he : e ∈ X) :
      (X.erase e).biUnion N = Y ∧ X.card = Y.card + 1 := by
    have h := hall _ (erase_ssubset he)
    rw [card_erase_of_mem he] at h
    have inc := mono (erase_subset e X)
    have := card_le_card inc
    exact ⟨eq_of_subset_of_card_le inc (by omega),by omega⟩
  obtain ⟨e₀,h₀⟩ := card_pos.mp (show 0 < X.card by omega)
  have tight := (erase e₀ h₀).2
  have inside (e : Finset V) (he : e ∈ X) : N e ⊆ Y :=
    fun _ hf => mem_biUnion.mpr ⟨e,he,hf⟩
  refine ⟨X,Y,sub,bound X,rfl,tight,hall,fun e he => deg e (sub he),
    (deg _ (sub h₀)).trans (card_le_card (inside _ h₀)),?_,?_⟩
  · intro f hf
    obtain ⟨e,he,hfe⟩ := mem_biUnion.mp hf
    rw [← (erase e he).1] at hf
    obtain ⟨g,hg,hfg⟩ := mem_biUnion.mp hf
    obtain ⟨hne,hg⟩ := mem_erase.mp hg
    exact one_lt_card.mpr ⟨g,mem_filter.mpr ⟨hg,hfg⟩,e,mem_filter.mpr ⟨he,hfe⟩,hne⟩
  · change ∃ f ∈ Y, n < (X.filter (fun e => f ∈ N e)).card
    by_contra! low
    have h : X.card * n ≤ Y.card * n := calc
      X.card * n = ∑ _e ∈ X, n := by simp
      _ ≤ ∑ e ∈ X, (Y.filter fun f => f ∈ N e).card := by
        apply sum_le_sum
        intro e he
        apply (deg _ (sub he)).trans
        exact card_le_card fun f hf => mem_filter.mpr ⟨inside e he hf,hf⟩
      _ = ∑ f ∈ Y, (X.filter fun e => f ∈ N e).card := by
        simp_rw [card_filter]
        exact sum_comm
      _ ≤ ∑ _f ∈ Y, n := sum_le_sum low
      _ = Y.card * n := by simp
    rw [tight, Nat.add_mul, one_mul] at h
    omega

omit [Fintype V] in
/-- Pigeonhole over the three pairs of a triple. -/
private theorem loaded_pair (X Z : Finset (Finset V)) (f : Finset V) (h3 : f.card = 3)
    (sub : Z ⊆ X) (meet : ∀ e ∈ Z, (f ∩ e).card = 2) :
    ∃ p ∈ f.powersetCard 2, Z.card ≤ 3 * (X.filter (p ⊆ ·)).card := by
  let L (p : Finset V) := X.filter (p ⊆ ·)
  have cov : Z ⊆ (f.powersetCard 2).biUnion L := by
    intro e he
    exact mem_biUnion.mpr ⟨f ∩ e, mem_powersetCard.mpr ⟨inter_subset_left,meet e he⟩,
      mem_filter.mpr ⟨sub he,inter_subset_right⟩⟩
  have hcard : (f.powersetCard 2).card = 3 := by rw [card_powersetCard,h3]; decide
  obtain ⟨p,hp,hmax⟩ := exists_max_image (f.powersetCard 2) (fun p => (L p).card)
    (card_pos.mp (by omega))
  refine ⟨p,hp,(card_le_card cov).trans (card_biUnion_le.trans ?_)⟩
  exact (sum_le_sum hmax).trans (by rw [sum_const, hcard, smul_eq_mul])

/-- The concentration conditions hold simultaneously in the same cluster. -/
private def Concentrated (n : ℕ) (X Y : Finset (Finset V)) : Prop :=
  (∀ e ∈ X, ∃ p ∈ e.powersetCard 2, n ≤ 3 * (Y.filter (p ⊆ ·)).card) ∧
  (∃ f ∈ Y, ∃ p ∈ f.powersetCard 2, n < 3 * (X.filter (p ⊆ ·)).card)

private theorem concentration {X Y : Finset (Finset V)} (hu : ∀ e ∈ F, e.card = 3)
    (cl : Cluster n (template A B C) F X Y) : Concentrated n X Y := by
  let N := forced (template A B C) F
  have three {f : Finset V} (hf : f ∈ Y) : f.card = 3 :=
    (mem_powersetCard.mp (mem_filter.mp (mem_sdiff.mp (cl.lost hf)).1).1).2
  have meet {e f : Finset V} (hf : f ∈ Y) (h : f ∈ N e) : (f ∩ e).card = 2 := by
    have h1 : (f \ e).card = 1 := (mem_filter.mp h).2.1
    have := card_sdiff_add_card_inter f e
    have := three hf
    omega
  constructor
  · intro e he
    have sub : N e ⊆ Y := by
      rw [cl.exactRight]
      exact fun _ hf => mem_biUnion.mpr ⟨e,he,hf⟩
    have h3 := hu e (mem_sdiff.mp (cl.extra he)).1
    obtain ⟨p,hp,h⟩ := loaded_pair Y (N e) e h3 sub
      (fun f hf => by rw [inter_comm]; exact meet (sub hf) hf)
    exact ⟨p,hp,(cl.left e he).trans h⟩
  · obtain ⟨f,hf,high⟩ := cl.peak
    obtain ⟨p,hp,h⟩ := loaded_pair X (X.filter fun e => f ∈ N e) f (three hf)
      (filter_subset _ _) (fun _ he => meet hf (mem_filter.mp he).2)
    exact ⟨f,hf,p,hp,high.trans_le h⟩

/-- Every ordered balanced partition has a concentrated matching obstruction. -/
private def Obstructed (n : ℕ) (F : Finset (Finset V)) : Prop :=
  ∀ A B C : Finset V, Parts n A B C →
    ∃ X Y, Cluster n (template A B C) F X Y ∧ Concentrated n X Y

/-- A sufficient criterion for the bound, independent of the deletion estimates. -/
private theorem bound_of_one_partition (hn : 5 ≤ n) (hu : ∀ e ∈ F, e.card = 3)
    (hf : ∀ K : Finset V, K.card = 4 → ¬ K.powersetCard 3 ⊆ F)
    (h : ¬ Obstructed n F) : 2 * F.card ≤ n^2 * (5*n-3) := by
  by_contra! excess
  apply h
  intro A B C P
  have cost := size_bound P hn
  have lt : (template A B C).card < F.card := by omega
  obtain ⟨X,Y,cl⟩ := cluster_of_excess hn lt (many_forced P hu hf)
  exact ⟨X,Y,cl,concentration hu cl⟩

/-- In particular, one partition with all extra pair degrees at most n/3 suffices. -/
private theorem sparse_extras (hn : 5 ≤ n) (hu : ∀ e ∈ F, e.card = 3)
    (hf : ∀ K : Finset V, K.card = 4 → ¬ K.powersetCard 3 ⊆ F)
    (P : Parts n A B C)
    (small : ∀ p : Finset V, p.card = 2 →
      3 * ((F \ template A B C).filter (p ⊆ ·)).card ≤ n) :
    2 * F.card ≤ n^2 * (5*n-3) := by
  apply bound_of_one_partition hn hu hf
  intro h
  obtain ⟨X,Y,cl,_,f,_,p,hp,hlarge⟩ := h A B C P
  have inc := card_le_card (filter_subset_filter (p ⊆ ·) cl.extra)
  exact hlarge.not_ge ((Nat.mul_le_mul_left 3 inc).trans (small p (mem_powersetCard.mp hp).2))

/-- The case of a pair below the minimum codegree of the cyclic construction. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ F : Finset (Finset (Fin (3*n))),
    (∀ e ∈ F, e.card = 3) →
    (∀ K : Finset (Fin (3*n)), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) →
    2 * F.card = n^2 * (5*n-3) + 2 →
    (∀ v, 5*n*(n-1)/2 + (if 6 ≤ n then 2 else 1) ≤ (F.filter fun e => v ∈ e).card) →
    (∀ D : Finset (Fin (3*n)), D.card ≤ 3 →
      (3*n-D.card-3).choose (3-D.card) * (2*(F.filter fun e => Disjoint D e).card) ≤
      (3*n-D.card).choose (3-D.card) * ((n-1)^2*(5*(n-1)-3))) →
    (∀ A B C : Finset (Fin (3*n)), A.card = n → B.card = n → C.card = n →
      Disjoint A B → Disjoint A C → Disjoint B C → A ∪ B ∪ C = univ →
      let T := (univ.powersetCard 3).filter fun e =>
        let a := (e ∩ A).card
        let b := (e ∩ B).card
        let c := (e ∩ C).card
        (a=1 ∧ b=1 ∧ c=1) ∨ (a=2 ∧ b=1 ∧ c=0) ∨ (a=0 ∧ b=2 ∧ c=1) ∨ (a=1 ∧ b=0 ∧ c=2)
      let N (e : Finset (Fin (3*n))) := (T \ F).filter fun f =>
        (f \ e).card = 1 ∧ ((e ∪ f).powersetCard 3).erase e ⊆ T
      ∃ X ⊆ F \ T, let Y := X.biUnion N
        X.card = Y.card + 1 ∧ n ≤ Y.card ∧
        (∀ Z ⊂ X, Z.card ≤ (Z.biUnion N).card) ∧
        (∀ e ∈ X, n ≤ (N e).card) ∧
        (∀ f ∈ Y, 2 ≤ (X.filter fun e => f ∈ N e).card) ∧
        (∃ f ∈ Y, n < (X.filter fun e => f ∈ N e).card) ∧
        (∀ e ∈ X, ∃ p ∈ e.powersetCard 2, n ≤ 3 * (Y.filter (p ⊆ ·)).card) ∧
        (∃ f ∈ Y, ∃ p ∈ f.powersetCard 2, n < 3 * (X.filter (p ⊆ ·)).card)) →
    (∃ p : Finset (Fin (3*n)), p.card = 2 ∧ (F.filter (p ⊆ ·)).card < n) → False

/-- The case in which every pair has at least n extensions. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ F : Finset (Finset (Fin (3*n))),
    (∀ e ∈ F, e.card = 3) →
    (∀ K : Finset (Fin (3*n)), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) →
    2 * F.card = n^2 * (5*n-3) + 2 →
    (∀ v, 5*n*(n-1)/2 + (if 6 ≤ n then 2 else 1) ≤ (F.filter fun e => v ∈ e).card) →
    (∀ D : Finset (Fin (3*n)), D.card ≤ 3 →
      (3*n-D.card-3).choose (3-D.card) * (2*(F.filter fun e => Disjoint D e).card) ≤
      (3*n-D.card).choose (3-D.card) * ((n-1)^2*(5*(n-1)-3))) →
    (∀ A B C : Finset (Fin (3*n)), A.card = n → B.card = n → C.card = n →
      Disjoint A B → Disjoint A C → Disjoint B C → A ∪ B ∪ C = univ →
      let T := (univ.powersetCard 3).filter fun e =>
        let a := (e ∩ A).card
        let b := (e ∩ B).card
        let c := (e ∩ C).card
        (a=1 ∧ b=1 ∧ c=1) ∨ (a=2 ∧ b=1 ∧ c=0) ∨ (a=0 ∧ b=2 ∧ c=1) ∨ (a=1 ∧ b=0 ∧ c=2)
      let N (e : Finset (Fin (3*n))) := (T \ F).filter fun f =>
        (f \ e).card = 1 ∧ ((e ∪ f).powersetCard 3).erase e ⊆ T
      ∃ X ⊆ F \ T, let Y := X.biUnion N
        X.card = Y.card + 1 ∧ n ≤ Y.card ∧
        (∀ Z ⊂ X, Z.card ≤ (Z.biUnion N).card) ∧
        (∀ e ∈ X, n ≤ (N e).card) ∧
        (∀ f ∈ Y, 2 ≤ (X.filter fun e => f ∈ N e).card) ∧
        (∃ f ∈ Y, n < (X.filter fun e => f ∈ N e).card) ∧
        (∀ e ∈ X, ∃ p ∈ e.powersetCard 2, n ≤ 3 * (Y.filter (p ⊆ ·)).card) ∧
        (∃ f ∈ Y, ∃ p ∈ f.powersetCard 2, n < 3 * (X.filter (p ⊆ ·)).card)) →
    (∀ p : Finset (Fin (3*n)), p.card = 2 → n ≤ (F.filter (p ⊆ ·)).card) → False

theorem main : H1 → H2 → OMA.R_opg_turans_problem_for_hypergraphs_R1_H1_R1_H2_R1.H3 := by
  intro low high n hn F hu hf excess deg del
  have forcedAll : Obstructed n F := by
    by_contra h
    have := bound_of_one_partition hn hu hf h
    omega
  by_cases sparse : ∃ p : Finset (Fin (3*n)), p.card = 2 ∧ (F.filter (p ⊆ ·)).card < n
  · refine low n hn F hu hf excess deg del ?_ sparse
    intro A B C a b c ab ac bc cover
    obtain ⟨X,Y,h,hc⟩ := forcedAll A B C ⟨a,b,c,ab,ac,bc,cover⟩
    have hy := h.exactRight
    subst Y
    exact ⟨X,h.extra,h.tight,h.size,h.hall,h.left,h.shared,h.peak,hc⟩
  · refine high n hn F hu hf excess deg del ?_ (fun p hp => le_of_not_gt fun h => sparse ⟨p,hp,h⟩)
    intro A B C a b c ab ac bc cover
    obtain ⟨X,Y,h,hc⟩ := forcedAll A B C ⟨a,b,c,ab,ac,bc,cover⟩
    have hy := h.exactRight
    subst Y
    exact ⟨X,h.extra,h.tight,h.size,h.hall,h.left,h.shared,h.peak,hc⟩

end OMA.R_opg_turans_problem_for_hypergraphs_R1_H1_R1_H2_R1_H3_R1
