import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_R1

/-
# Vertex-Cover and Reverse-Degeneracy Strengthening of BEC Step `R1.H2`

Strengthens `BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.R1.H2` while
preserving all of its switching, acyclicity, and clean-alternative hypotheses, by proving
unconditionally inside the reduction:
1. Forbidden-rectangle Hall matching and greedy independent-set placement (`cover_BEC`) in both
   orientations: whenever either `R` or `B` has a vertex cover of size at most `min Δ_R Δ_B`,
   `Packs R B` holds under the exact product bound `(Δ_R + 1) * (Δ_B + 1) ≤ |V| + 1`.
2. Reverse-orientation general `d`-degeneracy peeling and local-switch reinsertion: whenever `B`
   is `d`-degenerate with `(d + Δ_B) * Δ_R < |V|`, `Packs R B` holds.

Splits the strictly narrowed `R1.H2` residual into:
- `H1`: Instances with `R.maxDegree = 3 ∨ B.maxDegree = 3`.
- `H2`: Instances with `4 ≤ R.maxDegree` and `4 ≤ B.maxDegree`.
-/

namespace OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_R1_H2_R3

open Finset SimpleGraph BollobasEldridgeCatlinConjecture

private lemma packs_symm {V : Type*} {G₁ G₂ : SimpleGraph V} (h : Packs G₁ G₂) : Packs G₂ G₁ := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ.symm, fun u v huv hba => ?_⟩
  have := hσ (σ.symm u) (σ.symm v) hba
  simp only [Equiv.apply_symm_apply] at this
  exact this huv

private lemma area_perimeter {s t a b k : ℕ} (hs : 0 < s) (_ht : 0 < t)
    (hx : s ≤ k * a) (hy : t ≤ k * b) (hxy : s * t ≤ k * (a * b)) :
    s + t ≤ k * max a b + min a b := by
  let M := k * max a b
  have h₁ : s ≤ M := hx.trans (Nat.mul_le_mul_left _ (le_max_left _ _))
  have h₂ : t ≤ M := hy.trans (Nat.mul_le_mul_left _ (le_max_right _ _))
  have h₃ : k * (a * b) = M * min a b := by
    unfold M
    rcases le_total a b with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]; ring
  rw [h₃] at hxy
  have hc : M * s + M * t ≤ M * M + s * t := by
    have h₄ := Nat.mul_le_mul_right (M - t) h₁
    rw [Nat.mul_sub, Nat.mul_sub] at h₄
    have h₅ := Nat.mul_le_mul_left s h₂
    have h₆ := Nat.mul_le_mul_left M h₂
    rw [Nat.mul_comm s M] at h₄ h₅
    omega
  apply Nat.le_of_mul_le_mul_left _ (hs.trans_le h₁)
  rw [Nat.mul_add, Nat.mul_add]
  exact hc.trans (Nat.add_le_add_left hxy _)

private lemma rectangle_bound {V W I : Type*} [DecidableEq V] [DecidableEq W]
    (K : Finset I) (A : I → Finset V) (B : I → Finset W)
    {a b : ℕ} (ha : ∀ i ∈ K, (A i).card ≤ a) (hb : ∀ i ∈ K, (B i).card ≤ b)
    (S : Finset V) (T : Finset W) (hs : S.Nonempty) (ht : T.Nonempty)
    (h : ∀ x ∈ S, ∀ y ∈ T, ∃ i ∈ K, x ∈ A i ∧ y ∈ B i) :
    S.card + T.card ≤ K.card * max a b + min a b := by
  obtain ⟨u, hu⟩ := hs
  obtain ⟨v, hv⟩ := ht
  have hx : S ⊆ K.biUnion A := by
    intro x hx
    obtain ⟨i, hi, h', _⟩ := h x hx v hv
    exact mem_biUnion.mpr ⟨i, hi, h'⟩
  have hy : T ⊆ K.biUnion B := by
    intro y hy
    obtain ⟨i, hi, _, h'⟩ := h u hu y hy
    exact mem_biUnion.mpr ⟨i, hi, h'⟩
  have hxy : S ×ˢ T ⊆ K.biUnion fun i => A i ×ˢ B i := by
    rintro ⟨x, y⟩ hm
    obtain ⟨hx', hy'⟩ := mem_product.mp hm
    obtain ⟨i, hi, h₁, h₂⟩ := h x hx' y hy'
    exact mem_biUnion.mpr ⟨i, hi, mem_product.mpr ⟨h₁, h₂⟩⟩
  refine area_perimeter (card_pos.mpr ⟨_, hu⟩) (card_pos.mpr ⟨_, hv⟩)
    ((card_le_card hx).trans (card_biUnion_le_card_mul _ _ _ ha))
    ((card_le_card hy).trans (card_biUnion_le_card_mul _ _ _ hb)) ?_
  rw [← card_product]
  exact (card_le_card hxy).trans (card_biUnion_le_card_mul _ _ _ fun i hi => by
    rw [card_product]
    exact Nat.mul_le_mul (ha _ hi) (hb _ hi))

private lemma avoid_rectangles {V W I : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (he : Fintype.card V = Fintype.card W)
    (K : Finset I) (A : I → Finset V) (B : I → Finset W)
    {a b : ℕ} (ha : ∀ i ∈ K, (A i).card ≤ a) (hb : ∀ i ∈ K, (B i).card ≤ b)
    (hsize : K.card * max a b + min a b ≤ Fintype.card V) :
    ∃ p : V ≃ W, ∀ i ∈ K, ∀ x ∈ A i, p x ∉ B i := by
  classical
  let F : V → Finset W := fun x => univ.filter fun y => ∀ i ∈ K, x ∈ A i → y ∉ B i
  have hall : ∀ S : Finset V, S.card ≤ (S.biUnion F).card := by
    intro S
    by_contra! hlt
    let T := (S.biUnion F)ᶜ
    have ht : T.card + (S.biUnion F).card = Fintype.card V :=
      (card_compl_add_card _).trans he.symm
    have hn := card_le_univ S
    have h : ∀ x ∈ S, ∀ y ∈ T, ∃ i ∈ K, x ∈ A i ∧ y ∈ B i := by
      intro x hx y hy
      by_contra hno
      exact mem_compl.mp hy (mem_biUnion.mpr ⟨x, hx, mem_filter.mpr
        ⟨mem_univ _, fun i hi h₁ h₂ => hno ⟨i, hi, h₁, h₂⟩⟩⟩)
    have hb' := (rectangle_bound K A B ha hb S T (card_pos.mp (by omega))
      (card_pos.mp (by omega)) h).trans hsize
    omega
  obtain ⟨f, hfi, hfm⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp hall
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi, he⟩), ?_⟩
  intro i hi x hx
  exact (mem_filter.mp (hfm x)).2 i hi hx

private lemma greedy_indep {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [DecidableEq L] [Nonempty V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    (ht : (Fintype.card L - 1) * (B.maxDegree + 1) < Fintype.card V) :
    ∃ f : L → V, Function.Injective f ∧ ∀ i j, ¬ B.Adj (f i) (f j) := by
  classical
  suffices ∀ S : Finset L, ∃ f : L → V,
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → f i ≠ f j ∧ ¬ B.Adj (f i) (f j) by
    obtain ⟨f, hf⟩ := this univ
    refine ⟨f, fun i j hij => by
      by_contra hne
      exact (hf i (mem_univ _) j (mem_univ _) hne).1 hij, fun i j => ?_⟩
    by_cases hij : i = j
    · subst hij; exact B.loopless.irrefl _
    · exact (hf i (mem_univ _) j (mem_univ _) hij).2
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary V, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨f, hf⟩ := ih
    have hs : S.card ≤ Fintype.card L - 1 := by
      have := card_le_univ (insert a S)
      rw [card_insert_of_notMem ha] at this
      omega
    let forbid : L → Finset V := fun i => insert (f i) (B.neighborFinset (f i))
    have hforb : ∀ i ∈ S, (forbid i).card ≤ B.maxDegree + 1 := by
      intro i _
      have := card_insert_le (f i) (B.neighborFinset (f i))
      rw [B.card_neighborFinset_eq_degree] at this
      exact this.trans (Nat.add_le_add_right (B.degree_le_maxDegree _) 1)
    have hlt : (S.biUnion forbid).card < (univ : Finset V).card := by
      rw [card_univ]
      calc (S.biUnion forbid).card
          ≤ S.card * (B.maxDegree + 1) := card_biUnion_le_card_mul _ _ _ hforb
        _ ≤ (Fintype.card L - 1) * (B.maxDegree + 1) := Nat.mul_le_mul_right _ hs
        _ < Fintype.card V := ht
    obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hax : ∀ i ∈ S, f i ≠ x ∧ ¬ B.Adj (f i) x := by
      intro i hi
      have hni : x ∉ forbid i := fun h => hx (mem_biUnion.mpr ⟨i, hi, h⟩)
      simp only [forbid, mem_insert, SimpleGraph.mem_neighborFinset, not_or] at hni
      exact ⟨Ne.symm hni.1, hni.2⟩
    refine ⟨fun i => if i = a then x else f i, ?_⟩
    intro i hi j hj hij
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact False.elim (hij (h₁.trans h₂.symm))
    · have h' := hax j ((mem_insert.mp hj).resolve_left h₂)
      exact ⟨h'.1.symm, fun hadj => h'.2 hadj.symm⟩
    · exact hax i ((mem_insert.mp hi).resolve_left h₁)
    · exact hf i ((mem_insert.mp hi).resolve_left h₁) j ((mem_insert.mp hj).resolve_left h₂) hij

private lemma zone_bound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : V → Prop) [DecidablePred P] (x : V) :
    (univ.filter fun y : Subtype P => G.Adj x y.val).card ≤ G.maxDegree := by
  apply le_trans _ (G.degree_le_maxDegree x)
  exact card_le_card_of_injOn Subtype.val
    (fun y hy => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hy).2)
    Subtype.val_injective.injOn

private lemma cover_BEC {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (X : Finset V) (hc : ∀ x y, G₁.Adj x y → x ∈ X ∨ y ∈ X)
    (hk : X.card ≤ min G₁.maxDegree G₂.maxDegree)
    (hp : (G₁.maxDegree + 1) * (G₂.maxDegree + 1) ≤ Fintype.card V + 1) :
    Packs G₁ G₂ := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact ⟨Equiv.refl V, fun x y h => by simpa using hc x y h⟩
  have hprod : G₁.maxDegree * G₂.maxDegree + G₁.maxDegree + G₂.maxDegree ≤ Fintype.card V := by
    have : (G₁.maxDegree + 1) * (G₂.maxDegree + 1) =
        G₁.maxDegree * G₂.maxDegree + G₁.maxDegree + G₂.maxDegree + 1 := by ring
    omega
  have hbud : X.card * max G₁.maxDegree G₂.maxDegree + min G₁.maxDegree G₂.maxDegree + X.card ≤
      Fintype.card V := by
    have h' := Nat.mul_le_mul_right (max G₁.maxDegree G₂.maxDegree) hk
    rcases le_total G₁.maxDegree G₂.maxDegree with h | h
    · rw [min_eq_left h, max_eq_right h] at h' ⊢; omega
    · rw [min_eq_right h, max_eq_left h, Nat.mul_comm G₂.maxDegree G₁.maxDegree] at h'
      rw [min_eq_right h, max_eq_left h]; omega
  have hsize : (X.card - 1) * (G₂.maxDegree + 1) < Fintype.card V := by
    have hn : 0 < X.card := card_pos.mpr hne
    have h₁ := Nat.mul_le_mul_right G₂.maxDegree (Nat.sub_le X.card 1)
    have h₂ := Nat.mul_le_mul_left X.card (le_max_right G₁.maxDegree G₂.maxDegree)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hsize)
  have hsize' : (Fintype.card X - 1) * (G₂.maxDegree + 1) < Fintype.card V := by
    rwa [Fintype.card_coe]
  obtain ⟨f, hfi, hfind⟩ := greedy_indep G₂ hsize'
  let Y := univ.image f
  let e : X ≃ Y := Equiv.ofBijective
    (fun x => ⟨f x, mem_image_of_mem _ (mem_univ _)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => hfi (congrArg Subtype.val h), by
        rw [Fintype.card_coe Y, card_image_of_injective _ hfi, card_univ]⟩)
  let L := fun x : V => x ∉ X
  let R := fun y : V => y ∉ Y
  let A := fun i : X => univ.filter fun x : Subtype L => G₁.Adj i.val x.val
  let D := fun i : X => univ.filter fun y : Subtype R => G₂.Adj (f i) y.val
  have hL : Fintype.card (Subtype L) = Fintype.card V - X.card := by
    unfold L
    rw [Fintype.card_subtype_compl (fun x => x ∈ X), Fintype.card_coe]
  have hR : Fintype.card (Subtype R) = Fintype.card V - X.card := by
    unfold R
    rw [Fintype.card_subtype_compl (fun y => y ∈ Y), ← Fintype.card_congr e, Fintype.card_coe]
  obtain ⟨g, hg⟩ := avoid_rectangles (hL.trans hR.symm) univ A D
    (fun i _ => zone_bound G₁ L i.val) (fun i _ => zone_bound G₂ R (f i)) (by
      rw [card_univ, Fintype.card_coe, hL]; omega)
  let p : Equiv.Perm V := (Equiv.sumCompl (fun x => x ∈ X)).symm.trans
    ((Equiv.sumCongr e g).trans (Equiv.sumCompl (fun y => y ∈ Y)))
  have hp_in (x : X) : p x.val = f x := by
    simp only [p, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos x.property]; rfl
  have hp_out (x : Subtype L) : p x.val = (g x).val := by
    simp only [p, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg x.property]; rfl
  have cross (x : X) (y : V) (h : G₁.Adj x.val y) : ¬ G₂.Adj (p x.val) (p y) := by
    rw [hp_in x]
    by_cases hy : y ∈ X
    · rw [hp_in ⟨y, hy⟩]; exact hfind _ _
    · rw [hp_out ⟨y, hy⟩]
      exact fun h' => hg x (mem_univ _) ⟨y, hy⟩ (mem_filter.mpr ⟨mem_univ _, h⟩)
        (mem_filter.mpr ⟨mem_univ _, h'⟩)
  refine ⟨p, fun x y h => ?_⟩
  rcases hc x y h with hx | hy
  · exact cross ⟨x, hx⟩ y h
  · exact fun h' => cross ⟨y, hy⟩ x h.symm h'.symm

private lemma local_walks_bound {V : Type*} [Fintype V] [DecidableEq V]
    (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj]
    {b : ℕ} (hb : ∀ x, B.degree x ≤ b) (x : V) :
    ((A.neighborFinset x).biUnion fun y => (B.neighborFinset y).erase x).card +
      (A.neighborFinset x ∩ B.neighborFinset x).card ≤ A.degree x * b := by
  have hc : ∀ y ∈ A.neighborFinset x, ((B.neighborFinset y).erase x).card +
      (if y ∈ B.neighborFinset x then 1 else 0) ≤ b := by
    intro y _
    by_cases hy : y ∈ B.neighborFinset x
    · have he := (B.mem_neighborFinset y x).mpr ((B.mem_neighborFinset _ _).mp hy).symm
      rw [if_pos hy, card_erase_add_one he]
      exact hb y
    · rw [if_neg hy, add_zero]
      exact (card_le_card (erase_subset _ _)).trans (hb y)
  have hh := sum_le_sum hc
  rw [sum_add_distrib, sum_ite_mem, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one] at hh
  rw [A.card_neighborFinset_eq_degree] at hh
  exact (Nat.add_le_add_right card_biUnion_le _).trans hh

private lemma unblocked_swap {V : Type*} [Fintype V] [DecidableEq V]
    (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj]
    {x z : V}
    (hz : z ∉ ((A.neighborFinset x).biUnion fun y => (B.neighborFinset y).erase x) ∪
              ((B.neighborFinset x).biUnion fun y => (A.neighborFinset y).erase x) ∪
              insert x (A.neighborFinset x ∩ B.neighborFinset x)) :
    ∀ u v, A.Adj u v → B.Adj (Equiv.swap x z u) (Equiv.swap x z v) →
      u ≠ x ∧ u ≠ z ∧ v ≠ x ∧ v ≠ z := by
  simp only [mem_union, mem_insert, not_or] at hz
  obtain ⟨⟨hz₁, hz₂⟩, hzx, hzs⟩ := hz
  let s := Equiv.swap x z
  have hl : ∀ u v, A.Adj u v → B.Adj (s u) (s v) → u ≠ x ∧ u ≠ z := by
    intro u v hu hv
    constructor
    · intro he
      subst u
      have hne := hu.ne.symm
      rw [show s x = z from Equiv.swap_apply_left _ _] at hv
      by_cases hev : v = z
      · subst v
        rw [show s z = x from Equiv.swap_apply_right _ _] at hv
        exact hzs (mem_inter.mpr ⟨(A.mem_neighborFinset _ _).mpr hu,
          (B.mem_neighborFinset _ _).mpr hv.symm⟩)
      · rw [show s v = v from Equiv.swap_apply_of_ne_of_ne hne hev] at hv
        exact hz₁ (mem_biUnion.mpr ⟨v, (A.mem_neighborFinset _ _).mpr hu,
          mem_erase.mpr ⟨hzx, (B.mem_neighborFinset _ _).mpr hv.symm⟩⟩)
    · intro he
      subst u
      have hne := hu.ne.symm
      rw [show s z = x from Equiv.swap_apply_right _ _] at hv
      by_cases hev : v = x
      · subst v
        rw [show s x = z from Equiv.swap_apply_left _ _] at hv
        exact hzs (mem_inter.mpr ⟨(A.mem_neighborFinset _ _).mpr hu.symm,
          (B.mem_neighborFinset _ _).mpr hv⟩)
      · rw [show s v = v from Equiv.swap_apply_of_ne_of_ne hev hne] at hv
        exact hz₂ (mem_biUnion.mpr ⟨v, (B.mem_neighborFinset _ _).mpr hv,
          mem_erase.mpr ⟨hzx, (A.mem_neighborFinset _ _).mpr hu.symm⟩⟩)
  exact fun u v hu hv => ⟨(hl u v hu hv).1, (hl u v hu hv).2, hl v u hu.symm hv.symm⟩

private lemma comap_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (p : Equiv.Perm V) (v : V) :
    (H.comap p).degree v ≤ H.maxDegree := by
  classical
  have hle : (H.comap p).degree v ≤ H.degree (p v) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact card_le_card_of_injOn p
      (fun u hu => (H.mem_neighborFinset _ _).mpr ((SimpleGraph.mem_neighborFinset (H.comap p) _ _).mp hu))
      p.injective.injOn
  exact hle.trans (H.degree_le_maxDegree (p v))

private lemma reinsert_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (A H : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel H.Adj]
    {a b : ℕ} (ha : ∀ v, A.degree v ≤ a) (hb : ∀ v, H.degree v ≤ b)
    (p : Equiv.Perm V) (x : V) (hl : (A.degree x + a) * b < Fintype.card V)
    (hs : ∀ u v, A.Adj u v → u ≠ x → v ≠ x → ¬ H.Adj (p u) (p v)) :
    Packs A H := by
  classical
  by_cases h : ∃ y, A.Adj x y ∧ H.Adj (p x) (p y)
  · obtain ⟨y, h₁, h₂⟩ := h
    let B := H.comap p
    have hb' : ∀ v, B.degree v ≤ b := fun v =>
      (comap_degree_le H p v).trans (H.maxDegree_le_of_forall_degree_le b hb)
    have h₁w := local_walks_bound A B hb' x
    have h₂w := local_walks_bound B A ha x
    rw [inter_comm] at h₂w
    have hpos : 0 < (A.neighborFinset x ∩ B.neighborFinset x).card :=
      card_pos.mpr ⟨y, mem_inter.mpr ⟨(A.mem_neighborFinset _ _).mpr h₁,
        (B.mem_neighborFinset _ _).mpr h₂⟩⟩
    have hba : B.degree x * a ≤ b * a := Nat.mul_le_mul_right a (hb' x)
    rw [Nat.mul_comm b a] at hba
    let blk := ((A.neighborFinset x).biUnion fun u => (B.neighborFinset u).erase x) ∪
               ((B.neighborFinset x).biUnion fun u => (A.neighborFinset u).erase x) ∪
               insert x (A.neighborFinset x ∩ B.neighborFinset x)
    have hblk : blk.card < (univ : Finset V).card := by
      have hc1 := card_union_le
        (((A.neighborFinset x).biUnion fun u => (B.neighborFinset u).erase x) ∪
          ((B.neighborFinset x).biUnion fun u => (A.neighborFinset u).erase x))
        (insert x (A.neighborFinset x ∩ B.neighborFinset x))
      have hc2 := card_union_le
        ((A.neighborFinset x).biUnion fun u => (B.neighborFinset u).erase x)
        ((B.neighborFinset x).biUnion fun u => (A.neighborFinset u).erase x)
      have hc3 := card_insert_le x (A.neighborFinset x ∩ B.neighborFinset x)
      unfold blk
      rw [card_univ]
      rw [add_mul] at hl
      omega
    obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card hblk
    refine ⟨(Equiv.swap x z).trans p, fun u v hu hv => ?_⟩
    obtain ⟨hux, huz, hvx, hvz⟩ := unblocked_swap A B hz u v hu hv
    simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hux huz,
      Equiv.swap_apply_of_ne_of_ne hvx hvz] at hv
    exact hs u v hu hux hvx hv
  · refine ⟨p, fun u v hu hv => ?_⟩
    by_cases hux : u = x
    · subst u; exact h ⟨v, hu, hv⟩
    · by_cases hvx : v = x
      · subst v; exact h ⟨u, hu.symm, hv.symm⟩
      · exact hs u v hu hux hvx hv

private lemma peel_packing {V : Type*} [Fintype V] [DecidableEq V]
    (A H : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel H.Adj]
    {a b : ℕ} (ha : A.maxDegree ≤ a) (hb : H.maxDegree ≤ b)
    (core : ∀ (C : SimpleGraph V) [DecidableRel C.Adj], C ≤ A →
      (∀ x y, C.Adj x y → Fintype.card V ≤ (C.degree x + a) * b) → Packs C H) :
    Packs A H := by
  classical
  let size := fun G : SimpleGraph V => Set.ncard {e : V × V | G.Adj e.1 e.2}
  generalize he : size A = n
  induction n using Nat.strongRecOn generalizing A with
  | ind n ih =>
    by_cases ht : ∀ x y, A.Adj x y → Fintype.card V ≤ (A.degree x + a) * b
    · exact core A le_rfl ht
    · push Not at ht
      obtain ⟨x, y, hxy, hx⟩ := ht
      let C : SimpleGraph V :=
        { Adj := fun u v => A.Adj u v ∧ u ≠ x ∧ v ≠ x
          symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
          loopless := ⟨fun _ h => h.1.ne rfl⟩ }
      have hsub : C ≤ A := fun _ _ h => h.1
      have hl : size C < n := by
        rw [← he]
        exact Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset (show
          {e : V × V | C.Adj e.1 e.2} ⊆ {e : V × V | A.Adj e.1 e.2} from
            fun _ h => h.1)).mpr ⟨(x, y), hxy, fun h => h.2.1 rfl⟩) (Set.toFinite _)
      have hd : ∀ v, A.degree v ≤ a := fun v => (A.degree_le_maxDegree v).trans ha
      have hCdeg : ∀ v, C.degree v ≤ A.degree v := fun v => by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        exact card_le_card fun u hu => (A.mem_neighborFinset _ _).mpr (hsub ((C.mem_neighborFinset _ _).mp hu))
      have hc : C.maxDegree ≤ a :=
        C.maxDegree_le_of_forall_degree_le a fun v => (hCdeg v).trans (hd v)
      obtain ⟨p, hp⟩ := ih _ hl C hc (fun D _ h => core D (h.trans hsub)) rfl
      exact reinsert_vertex A H hd (fun v => (H.degree_le_maxDegree v).trans hb)
        p x hx fun u v huv hu hv => hp u v ⟨huv, hu, hv⟩

private lemma degenerate_packing {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {d : ℕ} (hd : ∀ S : Finset V, S.Nonempty → ∃ x ∈ S, (G₁.neighborFinset x ∩ S).card ≤ d)
    (hn : (d + G₁.maxDegree) * G₂.maxDegree < Fintype.card V) :
    Packs G₁ G₂ := by
  classical
  apply peel_packing G₁ G₂ le_rfl le_rfl
  intro C _ hsub hthick
  let S := univ.filter fun x => 0 < C.degree x
  by_cases hs : S.Nonempty
  · obtain ⟨x, hx, hdeg⟩ := hd S hs
    have sub : C.neighborFinset x ⊆ G₁.neighborFinset x ∩ S := by
      intro y hy
      have h := (C.mem_neighborFinset x y).mp hy
      exact mem_inter.mpr ⟨(G₁.mem_neighborFinset _ _).mpr (hsub h),
        mem_filter.mpr ⟨mem_univ _, (C.degree_pos_iff_exists_adj y).mpr ⟨x, h.symm⟩⟩⟩
    have hle : C.degree x ≤ d := (card_le_card sub).trans hdeg
    obtain ⟨y, hy⟩ := (C.degree_pos_iff_exists_adj x).mp (mem_filter.mp hx).2
    exact False.elim (hn.not_ge ((hthick x y hy).trans (Nat.mul_le_mul_right _
      (Nat.add_le_add_right hle _))))
  · refine ⟨Equiv.refl V, fun x y h _ => ?_⟩
    exact hs ⟨x, mem_filter.mpr ⟨mem_univ _, (C.degree_pos_iff_exists_adj x).mpr ⟨y, h⟩⟩⟩

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (R B : SimpleGraph V)
    [DecidableRel R.Adj] [DecidableRel B.Adj] (x y : V),
    3 ≤ R.maxDegree → 3 ≤ B.maxDegree → (R.maxDegree = 3 ∨ B.maxDegree = 3) →
    ¬R.IsAcyclic → ¬B.IsAcyclic →
    (R.maxDegree + 1) * (B.maxDegree + 1) ≤ Fintype.card V + 1 →
    R.Adj x y → B.Adj x y →
    (∀ a b, R.Adj a b → R.degree x ≤ R.degree a) →
    (∀ a b, R.Adj a b → B.Adj a b → (a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
    (∀ p q, (p = x ∧ q = y) ∨ (p = y ∧ q = x) →
      let links := fun w =>
        (∑ z ∈ R.neighborFinset p, if B.Adj z w then 1 else 0) +
        (∑ z ∈ B.neighborFinset p, if R.Adj z w then 1 else 0)
      let clean := Finset.univ.filter fun w =>
        ¬R.Adj p w ∧ ¬B.Adj p w ∧ ¬R.Adj q w ∧ ¬B.Adj q w ∧ links w = 1
      Fintype.card V ≤ R.degree p * B.maxDegree + B.degree p * R.maxDegree ∧
      2 + 2 * (Fintype.card V + 1 - (R.maxDegree + 1) * (B.maxDegree + 1)) ≤ clean.card) →
    (∀ X : Finset V, (∀ a b, R.Adj a b → a ∈ X ∨ b ∈ X) →
      min R.maxDegree B.maxDegree < X.card) →
    (∀ Y : Finset V, (∀ a b, B.Adj a b → a ∈ Y ∨ b ∈ Y) →
      min R.maxDegree B.maxDegree < Y.card) →
    (∀ d : ℕ, (∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (B.neighborFinset v ∩ S).card ≤ d) →
      Fintype.card V ≤ (d + B.maxDegree) * R.maxDegree) →
    Packs R B

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (R B : SimpleGraph V)
    [DecidableRel R.Adj] [DecidableRel B.Adj] (x y : V),
    4 ≤ R.maxDegree → 4 ≤ B.maxDegree →
    ¬R.IsAcyclic → ¬B.IsAcyclic →
    (R.maxDegree + 1) * (B.maxDegree + 1) ≤ Fintype.card V + 1 →
    R.Adj x y → B.Adj x y →
    (∀ a b, R.Adj a b → R.degree x ≤ R.degree a) →
    (∀ a b, R.Adj a b → B.Adj a b → (a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
    (∀ p q, (p = x ∧ q = y) ∨ (p = y ∧ q = x) →
      let links := fun w =>
        (∑ z ∈ R.neighborFinset p, if B.Adj z w then 1 else 0) +
        (∑ z ∈ B.neighborFinset p, if R.Adj z w then 1 else 0)
      let clean := Finset.univ.filter fun w =>
        ¬R.Adj p w ∧ ¬B.Adj p w ∧ ¬R.Adj q w ∧ ¬B.Adj q w ∧ links w = 1
      Fintype.card V ≤ R.degree p * B.maxDegree + B.degree p * R.maxDegree ∧
      2 + 2 * (Fintype.card V + 1 - (R.maxDegree + 1) * (B.maxDegree + 1)) ≤ clean.card) →
    (∀ X : Finset V, (∀ a b, R.Adj a b → a ∈ X ∨ b ∈ X) →
      min R.maxDegree B.maxDegree < X.card) →
    (∀ Y : Finset V, (∀ a b, B.Adj a b → a ∈ Y ∨ b ∈ Y) →
      min R.maxDegree B.maxDegree < Y.card) →
    (∀ d : ℕ, (∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (B.neighborFinset v ∩ S).card ≤ d) →
      Fintype.card V ≤ (d + B.maxDegree) * R.maxDegree) →
    Packs R B

theorem main : H1 → H2 →
    OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_R1.H2 := by
  intro h1 h2 V _ _ R B _ _ x y hR3 hB3 hRcyc hBcyc hp hRxy hBxy hxmin honly hclean
  by_cases hcovR : ∃ X : Finset V, (∀ a b, R.Adj a b → a ∈ X ∨ b ∈ X) ∧
      X.card ≤ min R.maxDegree B.maxDegree
  · obtain ⟨X, hXc, hXk⟩ := hcovR
    exact cover_BEC R B X hXc hXk hp
  push Not at hcovR
  by_cases hcovB : ∃ Y : Finset V, (∀ a b, B.Adj a b → a ∈ Y ∨ b ∈ Y) ∧
      Y.card ≤ min R.maxDegree B.maxDegree
  · obtain ⟨Y, hYc, hYk⟩ := hcovB
    exact packs_symm (cover_BEC B R Y hYc (by rwa [min_comm]) (by rwa [Nat.mul_comm]))
  push Not at hcovB
  by_cases hdegB : ∃ d : ℕ,
      (∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (B.neighborFinset v ∩ S).card ≤ d) ∧
      (d + B.maxDegree) * R.maxDegree < Fintype.card V
  · obtain ⟨d, hd, hlt⟩ := hdegB
    exact packs_symm (degenerate_packing B R hd hlt)
  push Not at hdegB
  by_cases h3 : R.maxDegree = 3 ∨ B.maxDegree = 3
  · exact h1 R B x y hR3 hB3 h3 hRcyc hBcyc hp hRxy hBxy hxmin honly hclean hcovR hcovB hdegB
  · exact h2 R B x y (by omega) (by omega) hRcyc hBcyc hp hRxy hBxy hxmin honly hclean hcovR hcovB hdegB

end OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_R1_H2_R3
