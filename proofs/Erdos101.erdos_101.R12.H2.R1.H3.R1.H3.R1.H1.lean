import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
# Counting transversal cliques in linear four-point systems

The shadow graph contains an edge-disjoint clique for each block. After a regular
partition we discard irregular and sparse pairs with separate thresholds. A surviving
clique supplies four classes in which greedy embedding gives a positive density of
ordered cliques. Forgetting the order costs a bounded factor. The four-sets containing
a triple from one block contribute only a cubic error.
-/

open Finset SimpleGraph
open scoped Classical

namespace FourBlocks

variable {X : Type}

section
variable [Fintype X]

private def many {Y : Type} [Fintype Y] (k : ℝ) (p : Y → Prop) : Prop :=
  k ≤ ((univ.filter p).card : ℝ)

private lemma combine {Y : Type} [Fintype Y] {k l : ℝ} (hl : 0 ≤ l)
    {p : X → Y → Prop} (h : many k (fun x => many l (p x))) :
    many (k * l) (fun z : X × Y => p z.1 z.2) := by
  unfold many at *
  refine (mul_le_mul_of_nonneg_right h hl).trans ?_
  rw [card_filter (fun z : X × Y => p z.1 z.2), Fintype.sum_prod_type]
  push_cast
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  apply sum_le_sum
  intro x _
  split
  · rename_i hx
    rw [card_filter] at hx
    push_cast at hx
    exact hx
  · positivity

private lemma from_subset {k : ℝ} {p : X → Prop} (s : Finset X)
    (hs : k ≤ (s.card : ℝ)) (hp : ∀ x ∈ s, p x) : many k p :=
  hs.trans (Nat.cast_le.mpr (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, hp x hx⟩))

end

variable (G : SimpleGraph X) [DecidableRel G.Adj]

private def nbr (x : X) (s : Finset X) := s.filter (G.Adj x)

private noncomputable def bad (t : ℝ) (A B : Finset X) :=
  A.filter (fun x => ((nbr G x B).card : ℝ) < t * B.card)

private def dense (t e : ℝ) (A B : Finset X) :=
  G.IsUniform e A B ∧ 2 * t ≤ (G.edgeDensity A B : ℝ)

private lemma bad_le {t e : ℝ} (ht : 0 < t) (he : 0 < e) (het : e ≤ t)
    {A B S : Finset X} (h : dense G t e A B) (hs : S ⊆ B)
    (hS : (B.card : ℝ) * e ≤ S.card) :
    ((bad G t A S).card : ℝ) ≤ A.card * e := by
  let D := bad G t A S
  by_contra! hlt
  have hd := (abs_lt.mp (h.1 (show D ⊆ A from filter_subset ..) hs hlt.le hS)).1
  have hlow : t < (G.edgeDensity D S : ℝ) := by linarith [h.2]
  have hD : (0 : ℝ) < D.card := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ A.card * e) hlt
  have hpos : (0 : ℝ) < S.card := by
    by_contra! hn
    have hz : (S.card : ℝ) = 0 := le_antisymm hn (by positivity)
    rw [edgeDensity_def] at hlow
    push_cast at hlow
    rw [hz, mul_zero, div_zero] at hlow
    exact ht.not_ge hlow.le
  rw [edgeDensity_def] at hlow
  push_cast at hlow
  have hsum : (G.interedges D S).card = ∑ x ∈ D, (nbr G x S).card := by
    simp only [interedges, Rel.interedges, nbr, card_filter, sum_product]
  have hub : ((G.interedges D S).card : ℝ) ≤ (D.card : ℝ) * (t * S.card) := by
    rw [hsum, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => (mem_filter.mp hx).2.le
  linarith [(lt_div_iff₀ (mul_pos hD hpos)).mp hlow]

private lemma good {t : ℝ} {A B : Finset X} {x : X} (h : x ∉ bad G t A B) (hx : x ∈ A) :
    t * B.card ≤ ((nbr G x B).card : ℝ) :=
  le_of_not_gt fun hlt => h (mem_filter.mpr ⟨hx, hlt⟩)

private def complete (z : X × X × X × X) : Prop :=
  G.Adj z.1 z.2.1 ∧ G.Adj z.1 z.2.2.1 ∧ G.Adj z.1 z.2.2.2 ∧
    G.Adj z.2.1 z.2.2.1 ∧ G.Adj z.2.1 z.2.2.2 ∧ G.Adj z.2.2.1 z.2.2.2

variable [DecidableEq X] [Fintype X]

/-- Greedily choose vertices, keeping enough neighbors in every later class. -/
private lemma count {t e m : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (he : 0 < e)
    (he3 : 8 * e ≤ t ^ 3) (hm : 0 < m)
    {A B C D : Finset X}
    (ha : m ≤ A.card) (hb : m ≤ B.card) (hc : m ≤ C.card) (hd : m ≤ D.card)
    (ab : dense G t e A B) (ac : dense G t e A C) (ad : dense G t e A D)
    (bc : dense G t e B C) (bd : dense G t e B D) (cd : dense G t e C D) :
    many ((e * m) ^ 4) (complete G) := by
  have h2 : 8 * e ≤ t ^ 2 := he3.trans (by nlinarith [mul_le_mul_of_nonneg_left ht1 (sq_nonneg t)])
  have h1 : 8 * e ≤ t := h2.trans (by nlinarith)
  have h0 : 8 * e ≤ 1 := h1.trans ht1
  have bad' {P Q S : Finset X} (h : dense G t e P Q) (hs : S ⊆ Q)
      (hS : (Q.card : ℝ) * e ≤ S.card) := bad_le G ht he (by linarith) h hs hS
  have small (S : Finset X) : (S.card : ℝ) * e ≤ S.card := by
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have step {S T : Finset X} (h : t * S.card ≤ (T.card : ℝ)) :
      S.card * e ≤ (T.card : ℝ) := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (by linarith : e ≤ t) (Nat.cast_nonneg _)).trans h
  rw [show (e * m) ^ 4 = e*m * (e*m * (e*m * (e*m))) by ring]
  apply combine (p := fun x (v : X × X × X) => complete G (x,v)) (by positivity)
  let E := bad G t A B ∪ bad G t A C ∪ bad G t A D
  apply from_subset (A \ E)
  · have h : A.card ≤ (A \ E).card +
        ((bad G t A B).card + (bad G t A C).card + (bad G t A D).card) :=
      card_le_card_sdiff_add_card.trans (Nat.add_le_add_left
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
    have h' := Nat.cast_le (α := ℝ) |>.mpr h
    push_cast at h'
    linarith only [h', bad' ab Subset.rfl (small B), bad' ac Subset.rfl (small C),
      bad' ad Subset.rfl (small D), mul_le_mul_of_nonneg_left ha he.le, mul_pos he hm,
      mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg (α := ℝ) A.card)]
  intro x hx
  simp only [E, mem_sdiff, mem_union, not_or] at hx
  have xb := good G hx.2.1.1 hx.1
  have xc := good G hx.2.1.2 hx.1
  have xd := good G hx.2.2 hx.1
  apply combine (p := fun y (v : X × X) => complete G (x,y,v)) (by positivity)
  let F := bad G t B (nbr G x C) ∪ bad G t B (nbr G x D)
  apply from_subset (nbr G x B \ F)
  · have h : (nbr G x B).card ≤ (nbr G x B \ F).card +
        ((bad G t B (nbr G x C)).card + (bad G t B (nbr G x D)).card) :=
      card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (card_union_le _ _) _)
    have h' := Nat.cast_le (α := ℝ) |>.mpr h
    push_cast at h'
    linarith only [h', xb, bad' (S := nbr G x C) bc (filter_subset ..) (step xc),
      bad' (S := nbr G x D) bd (filter_subset ..) (step xd), mul_le_mul_of_nonneg_left hb he.le, mul_pos he hm,
      mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) B.card)]
  intro y hy
  simp only [F, mem_sdiff, mem_union, not_or] at hy
  obtain ⟨hyB, hxy⟩ := mem_filter.mp hy.1
  have yc := good G hy.2.1 hyB
  have yd := good G hy.2.2 hyB
  let U := nbr G y (nbr G x C)
  let W := nbr G y (nbr G x D)
  have hW : t^2 * D.card ≤ (W.card : ℝ) := by
    rw [sq, mul_assoc]
    exact (mul_le_mul_of_nonneg_left xd ht.le).trans yd
  have big : D.card * e ≤ (W.card : ℝ) := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (by linarith : e ≤ t^2) (Nat.cast_nonneg _)).trans hW
  apply combine (p := fun z w : X => complete G (x,y,z,w)) (by positivity)
  apply from_subset (U \ bad G t C W)
  · have h := Nat.cast_le (α := ℝ) |>.mpr
      (card_le_card_sdiff_add_card (s := U) (t := bad G t C W))
    push_cast at h
    have hw : W ⊆ D := (filter_subset ..).trans (filter_subset ..)
    have hu : t^2 * C.card ≤ (U.card : ℝ) := by
      rw [sq, mul_assoc]
      exact (mul_le_mul_of_nonneg_left xc ht.le).trans yc
    linarith only [h, hu, bad' cd hw big, mul_le_mul_of_nonneg_left hc he.le, mul_pos he hm,
      mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) C.card)]
  intro z hz
  obtain ⟨hzU, hzgood⟩ := mem_sdiff.mp hz
  obtain ⟨hzx, hyz⟩ := mem_filter.mp hzU
  obtain ⟨hzC, hxz⟩ := mem_filter.mp hzx
  apply from_subset (nbr G z W)
  · have h : t^3 * D.card ≤ ((nbr G z W).card : ℝ) := by
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left hW ht.le).trans (good G hzgood hzC)
    linarith only [h, mul_le_mul_of_nonneg_left hd he.le,
      mul_le_mul_of_nonneg_right he3 (Nat.cast_nonneg (α := ℝ) D.card), mul_pos he hm]
  intro w hw
  obtain ⟨hwW, hzw⟩ := mem_filter.mp hw
  obtain ⟨hwx, hyw⟩ := mem_filter.mp hwW
  exact ⟨hxy, hxz, (mem_filter.mp hwx).2, hyz, hyw, hzw⟩

/-- Pay separately for irregular edges and for edges of density below twice t. -/
private lemma clean [Nonempty X] {e t : ℝ} (he : 0 < e) (ht : 0 < t)
    {P : Finpartition (univ : Finset X)} (hp : P.IsEquipartition)
    (hu : P.IsUniform G e) (hl : 4 / (8*e) ≤ (P.parts.card : ℝ)) :
    ((G.edgeFinset \ (regularityReduced P G e (2*t)).edgeFinset).card : ℝ) <
      (8*e + 8*t) * (Fintype.card X : ℝ)^2 := by
  let H := regularityReduced P G e (2*e)
  let J := regularityReduced P G e (2*t)
  let S := (P.sparsePairs G (2*t)).biUnion (fun z => G.interedges z.1 z.2)
  have hs : (S.card : ℝ) ≤ 4 * (2*t) * (Fintype.card X : ℝ)^2 := by
    rw [← card_univ]
    exact hp.card_interedges_sparsePairs_le (G := G) (by positivity)
  have hsub : G.edgeFinset \ J.edgeFinset ⊆
      (G.edgeFinset \ H.edgeFinset) ∪ S.image (fun z => s(z.1,z.2)) := by
    intro u hu'
    obtain ⟨hg, hj⟩ := mem_sdiff.mp hu'
    by_cases h : u ∈ H.edgeFinset
    · apply mem_union_right
      induction u using Sym2.ind with
      | _ x y =>
        have hadj := (H.mem_edgeSet).mp (mem_edgeFinset.mp h)
        obtain ⟨hxy, U, hU, V, hV, hx, hy, hne, hreg, _⟩ :=
          (regularityReduced_adj P G e (2*e) x y).mp hadj
        have low : (G.edgeDensity U V : ℝ) < 2*t := by
          by_contra! hh
          exact hj (mem_edgeFinset.mpr (J.mem_edgeSet.mpr
            ⟨hxy, U, hU, V, hV, hx, hy, hne, hreg, hh⟩))
        exact mem_image.mpr ⟨(x,y), mem_biUnion.mpr ⟨(U,V),
          mem_filter.mpr ⟨mem_offDiag.mpr ⟨hU,hV,hne⟩,low⟩,
          mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hxy⟩⟩, rfl⟩
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hg,h⟩)
  have hcard := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hdiff := card_sdiff_add_card_eq_card (edgeFinset_mono
    (show H ≤ G from regularityReduced_le))
  have hr := regularityReduced_edges_card_aux (show 0 < 8*e by positivity) hp
    (by rw [show 8*e/8 = e by ring]; exact hu) hl
  rw [show 8*e/8 = e by ring, show 8*e/4 = 2*e by ring] at hr
  push_cast at hr
  have hcard' := Nat.cast_le (α := ℝ) |>.mpr hcard
  have hdiff' := congrArg Nat.cast (α := ℕ) (β := ℝ) hdiff
  push_cast at hcard' hdiff'
  change ((G.edgeFinset \ J.edgeFinset).card : ℝ) < _
  change 2 * ((G.edgeFinset.card : ℝ) - H.edgeFinset.card) < _ at hr
  linarith only [hcard', hdiff', hr, hs]

/-- A quadratic deletion cost forces a positive density of ordered cliques. -/
private lemma removal (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (Y : Type) [DecidableEq Y] [Fintype Y]
      (F : SimpleGraph Y) [DecidableRel F.Adj], N ≤ Fintype.card Y →
      (∀ H : SimpleGraph Y, ∀ [DecidableRel H.Adj],
        ((F.edgeFinset \ H.edgeFinset).card : ℝ) < ρ * (Fintype.card Y : ℝ)^2 →
          ∃ v, complete H v) →
      many (c * (Fintype.card Y : ℝ)^4) (complete F) := by
  let t := min 1 (ρ/16)
  have ht : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left ..
  let e := t^3/8
  have he : 0 < e := by unfold e; positivity
  have het : 8*e ≤ t^3 := by unfold e; linarith
  have hcost : 8*e + 8*t ≤ ρ := by
    have ht3 : t^3 ≤ t := by nlinarith [mul_le_mul_of_nonneg_left ht1 (sq_nonneg t)]
    linarith [show t ≤ ρ/16 from min_le_right ..]
  let l := ⌈4 / (8*e)⌉₊
  let K := SzemerediRegularity.bound e l + 1
  have hk : 0 < K := Nat.succ_pos _
  refine ⟨(e / (2*K))^4, by positivity, max l (2*K), ?_⟩
  intro Y inst ft F dec hn hF
  obtain ⟨hl, hn'⟩ := max_le_iff.mp hn
  have hY : 0 < Fintype.card Y := lt_of_lt_of_le (by positivity) hn'
  let : Nonempty Y := Fintype.card_pos_iff.mp hY
  obtain ⟨P,hp,hmin,hmax,hu⟩ := szemeredi_regularity F he hl
  have hl' : 4 / (8*e) ≤ (P.parts.card : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hmin)
  have hc := (clean F he ht hp hu hl').trans_le
    (mul_le_mul_of_nonneg_right hcost (sq_nonneg _))
  obtain ⟨⟨a,b,c,d⟩,hab,hac,had,hbc,hbd,hcd⟩ := hF _ hc
  let m := (Fintype.card Y : ℝ) / (2*K)
  have hm : 0 < m := by unfold m; positivity
  have size (x : Y) : m ≤ ((P.part x).card : ℝ) := by
    have hq := hp.average_le_card_part (P.part_mem.mpr (mem_univ x))
    rw [card_univ] at hq
    have hk' : P.parts.card ≤ K := hmax.trans (Nat.le_succ _)
    have hpp : 0 < P.parts.card := card_pos.mpr ⟨_, P.part_mem.mpr (mem_univ x)⟩
    have hmul := Nat.mul_le_mul hq hk'
    have hdiv := Nat.lt_div_mul_add (a := Fintype.card Y) hpp
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2*K)).mpr
    exact_mod_cast (show Fintype.card Y ≤ (P.part x).card * (2*K) by
      rw [← mul_assoc, mul_comm _ 2, mul_assoc]
      omega)
  have pair {x y : Y} (h : (regularityReduced P F e (2*t)).Adj x y) :
      dense F t e (P.part x) (P.part y) := by
    obtain ⟨_,U,hU,V,hV,hx,hy,_,hreg,hden⟩ := (regularityReduced_adj ..).mp h
    rw [P.part_eq_of_mem hU hx, P.part_eq_of_mem hV hy]
    exact ⟨hreg,hden⟩
  rw [← mul_pow, div_mul_eq_mul_div, mul_div_assoc]
  exact count F ht ht1 he het hm (size a) (size b) (size c) (size d)
    (pair hab) (pair hac) (pair had) (pair hbc) (pair hbd) (pair hcd)

variable {α β : Type} [DecidableEq α] {L : Finset α} {V : Finset β} {B : β → Finset α}

private lemma unique_block (lin : ∀ z ∈ V, ∀ w ∈ V, 2 ≤ (B z ∩ B w).card → z = w)
    {z w : β} (hz : z ∈ V) (hw : w ∈ V) {x y : α} (hne : x ≠ y)
    (hx : x ∈ B z) (hy : y ∈ B z) (hx' : x ∈ B w) (hy' : y ∈ B w) : z = w :=
  lin z hz w hw (one_lt_card.mpr ⟨x, mem_inter.mpr ⟨hx,hx'⟩, y, mem_inter.mpr ⟨hy,hy'⟩, hne⟩)

/-- Degrees are bounded by the support size, since partners of a fixed vertex
in distinct blocks are distinct. Sum the degrees on that support. -/
private lemma bounds {δ : ℝ} (hδ : 0 < δ) (hv : V.Nonempty)
    (blocks : ∀ z ∈ V, B z ⊆ L ∧ (B z).card = 4)
    (lin : ∀ z ∈ V, ∀ w ∈ V, 2 ≤ (B z ∩ B w).card → z = w)
    (deg : ∀ z ∈ V, ∀ x ∈ B z, δ * (L.card : ℝ) ≤ (V.filter (fun w => x ∈ B w)).card) :
    δ^2 / 4 * (L.card : ℝ)^2 ≤ V.card ∧ V.card ≤ L.card^2 := by
  let U := V.biUnion B
  let D (x : α) := V.filter (fun z => x ∈ B z)
  have sub : U ⊆ L := biUnion_subset.mpr fun z hz => (blocks z hz).1
  have lower (x : α) (hx : x ∈ U) : δ * (L.card : ℝ) ≤ (D x).card := by
    obtain ⟨z,hz,hxz⟩ := mem_biUnion.mp hx
    exact deg z hz x hxz
  have upper (x : α) : (D x).card ≤ U.card := by
    have partner (z : ↥(D x)) : ∃ y ∈ B z.val, x ≠ y := by
      obtain ⟨hz, _⟩ := mem_filter.mp z.property
      obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < (B z.val).card by
        rw [(blocks z.val hz).2]; decide)
      by_cases e : x = a
      · exact ⟨b,hb,e.symm ▸ hab⟩
      · exact ⟨a,ha,e⟩
    choose f hf hn using partner
    rw [← card_attach]
    refine card_le_card_of_injOn f (fun z _ => mem_biUnion.mpr
      ⟨z.val,(mem_filter.mp z.property).1,hf z⟩) ?_
    intro z _ w _ e
    obtain ⟨hz,hxz⟩ := mem_filter.mp z.property
    obtain ⟨hw,hxw⟩ := mem_filter.mp w.property
    exact Subtype.ext (unique_block lin hz hw (hn z) hxz (hf z) hxw (e.symm ▸ hf w))
  have mass : ∑ x ∈ U, (D x).card = V.card * 4 := by
    simp only [D, card_filter]
    rw [sum_comm]
    refine (sum_congr rfl (g := fun _ => 4) ?_).trans (by simp)
    intro z hz
    rw [← card_filter, show U.filter (fun x => x ∈ B z) = B z by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp fun h => mem_biUnion.mpr ⟨z,hz,h⟩)]
    exact (blocks z hz).2
  constructor
  · obtain ⟨z,hz⟩ := hv
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (B z).card by rw [(blocks z hz).2]; decide)
    have hu := (lower x (mem_biUnion.mpr ⟨z,hz,hx⟩)).trans (Nat.cast_le.mpr (upper x))
    have hsum := sum_le_sum lower
    rw [sum_const, nsmul_eq_mul, ← Nat.cast_sum, mass] at hsum
    push_cast at hsum
    linarith only [hsum, mul_le_mul_of_nonneg_right hu
      (by positivity : 0 ≤ δ * (L.card : ℝ))]
  · have hsum := sum_le_sum (s := U) (fun x _ => upper x)
    rw [mass, sum_const, smul_eq_mul] at hsum
    have h := Nat.mul_le_mul (card_le_card sub) (card_le_card sub)
    rw [sq]
    omega

private def shadow (L : Finset α) (V : Finset β) (B : β → Finset α) : SimpleGraph ↥L where
  Adj x y := x.val ≠ y.val ∧ ∃ z ∈ V, x.val ∈ B z ∧ y.val ∈ B z
  symm := by
    constructor
    rintro x y ⟨hne,z,hz,hx,hy⟩
    exact ⟨hne.symm,z,hz,hy,hx⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Any deletion destroying all cliques loses a different edge in each block. -/
private lemma survives (blocks : ∀ z ∈ V, B z ⊆ L ∧ (B z).card = 4)
    (lin : ∀ z ∈ V, ∀ w ∈ V, 2 ≤ (B z ∩ B w).card → z = w)
    (H : SimpleGraph ↥L) [DecidableRel H.Adj]
    (h : ((shadow L V B).edgeFinset \ H.edgeFinset).card < V.card) :
    ∃ v, complete H v := by
  by_contra no
  have missing (z : ↥V) :
      ∃ a b : ↥L, a.val ∈ B z.val ∧ b.val ∈ B z.val ∧ a.val ≠ b.val ∧ ¬ H.Adj a b := by
    by_contra! full
    apply no
    obtain ⟨hs,hfour⟩ := blocks _ z.property
    obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,eq⟩ := card_eq_four.mp hfour
    have ha : a ∈ B z.val := by simp [eq]
    have hb : b ∈ B z.val := by simp [eq]
    have hc : c ∈ B z.val := by simp [eq]
    have hd : d ∈ B z.val := by simp [eq]
    let x : ↥L := ⟨a,hs ha⟩
    let y : ↥L := ⟨b,hs hb⟩
    let u : ↥L := ⟨c,hs hc⟩
    let v : ↥L := ⟨d,hs hd⟩
    exact ⟨(x,y,u,v),full x y ha hb hab,full x u ha hc hac,full x v ha hd had,
      full y u hb hc hbc,full y v hb hd hbd,full u v hc hd hcd⟩
  choose a b ha hb hn hh using missing
  apply h.not_ge
  rw [← card_attach]
  refine card_le_card_of_injOn (fun z => s(a z,b z)) ?_ ?_
  · intro z _
    refine mem_sdiff.mpr ⟨mem_edgeFinset.mpr ((shadow L V B).mem_edgeSet.mpr
      ⟨hn z,z.val,z.property,ha z,hb z⟩), ?_⟩
    exact fun hu => hh z (H.mem_edgeSet.mp (mem_edgeFinset.mp hu))
  · intro z _ w _ e
    apply Subtype.ext
    apply unique_block lin z.property w.property (hn z) (ha z) (hb z)
    · rcases Sym2.eq_iff.mp e with h' | h'
      · rw [h'.1]; exact ha w
      · rw [h'.1]; exact hb w
    · rcases Sym2.eq_iff.mp e with h' | h'
      · rw [h'.2]; exact hb w
      · rw [h'.2]; exact ha w

private def four (p : ↥L × ↥L × ↥L × ↥L) : Finset α :=
  {p.1.val, p.2.1.val, p.2.2.1.val, p.2.2.2.val}

private lemma project (Q : Finset (↥L × ↥L × ↥L × ↥L))
    (hq : ∀ p ∈ Q, complete (shadow L V B) p) :
    Q.card ≤ 256 * (Q.image four).card ∧
    ∀ T ∈ Q.image four, T ⊆ L ∧ T.card = 4 ∧
      ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ z ∈ V, a ∈ B z ∧ b ∈ B z := by
  have props (T) (ht : T ∈ Q.image four) : T ⊆ L ∧ T.card = 4 ∧
      ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ z ∈ V, a ∈ B z ∧ b ∈ B z := by
    obtain ⟨⟨a,b,c,d⟩,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hq _ hp
    refine ⟨?_,card_eq_four.mpr ⟨a.val,b.val,c.val,d.val,hab.1,hac.1,had.1,
      hbc.1,hbd.1,hcd.1,rfl⟩,?_⟩
    · simpa only [four, insert_subset_iff, singleton_subset_iff] using
        And.intro a.property ⟨b.property,c.property,d.property⟩
    · intro x hx y hy hne
      simp only [four, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl
      all_goals first
        | exact (hne rfl).elim
        | exact hab.2
        | exact hac.2
        | exact had.2
        | exact hbc.2
        | exact hbd.2
        | exact hcd.2
        | exact hab.symm.2
        | exact hac.symm.2
        | exact had.symm.2
        | exact hbc.symm.2
        | exact hbd.symm.2
        | exact hcd.symm.2
  refine ⟨card_le_mul_card_image_of_maps_to (f := four) (fun p hp => mem_image_of_mem _ hp)
    256 ?_,props⟩
  intro T ht
  let f (p : ↥L × ↥L × ↥L × ↥L) := (p.1.val,p.2.1.val,p.2.2.1.val,p.2.2.2.val)
  have inj : Function.Injective f := by
    rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩
    simp [f]
  have hc : (T ×ˢ T ×ˢ T ×ˢ T).card = 256 := by
    simp [card_product, (props T ht).2.1]
  rw [← hc]
  refine card_le_card_of_injOn f ?_ inj.injOn
  intro p hp
  rw [← (mem_filter.mp hp).2]
  simp [f, four]

/-- If a four-set contains a triple of a block, it lies in that block
together with at most one further point. -/
private lemma discard (blocks : ∀ z ∈ V, B z ⊆ L ∧ (B z).card = 4)
    (hv : V.card ≤ L.card ^ 2) (C : Finset (Finset α))
    (hc : ∀ T ∈ C, T ⊆ L ∧ T.card = 4) :
    (C.filter (fun T => ¬ ∀ z ∈ V, (T ∩ B z).card ≤ 2)).card ≤ 32 * L.card ^ 3 := by
  let cover (p : β × α) := (insert p.2 (B p.1)).powerset
  have sub : C.filter (fun T => ¬ ∀ z ∈ V, (T ∩ B z).card ≤ 2) ⊆
      (V ×ˢ L).biUnion cover := by
    intro T hT
    obtain ⟨hT,hbad⟩ := mem_filter.mp hT
    push Not at hbad
    obtain ⟨z,hz,ht⟩ := hbad
    obtain ⟨hs,hfour⟩ := hc T hT
    have hsmall : (T \ B z).card ≤ 1 := by
      have := card_sdiff_add_card_inter T (B z)
      omega
    have hx : ∃ x ∈ T, ∀ y ∈ T \ B z, y = x := by
      by_cases hem : (T \ B z).Nonempty
      · obtain ⟨x,hx⟩ := hem
        exact ⟨x,(mem_sdiff.mp hx).1,fun _ hy => card_le_one.mp hsmall _ hy _ hx⟩
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
      exact ⟨x,hx,fun y hy => (hem ⟨y,hy⟩).elim⟩
    obtain ⟨x,hxT,hx'⟩ := hx
    refine mem_biUnion.mpr ⟨(z,x),mem_product.mpr ⟨hz,hs hxT⟩,mem_powerset.mpr ?_⟩
    intro y hy
    exact mem_insert.mpr (or_iff_not_imp_right.mpr fun hn => hx' y (mem_sdiff.mpr ⟨hy,hn⟩))
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ 32 ?_).trans ?_)
  · intro p hp
    have h := card_insert_le p.2 (B p.1)
    rw [(blocks _ (mem_product.mp hp).1).2] at h
    unfold cover
    rw [card_powerset]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  · rw [card_product]
    exact (Nat.mul_le_mul_right 32 (Nat.mul_le_mul_right L.card hv)).trans (by
      rw [← pow_succ, mul_comm])

end FourBlocks

open FourBlocks

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H3_R1.H1 := by
  intro δ hδ
  obtain ⟨c, hpos, N, hN⟩ := removal (δ^2 / 4) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_ge (16384 / c)
  refine ⟨c / 512, by positivity, max N M, ?_⟩
  intro α β inst L V B hn hv blocks lin deg
  obtain ⟨lo,hi⟩ := bounds hδ hv blocks lin deg
  obtain ⟨hnN,hnM⟩ := max_le_iff.mp hn
  have h := hN ↥L (shadow L V B) (by rwa [Fintype.card_coe]) (by
    intro H _ hsmall
    rw [Fintype.card_coe] at hsmall
    exact survives blocks lin H (Nat.cast_lt (α := ℝ) |>.mp (hsmall.trans_le lo)))
  rw [Fintype.card_coe] at h
  let Q := univ.filter (complete (shadow L V B))
  change c * (L.card : ℝ)^4 ≤ Q.card at h
  obtain ⟨hproj, props⟩ := project (V := V) (B := B) Q (fun _ hp => (mem_filter.mp hp).2)
  let C := Q.image four
  let goodSet (T : Finset α) := ∀ z ∈ V, (T ∩ B z).card ≤ 2
  refine ⟨C.filter goodSet, ?_, ?_⟩
  · have hb := discard blocks hi C (fun T ht => ⟨(props T ht).1,(props T ht).2.1⟩)
    have hs := C.card_filter_add_card_filter_not goodSet
    have hb' : ((C.filter (fun T => ¬ goodSet T)).card : ℝ) ≤ 32 * (L.card : ℝ)^3 := by
      exact_mod_cast hb
    have hproj' : (Q.card : ℝ) ≤ 256 * C.card := by exact_mod_cast hproj
    have hs' : ((C.filter goodSet).card : ℝ) +
        (C.filter (fun T => ¬ goodSet T)).card = C.card := by exact_mod_cast hs
    have hn' : 16384 / c ≤ (L.card : ℝ) := hM.trans (Nat.cast_le.mpr hnM)
    have big := mul_le_mul_of_nonneg_right ((div_le_iff₀ hpos).mp hn')
      (by positivity : 0 ≤ (L.card : ℝ)^3)
    linarith only [h, hb', hproj', hs', big]
  · intro T ht
    obtain ⟨hT,hgood⟩ := mem_filter.mp ht
    obtain ⟨sub,size,pairs⟩ := props T hT
    exact ⟨sub,size,pairs,hgood⟩

