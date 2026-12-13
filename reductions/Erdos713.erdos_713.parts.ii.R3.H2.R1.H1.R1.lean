import OMAReductions.R_Erdos713_erdos_713_parts_ii_R3_H2_R1
import Mathlib

/-!
# Extending copies along a prescribed edge in extremal graphs

Fix a graph J without isolated vertices and mark one edge. An edge of the
host is bad if some set of at most b other vertices meets every copy with
the prescribed edge there. Keep the endpoints of a bad edge and discard
its blocking set by sampling vertices. The retained bad edges form a
J-free graph, so at most 2^(b+2) ex(n,J) edges were bad.

Apply this pruning successively for a finite list of smaller patterns.
The cost is additive, even if patterns repeat. In a minimal witness each
cost is of lower order. Thus the innermost graph can still be dense on
the original scale, and any edge there can be extended outwards, with
the excluded vertices chosen after seeing earlier copies.
-/

namespace OMA.R_Erdos713_erdos_713_parts_ii_R3_H2_R1_H1_R1

open SimpleGraph Finset Filter Asymptotics
open scoped Classical
open OMA.R_Erdos713_erdos_713_parts_ii_R3

/-- Translate the prescribed bits to zero to count the sample space. -/
private theorem prescribe {n : ℕ} (T : Finset (Fin n)) (z : Fin n → Fin 2) :
    2 ^ (n - T.card) ≤
      (univ.filter fun c : Fin n → Fin 2 => ∀ x ∈ T, c x = z x).card := by
  let W := univ.filter fun c : Fin n → Fin 2 => ∀ x ∈ T, c x = 0
  have hW : W.card = 2 ^ (n - T.card) := by
    have aux := card_colorings_fixed 2 0 T
    rw [Fintype.card_fin] at aux
    rw [← aux]
    congr 1
    ext c
    simp [W]
  rw [← hW]
  apply card_le_card_of_injOn (fun c => c + z)
  · intro c hc
    refine mem_filter.mpr ⟨mem_univ _, fun x hx => ?_⟩
    change c x + z x = z x
    rw [(mem_filter.mp hc).2 x hx, zero_add]
  · exact (add_left_injective z).injOn

/-- Quantitative bound, uniform over the host and the marked edge. -/
theorem blocked_bound {n s : ℕ} (X : SimpleGraph (Fin n))
    (J : SimpleGraph (Fin s)) (u v : Fin s) (huv : J.Adj u v)
    (active : ∀ i, ∃ j, J.Adj i j) (b : ℕ) :
    (X.edgeFinset.filter (fun e => ∃ D : Finset (Fin n), D.card ≤ b ∧ Disjoint D e.toFinset ∧
      ∀ f : J.Copy X, s(f u, f v) = e → ∃ i, f i ∈ D)).card ≤ 2 ^ (b+2) * extremalNumber n J := by
  let bad (e : Sym2 (Fin n)) := ∃ D : Finset (Fin n), D.card ≤ b ∧ Disjoint D e.toFinset ∧
    ∀ f : J.Copy X, s(f u, f v) = e → ∃ i, f i ∈ D
  let S := X.edgeFinset.filter bad
  let keep (e : Sym2 (Fin n)) (c : Fin n → Fin 2) : Prop :=
    (∀ x ∈ e.toFinset, c x = 1) ∧
      ∀ f : J.Copy X, s(f u, f v) = e → ∃ i, c (f i) = 0
  have many_selections (e : Sym2 (Fin n)) (h : bad e) :
      2 ^ n ≤ 2 ^ (b+2) * (univ.filter (keep e)).card := by
    obtain ⟨D, hd, dis, hit⟩ := h
    let T := D ∪ e.toFinset
    let z : Fin n → Fin 2 := fun x => if x ∈ D then 0 else 1
    have size : T.card ≤ b + 2 :=
      (card_union_le _ _).trans (Nat.add_le_add hd (by rw [Sym2.card_toFinset]; split <;> decide))
    calc
      2 ^ n ≤ 2 ^ (b+2 + (n-T.card)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2 ^ (b+2) * 2 ^ (n-T.card) := pow_add _ _ _
      _ ≤ _ := by
        refine Nat.mul_le_mul_left _ ((prescribe T z).trans (card_le_card ?_))
        intro c hc
        have pin := (mem_filter.mp hc).2
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
        · intro x hx
          rw [pin x (mem_union_right _ hx)]
          exact if_neg (fun h => disjoint_left.mp dis h hx)
        · intro f he
          obtain ⟨i, hi⟩ := hit f he
          exact ⟨i, (pin _ (mem_union_left _ hi)).trans (if_pos hi)⟩

  have selection_cap (c : Fin n → Fin 2) :
      (S.filter fun e => keep e c).card ≤ extremalNumber n J := by
    have sub : S ⊆ X.edgeFinset := filter_subset _ _
    let Y := X.deleteEdges {e | ¬ keep e c}
    have free : J.Free Y := by
      rintro ⟨f⟩
      have selected (i j : Fin s) (ij : J.Adj i j) : keep s(f i, f j) c :=
        not_not.mp (deleteEdges_adj.mp (show Y.Adj (f i) (f j) from f.toHom.map_adj ij)).2
      obtain ⟨i, hi⟩ := (selected u v huv).2
        ((Copy.ofLE Y X (X.deleteEdges_le _)).comp f) rfl
      obtain ⟨j, ij⟩ := active i
      have h1 := (selected i j ij).1 (f i) (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))
      exact one_ne_zero (h1.symm.trans hi)
    have hsub : (S.filter fun e => keep e c) ⊆ Y.edgeFinset := by
      intro e he
      obtain ⟨hs,hk⟩ := mem_filter.mp he
      simp only [Y, mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_ofPred_eq, not_not]
      exact ⟨mem_edgeFinset.mp (sub hs), hk⟩
    apply (card_le_card hsub).trans
    simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber free

  let C := (univ : Finset (Fin n → Fin 2))
  have hC : C.card = 2 ^ n := by simp [C]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < C.card by rw [hC]; positivity)
  calc
    C.card * S.card = ∑ _e ∈ S, C.card := by simp [mul_comm]
    _ ≤ ∑ e ∈ S, 2 ^ (b+2) * (C.filter (keep e)).card := by
      apply sum_le_sum
      intro e he
      rw [hC]
      exact many_selections e (mem_filter.mp he).2
    _ = 2 ^ (b+2) * ∑ c ∈ C, (S.filter fun e => keep e c).card := by
      rw [← mul_sum, sum_card_filter_swap S C (keep)]
    _ ≤ 2 ^ (b+2) * ∑ _c ∈ C, extremalNumber n J :=
      Nat.mul_le_mul_left _ (sum_le_sum fun c _ =>
        selection_cap c)
    _ = C.card * (2 ^ (b+2) * extremalNumber n J) := by rw [sum_const, smul_eq_mul, mul_left_comm]

variable {r : ℕ}

/-- A list of requests is processed from the outermost graph inwards.
Each request specifies a pattern, a marked edge and a budget. Starting
at any innermost edge, one can then extend in reverse order. -/
theorem build_layers {n : ℕ} {ι : Type} (a : ι → ℕ) (J : ∀ i, SimpleGraph (Fin (a i)))
    (u v : ∀ i, Fin (a i)) (b : ι → ℕ) (active : ∀ i x, ∃ y, (J i).Adj x y)
    (edge : ∀ i, (J i).Adj (u i) (v i)) (ps : List ι) (m : ℕ) (X : SimpleGraph (Fin n))
    (enough : m + (ps.map (fun i => 2 ^ (b i + 2) * extremalNumber n (J i))).sum ≤
      X.edgeFinset.card) :
    ps.foldr (fun i (P : SimpleGraph (Fin n) → Prop) X => ∃ Y ≤ X,
        (∀ e ∈ Y.edgeFinset, ∀ D : Finset (Fin n), D.card ≤ b i → Disjoint D e.toFinset →
          ∃ f : (J i).Copy X, s(f (u i), f (v i)) = e ∧ ∀ j, f j ∉ D) ∧ P Y)
        (fun Y => m ≤ Y.edgeFinset.card) X := by
  induction ps generalizing X with
  | nil => simpa using enough
  | cons i ps ih =>
    let bad (e : Sym2 (Fin n)) := ∃ D : Finset (Fin n), D.card ≤ b i ∧ Disjoint D e.toFinset ∧
      ∀ f : (J i).Copy X, s(f (u i), f (v i)) = e → ∃ j, f j ∈ D
    obtain ⟨Y, eq⟩ : ∃ Y, Y = X.deleteEdges {e | bad e} := ⟨_, rfl⟩
    refine ⟨Y, eq.le.trans (X.deleteEdges_le _), ?_, ih Y ?_⟩
    · intro e he D hd dis
      rw [mem_edgeFinset, eq, edgeSet_deleteEdges] at he
      have good : ¬ bad e := he.2
      by_contra! fail
      exact good ⟨D, hd, dis, fail⟩
    · have bound : (X.edgeFinset.filter bad).card ≤
          2 ^ (b i+2) * extremalNumber n (J i) :=
        blocked_bound X (J i) (u i) (v i) (edge i) (active i) (b i)
      have rest : Y.edgeFinset = X.edgeFinset.filter (fun e => ¬ bad e) := by
        ext e
        simp only [mem_edgeFinset, eq, edgeSet_deleteEdges, Set.mem_sdiff,
          Set.mem_ofPred_eq, mem_filter]
      rw [rest]
      rw [List.map_cons, List.sum_cons] at enough
      have := card_filter_add_card_filter_not (s := X.edgeFinset) bad
      omega

/-- The final graph can retain an arbitrarily large fixed fraction of
the extremal edge count along an unbounded sequence of host orders. -/
theorem persistent_of_minimal (G : SimpleGraph (Fin r)) (α : ℝ)
    (sharp : ¬ (fun n : ℕ => (extremalNumber n G : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α))
    (minimal : ∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ G →
      s + J.edgeFinset.card < r + G.edgeFinset.card →
      (fun n : ℕ => (extremalNumber n J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α)) :
    ∀ (ι : Type) (a : ι → ℕ) (J : ∀ i, SimpleGraph (Fin (a i)))
      (u v : ∀ i, Fin (a i)) (b : ι → ℕ),
      (∀ i, J i ⊑ G ∧ a i + (J i).edgeFinset.card < r + G.edgeFinset.card) →
      (∀ i x, ∃ y, (J i).Adj x y) → (∀ i, (J i).Adj (u i) (v i)) →
      ∀ (ps : List ι) (k : ℕ), ∃ᶠ n : ℕ in atTop, ∃ X : SimpleGraph (Fin n), G.Free X ∧
      ∃ m : ℕ, 0 < m ∧ k * extremalNumber n G ≤ (k+1) * m ∧
      ps.foldr (fun i (P : SimpleGraph (Fin n) → Prop) X => ∃ Y ≤ X,
        (∀ e ∈ Y.edgeFinset, ∀ D : Finset (Fin n), D.card ≤ b i → Disjoint D e.toFinset →
          ∃ f : (J i).Copy X, s(f (u i), f (v i)) = e ∧ ∀ j, f j ∉ D) ∧ P Y)
        (fun Y => m ≤ Y.edgeFinset.card) X := by
  intro ι a J u v b sub active edge ps k
  let cost (xs : List ι) (n : ℕ) := (xs.map (fun i => 2 ^ (b i + 2) * extremalNumber n (J i))).sum
  have small : (fun n : ℕ => (cost ps n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α) := by
    induction ps with
    | nil => simp [cost]
    | cons p ps ih =>
      simpa only [cost, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul] using
        ((minimal _ (J p) (sub p).1 (sub p).2).const_mul_left
          ((2 ^ (b p+2) : ℕ) : ℝ)).add ih
  by_contra no
  apply sharp
  apply IsBigO.trans_isLittleO _ (small.const_mul_left ((k+1 : ℕ) : ℝ))
  refine IsBigO.of_bound 1 ?_
  filter_upwards [not_frequently.mp no] with t ht
  have bound : extremalNumber t G ≤ (k+1) * cost ps t := by
    by_contra! h
    have pos : 0 < extremalNumber t G := (Nat.zero_le _).trans_lt h
    unfold extremalNumber at pos
    obtain ⟨Z, hZ, _⟩ := Finset.lt_sup_iff.mp pos
    unfold extremalNumber at h
    obtain ⟨X, hX, top⟩ := Finset.exists_mem_eq_sup _ ⟨Z, hZ⟩ (fun X : SimpleGraph (Fin t) => X.edgeFinset.card)
    have free : G.Free X := (mem_filter.mp hX).2
    rw [top] at h
    have eq : extremalNumber t G = X.edgeFinset.card := top
    rw [add_mul, one_mul] at h
    have hc : cost ps t < X.edgeFinset.card := by omega
    let m := X.edgeFinset.card - cost ps t
    have hx : m + cost ps t = X.edgeFinset.card := Nat.sub_add_cancel hc.le
    apply ht
    refine ⟨X, free, m, Nat.sub_pos_of_lt hc, ?_, build_layers a J u v b active edge ps m X hx.le⟩
    rw [eq, add_mul, one_mul]
    nlinarith
  rw [one_mul, Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact_mod_cast bound

/-- Inclusion-exclusion through pairs for a linear family. -/
private theorem union_lower {ι V : Type} [DecidableEq V] (T : Finset ι)
    (N : ι → Finset V) (k : ℕ) (size : ∀ i ∈ T, k ≤ (N i).card)
    (lin : ∀ i j, i ≠ j → (N i ∩ N j).card ≤ 1) :
    T.card * k ≤ (T.biUnion N).card + T.card.choose 2 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have overlap : (N i ∩ T.biUnion N).card ≤ T.card := by
      have sub : N i ∩ T.biUnion N ⊆ T.biUnion (fun j => N i ∩ N j) := by
        intro v hv
        obtain ⟨hvi, hvT⟩ := mem_inter.mp hv
        obtain ⟨j,hj,hvj⟩ := mem_biUnion.mp hvT
        exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hvi,hvj⟩⟩
      calc
        _ ≤ _ := (card_le_card sub).trans card_biUnion_le
        _ ≤ ∑ _j ∈ T, 1 := sum_le_sum fun j hj => lin i j (by rintro rfl; contradiction)
        _ = _ := by simp
    have ih' := ih fun j hj => size j (mem_insert_of_mem hj)
    have one := size i (mem_insert_self ..)
    have count := card_union_add_card_inter (N i) (T.biUnion N)
    rw [card_insert_of_notMem hi, biUnion_insert, Nat.add_mul, one_mul,
      show (T.card + 1).choose 2 = T.card + T.card.choose 2 by
        simpa using Nat.choose_succ_succ T.card 1]
    omega

private theorem linear_neighborhoods (G : SimpleGraph (Fin r))
    (square : ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G)
    (a b : Fin r) (ab : a ≠ b) :
    (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  simp only [mem_inter, mem_neighborFinset] at hx hy
  by_contra xy
  let f : Fin 2 ⊕ Fin 2 → Fin r := Sum.elim ![a,b] ![x,y]
  have edges (i j : Fin 2) : G.Adj (f (.inl i)) (f (.inr j)) := by
    fin_cases i <;> fin_cases j
    · exact hx.1
    · exact hy.1
    · exact hx.2
    · exact hy.2
  apply square
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · rintro (i|i) (j|j) h
    · simp [completeBipartiteGraph] at h
    · exact edges i j
    · exact (edges j i).symm
    · simp [completeBipartiteGraph] at h
  · change Function.Injective f
    rintro (i|i) (j|j) h
    · fin_cases i <;> fin_cases j <;> first | rfl | exact (ab h).elim | exact (ab h.symm).elim
    · exact ((edges i j).ne h).elim
    · exact ((edges j i).ne h.symm).elim
    · fin_cases i <;> fin_cases j <;> first | rfl | exact (xy h).elim | exact (xy h.symm).elim

/-- The exceptional-degree hypothesis forces t+1 large neighborhoods on
each side. Pairwise overlaps cost at most one vertex per pair. -/
theorem side_bound (G : SimpleGraph (Fin r))
    (square : ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G) (α : ℝ)
    (drc : ∀ (R : Finset (Fin r)) (t : ℕ), 0 < t →
      (∀ ⦃u v⦄, G.Adj u v → (u ∈ R ↔ v ∉ R)) →
      ∀ E : Finset {v : Fin r // v ∉ R}, E.card ≤ t →
        (∀ v ∉ E, G.degree v.val ≤ t) → α < 2 - 1 / (t : ℝ))
    (t : ℕ) (ht : 0 < t) (cut : 2 - 1 / (t : ℝ) ≤ α) :
    ∀ R : Finset (Fin r), (∀ ⦃u v⦄, G.Adj u v → (u ∈ R ↔ v ∉ R)) →
      (t+1)*(t+1) - (t+1).choose 2 ≤ R.card := by
  intro R cross
  let E := univ.filter fun v : {v : Fin r // v ∉ R} => t < G.degree v.val
  have many : t+1 ≤ E.card := by
    by_contra! few
    apply cut.not_gt (drc R t ht cross E (by omega) ?_)
    intro v hv
    exact le_of_not_gt fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩)
  obtain ⟨f⟩ : Nonempty (Fin (t+1) ↪ ↥E) :=
    Function.Embedding.nonempty_of_card_le (by simpa using many)
  let N (i : Fin (t+1)) := G.neighborFinset (f i).val.val
  have size (i : Fin (t+1)) (_ : i ∈ univ) : t+1 ≤ (N i).card := by
    unfold N; rw [card_neighborFinset_eq_degree]
    exact (mem_filter.mp (f i).property).2
  have lin (i j : Fin (t+1)) (h : i ≠ j) : (N i ∩ N j).card ≤ 1 :=
    linear_neighborhoods G square _ _ fun eq => h (f.injective (Subtype.ext (Subtype.ext eq)))
  have sub : univ.biUnion N ⊆ R := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (cross ((G.mem_neighborFinset _ _).mp hi).symm).mpr (f i).val.property
  have count := union_lower univ N (t+1) size lin
  rw [card_univ, Fintype.card_fin] at count
  exact (Nat.sub_le_iff_le_add.mpr count).trans (card_le_card sub)

private theorem order_bound (G : SimpleGraph (Fin r)) (bip : G.IsBipartite) (k : ℕ)
    (bound : ∀ R : Finset (Fin r), (∀ ⦃u v⦄, G.Adj u v → (u ∈ R ↔ v ∉ R)) →
      k ≤ R.card) : 2 * k ≤ r := by
  obtain ⟨c⟩ := bip
  let R := univ.filter fun x => c x = 0
  have cross : ∀ ⦃u v⦄, G.Adj u v → (u ∈ R ↔ v ∉ R) := by
    intro u v h
    simp only [R, mem_filter, mem_univ, true_and]
    have := c.valid h
    omega
  have left := bound R cross
  have right := bound Rᶜ (by
    intro u v h
    simp only [mem_compl, cross h])
  rw [card_compl, Fintype.card_fin] at right
  have le : R.card ≤ r := by simpa using card_le_univ R
  omega

/-- The open range between 3 / 2 and 5 / 3, restricted to persistent graphs. -/
def H1 : Prop :=
  ∀ (r : ℕ) (F : SimpleGraph (Fin r)), F.IsBipartite →
    12 ≤ r → 9 ≤ F.edgeFinset.card → F.Connected → (∀ v : Fin r, 2 ≤ F.degree v) →
    (∀ (c : F.Coloring (Fin 2)) (k : Fin 2),
      ∃ u₁ u₂ u₃ : Fin r, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
        c u₁ = k ∧ c u₂ = k ∧ c u₃ = k ∧
        3 ≤ F.degree u₁ ∧ 3 ≤ F.degree u₂ ∧ 3 ≤ F.degree u₃) →
    ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ F →
    ∀ α : ℝ, 3 / 2 < α → α < 5 / 3 →
      (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      ¬ (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F →
        s + J.edgeFinset.card < r + F.edgeFinset.card →
        (fun n : ℕ => (extremalNumber n J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α)) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F → 2 ≤ J.edgeFinset.card →
        (2 : ℝ) - ((s - 2 : ℕ) : ℝ) / ((J.edgeFinset.card - 1 : ℕ) : ℝ) < α) →
      (∀ (R : Finset (Fin r)) (t : ℕ), 0 < t →
        (∀ ⦃u v⦄, F.Adj u v → (u ∈ R ↔ v ∉ R)) →
        ∀ E : Finset {v : Fin r // v ∉ R}, E.card ≤ t →
          (∀ v ∉ E, F.degree v.val ≤ t) → α < 2 - 1 / (t : ℝ)) →
      (∀ R : Finset (Fin r), (∀ ⦃u v⦄, F.Adj u v → (u ∈ R ↔ v ∉ R)) →
        6 ≤ R.card) → (∀ (ι : Type) (a : ι → ℕ) (J : ∀ i, SimpleGraph (Fin (a i)))
      (u v : ∀ i, Fin (a i)) (b : ι → ℕ),
      (∀ i, J i ⊑ F ∧ a i + (J i).edgeFinset.card < r + F.edgeFinset.card) →
      (∀ i x, ∃ y, (J i).Adj x y) → (∀ i, (J i).Adj (u i) (v i)) →
      ∀ (ps : List ι) (k : ℕ), ∃ᶠ n : ℕ in atTop, ∃ X : SimpleGraph (Fin n), F.Free X ∧
      ∃ m : ℕ, 0 < m ∧ k * extremalNumber n F ≤ (k+1) * m ∧
      ps.foldr (fun i (P : SimpleGraph (Fin n) → Prop) X => ∃ Y ≤ X,
        (∀ e ∈ Y.edgeFinset, ∀ D : Finset (Fin n), D.card ≤ b i → Disjoint D e.toFinset →
          ∃ f : (J i).Copy X, s(f (u i), f (v i)) = e ∧ ∀ j, f j ∉ D) ∧ P Y)
        (fun Y => m ≤ Y.edgeFinset.card) X) → α ∈ Set.range ((↑) : ℚ → ℝ)

/-- The open range between 5 / 3 and 2, restricted to persistent graphs. -/
def H2 : Prop :=
  ∀ (r : ℕ) (F : SimpleGraph (Fin r)), F.IsBipartite →
    20 ≤ r → 9 ≤ F.edgeFinset.card → F.Connected → (∀ v : Fin r, 2 ≤ F.degree v) →
    (∀ (c : F.Coloring (Fin 2)) (k : Fin 2),
      ∃ u₁ u₂ u₃ : Fin r, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
        c u₁ = k ∧ c u₂ = k ∧ c u₃ = k ∧
        3 ≤ F.degree u₁ ∧ 3 ≤ F.degree u₂ ∧ 3 ≤ F.degree u₃) →
    ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ F →
    ∀ α : ℝ, 5 / 3 < α → α < 2 →
      (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      ¬ (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F →
        s + J.edgeFinset.card < r + F.edgeFinset.card →
        (fun n : ℕ => (extremalNumber n J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α)) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F → 2 ≤ J.edgeFinset.card →
        (2 : ℝ) - ((s - 2 : ℕ) : ℝ) / ((J.edgeFinset.card - 1 : ℕ) : ℝ) < α) →
      (∀ (R : Finset (Fin r)) (t : ℕ), 0 < t →
        (∀ ⦃u v⦄, F.Adj u v → (u ∈ R ↔ v ∉ R)) →
        ∀ E : Finset {v : Fin r // v ∉ R}, E.card ≤ t →
          (∀ v ∉ E, F.degree v.val ≤ t) → α < 2 - 1 / (t : ℝ)) →
      (∀ R : Finset (Fin r), (∀ ⦃u v⦄, F.Adj u v → (u ∈ R ↔ v ∉ R)) →
        10 ≤ R.card) → (∀ (ι : Type) (a : ι → ℕ) (J : ∀ i, SimpleGraph (Fin (a i)))
      (u v : ∀ i, Fin (a i)) (b : ι → ℕ),
      (∀ i, J i ⊑ F ∧ a i + (J i).edgeFinset.card < r + F.edgeFinset.card) →
      (∀ i x, ∃ y, (J i).Adj x y) → (∀ i, (J i).Adj (u i) (v i)) →
      ∀ (ps : List ι) (k : ℕ), ∃ᶠ n : ℕ in atTop, ∃ X : SimpleGraph (Fin n), F.Free X ∧
      ∃ m : ℕ, 0 < m ∧ k * extremalNumber n F ≤ (k+1) * m ∧
      ps.foldr (fun i (P : SimpleGraph (Fin n) → Prop) X => ∃ Y ≤ X,
        (∀ e ∈ Y.edgeFinset, ∀ D : Finset (Fin n), D.card ≤ b i → Disjoint D e.toFinset →
          ∃ f : (J i).Copy X, s(f (u i), f (v i)) = e ∧ ∀ j, f j ∉ D) ∧ P Y)
        (fun Y => m ≤ Y.edgeFinset.card) X) → α ∈ Set.range ((↑) : ℚ → ℝ)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_ii_R3_H2_R1.H1 := by
  intro low high r G bip _ edges conn deg sides square α ha hb big sharp minimal density drc
  have keepAll := persistent_of_minimal G α sharp minimal
  rcases lt_trichotomy α (5 / 3) with lt | eq | gt
  · have bounds := side_bound G square α drc 2 (by decide) (by norm_num; linarith)
    norm_num [Nat.choose_two_right] at bounds
    exact low r G bip (order_bound G bip 6 bounds) edges conn deg sides square α ha lt
      big sharp minimal density drc bounds keepAll
  · exact ⟨5 / 3, by push_cast; exact eq.symm⟩
  · have bounds := side_bound G square α drc 3 (by decide) (by norm_num; linarith)
    norm_num [Nat.choose_two_right] at bounds
    exact high r G bip (order_bound G bip 10 bounds) edges conn deg sides square α gt hb
      big sharp minimal density drc bounds keepAll

end OMA.R_Erdos713_erdos_713_parts_ii_R3_H2_R1_H1_R1
