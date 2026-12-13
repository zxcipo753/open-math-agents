import OMAReductions.R_Erdos561_erdos_561_R1_H2_R2_H2_R1_H2_R1

/-!
Peel a vertex paying the current diagonal whenever possible. The first
unpaid diagonal gives two hub sets and a residual graph of critical degree.
An independent constraint comes from removing matchings after hub deletion.
-/

open SimpleGraph Finset
open private forest hit_card spoke_adj without edges Matching total avoiding enoughPairs fibre
  diagonal_nonempty diagonalIndices diagonal matching_of_copy edges_of_copy forest_edge_count
  from OMAReductions.R_Erdos561_erdos_561_R1_H2_R2

namespace OMA.R_Erdos561_erdos_561_R1_H2_R2_H2_R1_H2_R1_H2_R1

private def below {V : Type} (G : SimpleGraph V) (a : ℕ) : Prop :=
  ∀ v, (G.neighborSet v).ncard < a

private def splits {V : Type} (G : SimpleGraph V) (a b : ℕ) : Prop :=
  ∃ R ≤ G, below R a ∧ below (G \ R) b

/-- A forest cannot fit if each of its first i+1 stars must meet one of i hubs. -/
private theorem block {V : Type} [Fintype V] {s : ℕ} {n : Fin s → ℕ}
    (hn : Antitone n) (i : Fin s) (B : Finset V) (hc : B.card ≤ i.val)
    (G : SimpleGraph V) (h : below (without G B) (n i)) :
    ¬ (forest n).IsContained G := by
  classical
  rintro ⟨e⟩
  have hhit : (Iic i).card ≤ B.card := by
    apply hit_card n e.injective
    intro j hj
    by_contra! he
    let v := e ⟨j, 0⟩
    let f (a : Fin (n j)) : (without G B).neighborSet v :=
      ⟨e ⟨j, a.succ⟩, e.toHom.map_adj (spoke_adj n j a), he 0, he _⟩
    have hf : Function.Injective f := by
      intro a b hab
      have hx := congrArg (fun z : Σ k, Fin (n k + 1) => z.2.val)
        (e.injective (congrArg Subtype.val hab))
      exact Fin.ext (by simpa using hx)
    have hle := Nat.card_le_card_of_injective f hf
    rw [Nat.card_fin, Nat.card_coe_set_eq] at hle
    exact (h v).not_ge ((hn (mem_Iic.mp hj)).trans hle)
  rw [Fin.card_Iic] at hhit
  omega

private theorem smaller {V : Type} [Fintype V] {G H : SimpleGraph V} {a : ℕ}
    (h : G ≤ H) (hb : below H a) : below G a :=
  fun v => lt_of_le_of_lt (Set.ncard_le_ncard (show G.neighborSet v ⊆ H.neighborSet v
    from fun _ hx => h hx)) (hb v)

private theorem split_hubs {V : Type} [Fintype V] {s t : ℕ} {n : Fin s → ℕ}
    {m : Fin t → ℕ} (hn : Antitone n) (hm : Antitone m) (i : Fin s) (j : Fin t)
    (G : SimpleGraph V) (B : Finset V) (hc : B.card = i.val + j.val)
    (split : splits (without G B) (n i) (m j)) : avoiding G n m := by
  classical
  obtain ⟨R, hr, ha, hb⟩ := split
  obtain ⟨A, hA, he⟩ := exists_subset_card_eq (show i.val ≤ B.card by omega)
  let T := R ⊔ (G \ without G A)
  have hT : T ≤ G := sup_le (fun _ _ h => (hr h).1) sdiff_le
  refine ⟨T, hT, block hn i A he.le T (smaller ?_ ha),
    block hm j (B \ A) (by rw [card_sdiff_of_subset hA]; omega) (G \ T) (smaller ?_ hb)⟩
  · intro u v h
    rcases h with ⟨h | h, hu, hv⟩
    · exact h
    · exact (h.2 ⟨h.1, hu, hv⟩).elim
  · rintro u v ⟨⟨hg, ht⟩, hu, hv⟩
    have h := Classical.byContradiction (p := (without G A).Adj u v)
      (fun he' => ht (Or.inr ⟨hg, he'⟩))
    exact ⟨⟨hg, fun h' => hu (mem_sdiff.mpr ⟨h', h.2.1⟩),
      fun h' => hv (mem_sdiff.mpr ⟨h', h.2.2⟩)⟩, fun h' => ht (Or.inl h')⟩

/-- If deleting any subgraph of maximum degree d preserves the second forest,
peel d disjoint matchings, each supplied by a fresh copy of the forest. -/
private theorem packing {V : Type} [Fintype V] {t : ℕ} {m : Fin t → ℕ}
    (hm : ∀ j, 1 ≤ m j) (d : ℕ) (G : SimpleGraph V)
    (h : ∀ R ≤ G, below R (d + 1) → (forest m).IsContained (G \ R)) :
    d * t + (∑ j, m j) ≤ edges G := by
  have copy : (forest m).IsContained G := by
    simpa using h ⊥ bot_le (by intro v; simp)
  induction d generalizing G with
  | zero =>
    have he := edges_of_copy _ _ copy
    rwa [forest_edge_count, ← zero_add (∑ j, m j), ← zero_mul t] at he
  | succ d ih =>
    obtain ⟨M, hM, hmatch, hsize⟩ := matching_of_copy G m hm copy
    have step : ∀ R ≤ G \ M, below R (d + 1) → (forest m).IsContained ((G \ M) \ R) := by
      intro R hr hb
      have eq : (G \ M) \ R = G \ (R ⊔ M) := by
        ext x y
        simp only [sdiff_adj, sup_adj]
        tauto
      rw [eq]
      apply h _ (sup_le (hr.trans sdiff_le) hM)
      intro v
      rw [neighborSet_sup]
      have h1 : (M.neighborSet v).ncard ≤ 1 :=
        (Set.ncard_le_one (Set.toFinite _)).mpr (fun _ hx _ hy => hmatch hx hy)
      exact lt_of_le_of_lt (Set.ncard_union_le _ _) (by have := hb v; omega)
    have hcopy : (forest m).IsContained (G \ M) := by
      simpa using step ⊥ bot_le (by intro v; simp)
    have lower := ih (G \ M) step hcopy
    have es : edges (G \ M) = edges G - edges M := by
      rw [edges, edgeSet_sdiff, Set.ncard_sdiff (edgeSet_mono hM)]
      rfl
    have sub : edges M ≤ edges G := Set.ncard_mono (edgeSet_mono hM)
    rw [Nat.succ_mul]
    omega

private theorem profile {V : Type} [Fintype V] {s t : ℕ} {n : Fin s → ℕ}
    {m : Fin t → ℕ} (hn : Antitone n) (hn2 : ∀ i, 2 ≤ n i) (hm : ∀ j, 1 ≤ m j)
    (G : SimpleGraph V) (force : ¬ avoiding G n m) (i : Fin s)
    (B : Finset V) (hc : B.card ≤ i.val) :
    (n i - 1) * t + (∑ j, m j) ≤ edges (without G B) := by
  classical
  apply packing hm
  intro R hr hb
  rw [Nat.sub_add_cancel (by have := hn2 i; omega)] at hb
  by_contra h
  let T := R ⊔ (G \ without G B)
  apply force
  have eq : G \ T = without G B \ R := by
    ext u v
    change (G.Adj u v ∧ ¬ (R.Adj u v ∨ G.Adj u v ∧ ¬ (G.Adj u v ∧ u ∉ B ∧ v ∉ B))) ↔
      (G.Adj u v ∧ u ∉ B ∧ v ∉ B) ∧ ¬ R.Adj u v
    tauto
  refine ⟨T, sup_le (fun _ _ h' => (hr h').1) sdiff_le,
    block hn i B hc T (smaller ?_ hb), eq.symm ▸ h⟩
  rintro u v ⟨h' | h', hu, hv⟩
  · exact h'
  · exact (h'.2 ⟨h'.1, hu, hv⟩).elim

private theorem peel {V : Type} [Fintype V] (G : SimpleGraph V) (B : Finset V)
    (v : V) [DecidableEq V] :
    edges (without G (insert v B)) + ((without G B).neighborSet v).ncard ≤
      edges (without G B) := by
  let H := without G B
  let J := without G (insert v B)
  have sub : J ≤ H := fun _ _ h =>
    ⟨h.1, fun hx => h.2.1 (mem_insert_of_mem hx), fun hy => h.2.2 (mem_insert_of_mem hy)⟩
  let f : H.neighborSet v → (H.edgeSet \ J.edgeSet : Set (Sym2 V)) :=
    fun x => ⟨s(v, x.val), x.2, fun h => h.2.1 (mem_insert_self ..)⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with h' | h'
    · exact h'.2
    · exact h'.2.trans h'.1
  have hl := Nat.card_le_card_of_injective f hf
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_sdiff (edgeSet_mono sub)] at hl
  have le := Set.ncard_mono (edgeSet_mono sub)
  change J.edgeSet.ncard + (H.neighborSet v).ncard ≤ H.edgeSet.ncard
  omega

/-- The total edge deficit forces a first failure to pay a diagonal.
Record the budget already spent, so its residual is below the tail sum. -/
private theorem shortfall {V : Type} [Fintype V] {s t : ℕ} {n : Fin s → ℕ}
    {m : Fin t → ℕ} (hs : 3 ≤ s) (ht : 1 ≤ t) (hn : ∀ i, 2 ≤ n i)
    (hm : ∀ j, 1 ≤ m j) (G : SimpleGraph V) (he : edges G < total n m) :
    ∃ (i : Fin s) (j : Fin t) (B : Finset V), B.card = i.val + j.val ∧
      diagonal n m (B.card + 2) = n i + m j - 1 ∧
      edges (without G B) + (∑ k ∈ Ico 2 (B.card + 2), diagonal n m k) ≤ edges G ∧
      below (without G B) (n i + m j - 1) := by
  classical
  by_contra fail
  have step (k : ℕ) (hk : k ≤ s + t - 1) :
      ∃ B : Finset V, B.card = k ∧
        edges (without G B) + (∑ l ∈ Ico 2 (k + 2), diagonal n m l) ≤ edges G := by
    induction k with
    | zero =>
      have h0 : without G ∅ = G := by
        ext x y
        change (G.Adj x y ∧ x ∉ (∅ : Finset V) ∧ y ∉ (∅ : Finset V)) ↔ G.Adj x y
        simp
      exact ⟨∅, rfl, by simp [h0]⟩
    | succ k ih =>
      obtain ⟨B, hc, hbudget⟩ := ih (by omega)
      have ne := diagonal_nonempty (s := s) (t := t) (j := k + 2) (by omega) ht
        (mem_Icc.mpr ⟨by omega, by omega⟩)
      obtain ⟨⟨i,j⟩, hp, hd⟩ := exists_mem_eq_sup _ ne (fun p => n p.1 + m p.2 - 1)
      change diagonal n m (k + 2) = n i + m j - 1 at hd
      have hij : i.val + 1 + (j.val + 1) = k + 2 := (mem_filter.mp hp).2
      have bad : ¬ below (without G B) (n i + m j - 1) := by
        intro h
        exact fail ⟨i, j, B, by omega, by rwa [hc], by rwa [hc], h⟩
      unfold below at bad
      push Not at bad
      obtain ⟨v, hv⟩ := bad
      have fresh : v ∉ B := by
        intro hvB
        have z : (without G B).neighborSet v = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ h => h.2.1 hvB
        rw [z, Set.ncard_empty] at hv
        have := hn i
        have := hm j
        omega
      refine ⟨insert v B, by rw [card_insert_of_notMem fresh, hc], ?_⟩
      rw [show k.succ + 2 = (k + 2) + 1 by omega, sum_Ico_succ_top (by omega), hd]
      have hpeel := peel G B v
      omega
  obtain ⟨B, _, hB⟩ := step (s + t - 1) le_rfl
  have eq : Ico 2 (s + t - 1 + 2) = Icc 2 (s + t) := by
    ext x
    simp only [mem_Ico, mem_Icc]
    omega
  rw [eq] at hB
  unfold total at he
  omega

/-- The degree splitting problem with one unit of slack, or with both
capacities even. At zero capacity all edges go to the other side. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (a b : ℕ), 2 ≤ a → 1 ≤ b →
    below G (a + b - 1) →
    (below G (a + b - 2) ∨ b = 1 ∨ (Odd a ∧ Odd b)) → splits G a b

/-- The remaining hosts have a critical residual on a maximizing diagonal.
They survive the matching bound after every red hub deletion. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] {s t : ℕ}, 3 ≤ s → 1 ≤ t →
    ∀ (n : Fin s → ℕ) (m : Fin t → ℕ), Antitone n → Antitone m →
      (∀ i, 2 ≤ n i) → (∀ j, 1 ≤ m j) → (∃ j, m j = 1) → (∃ j, 2 ≤ m j) →
      (∀ a, 2 ≤ a → (∀ i, a ≤ n i) → (a - 1) * s + 1 < t) →
      ¬ enoughPairs n m →
      ∀ G : SimpleGraph V, edges G < total n m →
        (¬ ∃ M ≤ G, Matching M ∧ s + t - 1 ≤ edges M) →
        (∃ M ≤ G, Matching M ∧ t + 1 ≤ edges M) →
        (∀ (S : Set V) (C : Type) (_ : Fintype C) (_ : DecidableEq C) (f : (Sᶜ : Set V) → C),
          (∀ u v : (Sᶜ : Set V), G.Adj u v → f u = f v) →
          S.ncard + (∑ c : C, (fibre f c).ncard / 2) < s + t - 1 →
          ¬ (t - 1 ≤ S.ncard ∨
            ∃ (a : ℕ) (R : Finset C) (b : C → ℕ),
              2 ≤ a ∧ (∀ i, a ≤ n i) ∧ (∀ c ∈ R, b c ≤ (fibre f c).ncard) ∧
              S.ncard + (∑ c ∈ R, b c) + (∑ c ∈ Finset.univ \ R, (fibre f c).ncard / 2) < t ∧
              ∑ c ∈ R, ((fibre f c).ncard - b c) / (a + 1) < s)) →
        (∀ (i : Fin s) (A : Finset V), A.card ≤ i.val →
          (n i - 1) * t + (∑ j, m j) ≤ edges (without G A)) →
        ∀ (i : Fin s) (j : Fin t) (B : Finset V), B.card = i.val + j.val →
          diagonal n m (B.card + 2) = n i + m j - 1 →
          edges (without G B) + (∑ k ∈ Ico 2 (B.card + 2), diagonal n m k) ≤ edges G →
          2 ≤ m j → ¬ (Odd (n i) ∧ Odd (m j)) →
          below (without G B) (n i + m j - 1) →
          (∃ v, ((without G B).neighborSet v).ncard = n i + m j - 2) →
          ¬ splits (without G B) (n i) (m j) →
          avoiding G n m

theorem main : H1 → H2 → OMA.R_Erdos561_erdos_561_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro split critical V _ s t hs ht n m hna hma hn hm hm1 hm2 hgap hpair G he hlo hhi hsep
  obtain ⟨i, j, B, hc, hd, hcost, hb⟩ := shortfall hs ht hn hm G he
  by_contra force
  have ns : ¬ splits (without G B) (n i) (m j) :=
    fun h => force (split_hubs hna hma i j G B hc h)
  have bad := mt (split _ _ _ (hn i) (hm j) hb) ns
  have hlt : ¬ below (without G B) (n i + m j - 2) := fun h => bad (.inl h)
  unfold below at hlt
  push Not at hlt
  obtain ⟨v, hv⟩ := hlt
  have hmj : m j ≠ 1 := fun h => bad (.inr (.inl h))
  exact force (critical hs ht n m hna hma hn hm hm1 hm2 hgap hpair G he hlo hhi hsep
    (profile hna hn hm G force) i j B hc hd hcost (by have := hm j; omega)
    (fun h => bad (.inr (.inr h))) hb ⟨v, by have := hb v; omega⟩ ns)

end OMA.R_Erdos561_erdos_561_R1_H2_R2_H2_R1_H2_R1_H2_R1
