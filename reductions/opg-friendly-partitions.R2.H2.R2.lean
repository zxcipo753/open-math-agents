import OMAReductions.R_opg_friendly_partitions_R2

/-!
# Friendly partitions of quartic graphs

Source: Open Problem Garden, Friendly partitions.

The open remainder `R2.H2` asks for friendly partitions of all large
`r`-regular graphs with `r ≥ 3`. Here we settle the quartic case `r = 4`
completely: every 4-regular graph on at least 8 vertices has a friendly
partition. The cubic case and degrees `r ≥ 5` remain.

In a quartic graph a partition is friendly exactly when each vertex has at
least two neighbours in its own class. The proof has three steps.

* Short dense set. Grow a set `T` with exactly `|T| - 1` edges, adding one
  outside vertex with a single neighbour in `T` at a time. Degree counting
  shows that while every outside vertex sees at most one vertex of `T`, we
  have `3|T| + 2 ≤ n`. So the growth must stop at a set `S` with
  `e(S) ≥ |S|` and `3|S| ≤ n + 4`, hence `|S| ≤ n/2` once `n ≥ 8`.
* Two disjoint cores. Deleting vertices of inner degree at most one keeps
  `e ≥ |·|`, which leaves a nonempty core `T₁ ⊆ S` of minimum inner degree
  two. Its complement still has at least as many edges as vertices, because
  `|T₁| ≤ n/2`. So it contains a second core `T₂`.
* Growth. Take a largest set `B ⊇ T₂` avoiding `T₁` in which every vertex
  has two inner neighbours. A vertex outside `B` with at most one neighbour
  outside `B` has three neighbours in `B`, so it could be added. Hence the
  complement also has minimum inner degree two, and `B` is friendly.
-/

namespace OMA.R_opg_friendly_partitions_R2_H2_R2

open Finset OMA.S_opg_friendly_partitions

/-- The cubic case of the open remainder. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], N ≤ Fintype.card V → G.IsRegularOfDegree 3 →
    ∃ A : Finset V, IsFriendlyPartition G A

/-- Degrees five and higher. -/
def H2 : Prop :=
  ∀ r : ℕ, 5 ≤ r → ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], N ≤ Fintype.card V → G.IsRegularOfDegree r →
    ∃ A : Finset V, IsFriendlyPartition G A

section Basic

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Indicator of adjacency. -/
private def ad (v u : V) : ℕ := if G.Adj v u then 1 else 0

/-- Number of neighbours of `v` inside `S`. -/
private def nb (S : Finset V) (v : V) : ℕ := ∑ u ∈ S, ad G v u

/-- Twice the number of edges inside `S`. -/
private def ee (S : Finset V) : ℕ := ∑ v ∈ S, nb G S v

omit [Fintype V] [DecidableEq V] in
private theorem ad_symm (v u : V) : ad G v u = ad G u v := by
  unfold ad
  simp only [G.adj_comm]

omit [Fintype V] [DecidableEq V] in
private theorem ad_self (v : V) : ad G v v = 0 := by
  simp [ad]

omit [Fintype V] [DecidableEq V] in
private theorem ad_le (v u : V) : ad G v u ≤ 1 := by
  unfold ad; split <;> omega

omit [Fintype V] in
private theorem nb_insert (S : Finset V) (w v : V) (hw : w ∉ S) :
    nb G (insert w S) v = ad G v w + nb G S v := by
  unfold nb; rw [sum_insert hw]

omit [Fintype V] [DecidableEq V] in
private theorem nb_mono {S T : Finset V} (h : S ⊆ T) (v : V) : nb G S v ≤ nb G T v :=
  sum_le_sum_of_subset h

omit [Fintype V] [DecidableEq V] in
private theorem nb_le_card (S : Finset V) (v : V) : nb G S v ≤ S.card := by
  unfold nb
  calc ∑ u ∈ S, ad G v u ≤ ∑ _u ∈ S, 1 := sum_le_sum fun u _ => ad_le G v u
    _ = S.card := by simp

omit [Fintype V] [DecidableEq V] in
private theorem cross (A B : Finset V) :
    ∑ v ∈ A, nb G B v = ∑ u ∈ B, nb G A u := by
  unfold nb
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => ad_symm G v u

omit [Fintype V] in
private theorem ee_insert (T : Finset V) (w : V) (hw : w ∉ T) :
    ee G (insert w T) = ee G T + 2 * nb G T w := by
  unfold ee
  rw [sum_insert hw, nb_insert G T w w hw, ad_self]
  have h1 : ∑ v ∈ T, nb G (insert w T) v = ∑ v ∈ T, ad G v w + ∑ v ∈ T, nb G T v := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => nb_insert G T w v hw
  have h2 : ∑ v ∈ T, ad G v w = nb G T w := by
    unfold nb
    exact sum_congr rfl fun v _ => ad_symm G v w
  rw [h1, h2]
  ring

private theorem nb_split (A : Finset V) (v : V) :
    nb G A v + nb G Aᶜ v = nb G univ v := by
  unfold nb
  exact sum_add_sum_compl A _

omit [DecidableEq V] in
private theorem nb_univ (v : V) : nb G univ v = G.degree v := by
  unfold nb ad
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]

/-- Degree sum over `A` splits into inner and outgoing parts. -/
private theorem deg_sum (A : Finset V) (d : ℕ) (hreg : G.IsRegularOfDegree d) :
    d * A.card = ee G A + ∑ u ∈ Aᶜ, nb G A u := by
  have h : ∑ v ∈ A, nb G univ v = d * A.card := by
    rw [sum_congr rfl fun v _ => (nb_univ G v).trans (hreg v), sum_const, smul_eq_mul,
      mul_comm]
  rw [← h, ← cross G A Aᶜ]
  unfold ee
  rw [← sum_add_distrib]
  exact sum_congr rfl fun v _ => (nb_split G A v).symm

/-- A set with at least as many edges as vertices contains a nonempty core of
minimum inner degree two. -/
private theorem core : ∀ (k : ℕ) (S : Finset V), S.card = k → S.Nonempty →
    2 * S.card ≤ ee G S → ∃ T ⊆ S, T.Nonempty ∧ ∀ v ∈ T, 2 ≤ nb G T v := by
  intro k
  induction k with
  | zero => intro S hS hne; exact absurd hS (card_ne_zero.mpr hne)
  | succ k ih =>
    intro S hS hne he
    by_cases hall : ∀ v ∈ S, 2 ≤ nb G S v
    · exact ⟨S, subset_refl _, hne, hall⟩
    push Not at hall
    obtain ⟨v, hv, hlow⟩ := hall
    have hvS : v ∉ S.erase v := notMem_erase v S
    have hins : insert v (S.erase v) = S := insert_erase hv
    have hE := ee_insert G (S.erase v) v hvS
    rw [hins] at hE
    have hnb : nb G (S.erase v) v ≤ nb G S v := nb_mono G (erase_subset v S) v
    have hc : (S.erase v).card + 1 = S.card := card_erase_add_one hv
    have hne' : (S.erase v).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h0
      rw [h0, card_empty] at hc
      have : ee G S = 0 := by
        rw [← hins, h0]
        simp [ee, nb, ad_self]
      omega
    obtain ⟨T, hT, h1, h2⟩ := ih (S.erase v) (by omega) hne' (by omega)
    exact ⟨T, hT.trans (erase_subset v S), h1, h2⟩

end Basic

section Quartic

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Step one: a short set with at least as many edges as vertices. -/
private theorem short (hreg : G.IsRegularOfDegree 4) (hn : 8 ≤ Fintype.card V) :
    ∃ S : Finset V, S.Nonempty ∧ 2 * S.card ≤ ee G S ∧ 3 * S.card ≤ Fintype.card V + 4 := by
  let F := (univ : Finset V).powerset.filter
    (fun T => T.Nonempty ∧ ee G T + 2 = 2 * T.card ∧ 3 * T.card ≤ Fintype.card V + 1)
  have hpos : 0 < Fintype.card V := by omega
  obtain ⟨v0⟩ := Fintype.card_pos_iff.mp hpos
  have hF : ({v0} : Finset V) ∈ F := by
    simp only [F, mem_filter, mem_powerset, subset_univ, true_and, card_singleton]
    refine ⟨singleton_nonempty v0, ?_, by omega⟩
    simp [ee, nb, ad_self]
  obtain ⟨T, hTF, hmax⟩ := exists_max_image F card ⟨_, hF⟩
  simp only [F, mem_filter, mem_powerset, subset_univ, true_and] at hTF
  obtain ⟨hTne, hTe, hTc⟩ := hTF
  by_cases hC : ∀ w ∉ T, nb G T w ≤ 1
  · exfalso
    have hd := deg_sum G T 4 hreg
    have hX : ∑ u ∈ Tᶜ, nb G T u ≤ Tᶜ.card := by
      calc ∑ u ∈ Tᶜ, nb G T u ≤ ∑ _u ∈ Tᶜ, 1 :=
            sum_le_sum fun u hu => hC u (mem_compl.mp hu)
        _ = Tᶜ.card := by simp
    have hcc : Tᶜ.card + T.card = Fintype.card V := by
      rw [card_compl]; have := card_le_univ T; omega
    have hpos' : 0 < ∑ u ∈ Tᶜ, nb G T u := by omega
    obtain ⟨w, hw, hw0⟩ := exists_ne_zero_of_sum_ne_zero (by omega : ∑ u ∈ Tᶜ, nb G T u ≠ 0)
    have hwT : w ∉ T := mem_compl.mp hw
    have hw1 : nb G T w = 1 := by have := hC w hwT; omega
    have hins : insert w T ∈ F := by
      simp only [F, mem_filter, mem_powerset, subset_univ, true_and]
      refine ⟨insert_nonempty w T, ?_, ?_⟩
      · rw [ee_insert G T w hwT, hw1, card_insert_of_notMem hwT]; omega
      · rw [card_insert_of_notMem hwT]; omega
    have := hmax _ hins
    rw [card_insert_of_notMem hwT] at this
    omega
  · push Not at hC
    obtain ⟨y, hy, hy2⟩ := hC
    refine ⟨insert y T, insert_nonempty y T, ?_, ?_⟩
    · rw [ee_insert G T y hy, card_insert_of_notMem hy]; omega
    · rw [card_insert_of_notMem hy]; omega

omit [Fintype V] [DecidableEq V] in
/-- A core has at least as many edges as vertices. -/
private theorem core_ee (T : Finset V) (h : ∀ v ∈ T, 2 ≤ nb G T v) : 2 * T.card ≤ ee G T := by
  unfold ee
  calc 2 * T.card = ∑ _v ∈ T, 2 := by simp [mul_comm]
    _ ≤ _ := sum_le_sum h

/-- Step two: two disjoint cores. -/
private theorem two_cores (hreg : G.IsRegularOfDegree 4) (hn : 8 ≤ Fintype.card V) :
    ∃ T₁ T₂ : Finset V, T₁.Nonempty ∧ T₂.Nonempty ∧ Disjoint T₁ T₂ ∧
      (∀ v ∈ T₁, 2 ≤ nb G T₁ v) ∧ (∀ v ∈ T₂, 2 ≤ nb G T₂ v) := by
  obtain ⟨S, hSne, hSe, hSc⟩ := short G hreg hn
  obtain ⟨T₁, hT₁S, hT₁ne, hT₁⟩ := core G _ S rfl hSne hSe
  have hc1 : 2 * T₁.card ≤ Fintype.card V := by
    have := card_le_card hT₁S; omega
  have hcc : T₁ᶜ.card + T₁.card = Fintype.card V := by
    rw [card_compl]; have := card_le_univ T₁; omega
  -- outgoing edges of `T₁`
  have hd1 := deg_sum G T₁ 4 hreg
  have he1 := core_ee G T₁ hT₁
  have hd2 := deg_sum G T₁ᶜ 4 hreg
  rw [compl_compl] at hd2
  have hx : ∑ u ∈ T₁, nb G T₁ᶜ u = ∑ u ∈ T₁ᶜ, nb G T₁ u := cross G T₁ T₁ᶜ
  have hWe : 2 * T₁ᶜ.card ≤ ee G T₁ᶜ := by omega
  have hWne : T₁ᶜ.Nonempty := by
    rw [← card_pos]; have := card_pos.mpr hT₁ne; omega
  obtain ⟨T₂, hT₂W, hT₂ne, hT₂⟩ := core G _ T₁ᶜ rfl hWne hWe
  refine ⟨T₁, T₂, hT₁ne, hT₂ne, ?_, hT₁, hT₂⟩
  exact disjoint_of_subset_right hT₂W disjoint_compl_right

/-- The quartic case: every 4-regular graph on at least 8 vertices has a
friendly partition. -/
theorem quartic (hn : 8 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree 4) :
    ∃ A : Finset V, IsFriendlyPartition G A := by
  obtain ⟨T₁, T₂, h1ne, h2ne, hdis, h1, h2⟩ := two_cores G hreg hn
  let F := (univ : Finset V).powerset.filter
    (fun B => T₂ ⊆ B ∧ Disjoint B T₁ ∧ ∀ v ∈ B, 2 ≤ nb G B v)
  have hF : T₂ ∈ F := by
    simp only [F, mem_filter, mem_powerset, subset_univ, true_and]
    exact ⟨subset_refl _, hdis.symm, h2⟩
  obtain ⟨B, hBF, hmax⟩ := exists_max_image F card ⟨_, hF⟩
  simp only [F, mem_filter, mem_powerset, subset_univ, true_and] at hBF
  obtain ⟨hB2, hB1, hBin⟩ := hBF
  have hsplit (v : V) : nb G B v + nb G Bᶜ v = 4 := by
    rw [nb_split, nb_univ]; exact hreg v
  have hout : ∀ v ∉ B, 2 ≤ nb G Bᶜ v := by
    intro v hv
    by_contra hlow
    push Not at hlow
    have hvT : v ∉ T₁ := by
      intro hvT
      have hsub : T₁ ⊆ Bᶜ := fun x hx => mem_compl.mpr fun hxB =>
        disjoint_left.mp hB1 hxB hx
      have := nb_mono G hsub v
      have := h1 v hvT
      omega
    have hins : insert v B ∈ F := by
      simp only [F, mem_filter, mem_powerset, subset_univ, true_and]
      refine ⟨hB2.trans (subset_insert v B), ?_, ?_⟩
      · rw [disjoint_insert_left]; exact ⟨hvT, hB1⟩
      · intro u hu
        have hmono := nb_mono G (subset_insert v B) u
        rcases mem_insert.mp hu with rfl | hu
        · have := hsplit u; omega
        · have := hBin u hu; omega
    have := hmax _ hins
    rw [card_insert_of_notMem hv] at this
    omega
  refine ⟨B, h2ne.mono hB2, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := h1ne
    exact ⟨x, mem_compl.mpr fun hxB => disjoint_left.mp hB1 hxB hx⟩
  · intro v
    have htot := card_filter_add_card_filter_not (s := G.neighborFinset v)
      (fun w => (w ∈ B ↔ v ∈ B))
    rw [G.card_neighborFinset_eq_degree, hreg v] at htot
    have hown : 2 ≤ ((G.neighborFinset v).filter (fun w => (w ∈ B ↔ v ∈ B))).card := by
      by_cases hv : v ∈ B
      · have hle : nb G B v ≤ ((G.neighborFinset v).filter (fun w => (w ∈ B ↔ v ∈ B))).card := by
          unfold nb ad
          rw [← card_filter]
          apply card_le_card
          intro w hw
          simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hw ⊢
          exact ⟨hw.2, iff_of_true hw.1 hv⟩
        have := hBin v hv; omega
      · have hle : nb G Bᶜ v ≤ ((G.neighborFinset v).filter (fun w => (w ∈ B ↔ v ∈ B))).card := by
          unfold nb ad
          rw [← card_filter]
          apply card_le_card
          intro w hw
          simp only [mem_filter, mem_compl, SimpleGraph.mem_neighborFinset] at hw ⊢
          exact ⟨hw.2, iff_of_false hw.1 hv⟩
        have := hout v hv; omega
    omega

end Quartic

theorem main : H1 → H2 → OMA.R_opg_friendly_partitions_R2.H2 := by
  intro h1 h2 r hr
  rcases (show r = 3 ∨ r = 4 ∨ 5 ≤ r by omega) with rfl | rfl | h
  · exact h1
  · exact ⟨8, fun V _ _ G _ hn hreg => quartic G hn hreg⟩
  · exact h2 r h

end OMA.R_opg_friendly_partitions_R2_H2_R2
