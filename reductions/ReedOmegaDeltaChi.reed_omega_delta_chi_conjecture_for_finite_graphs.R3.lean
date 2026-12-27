import FormalConjectures.Paper.ReedOmegaDeltaChi

/-
# Minimal-Counterexample Structural Reduction for Reed's Conjecture on Finite Graphs

Proves unconditionally within the reduction:
1. Greedy `(Δ + 1)`-colorability of every finite simple graph, immediately resolving `Δ ≤ ω`
   and all graphs with `Δ ≤ 2`.
2. Strong induction on vertex count establishing that any minimum-order counterexample `G` to
   `2 * χ(G) ≤ ω(G) + Δ(G) + 2` must satisfy `3 ≤ Δ`, `ω < Δ`, connectedness (`G.Connected`),
   vertex-criticality at `k = (ω + Δ + 2) / 2`, and the minimum-degree bound `∀ v, k ≤ G.degree v`.

Splits that strictly narrowed critical class into:
- `H1`: Triangle-free critical minimal counterexamples (`G.CliqueFree 3`).
- `H2`: Triangle-containing critical minimal counterexamples (`3 ≤ G.cliqueNum`).
-/

namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R3

open Finset SimpleGraph

private lemma colorable_maxDegree_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.Colorable (G.maxDegree + 1) := by
  classical
  suffices ∀ S : Finset V, ∃ f : V → Fin (G.maxDegree + 1),
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v by
    obtain ⟨f, hf⟩ := this univ
    exact ⟨SimpleGraph.Coloring.mk f fun {u v} h => hf u (mem_univ _) v (mem_univ _) h⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, Nat.succ_pos _⟩, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨f, hf⟩ := ih
    let used : Finset (Fin (G.maxDegree + 1)) := (G.neighborFinset a ∩ S).image f
    have hlt : used.card < (univ : Finset (Fin (G.maxDegree + 1))).card := by
      rw [card_univ, Fintype.card_fin]
      calc used.card
          ≤ (G.neighborFinset a ∩ S).card := card_image_le
        _ ≤ (G.neighborFinset a).card := card_le_card inter_subset_left
        _ = G.degree a := G.card_neighborFinset_eq_degree a
        _ ≤ G.maxDegree := G.degree_le_maxDegree a
        _ < G.maxDegree + 1 := Nat.lt_succ_self _
    obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card hlt
    refine ⟨fun x => if x = a then c else f x, ?_⟩
    intro u hu v hv huv
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact False.elim (huv.ne (h₁.trans h₂.symm))
    · subst u
      intro hceq
      apply hc
      exact mem_image.mpr ⟨v, mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr huv, (mem_insert.mp hv).resolve_left h₂⟩, hceq.symm⟩
    · subst v
      intro hceq
      apply hc
      exact mem_image.mpr ⟨u, mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr huv.symm, (mem_insert.mp hu).resolve_left h₁⟩, hceq⟩
    · exact hf u ((mem_insert.mp hu).resolve_left h₁) v ((mem_insert.mp hv).resolve_left h₂) huv

private lemma reed_of_colorable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Colorable ((G.cliqueNum + G.maxDegree + 2) / 2)) :
    2 * G.chromaticNumber ≤ (G.cliqueNum : ℕ∞) + G.maxDegree + 2 := by
  have hle : G.chromaticNumber ≤ ((G.cliqueNum + G.maxDegree + 2) / 2 : ℕ) :=
    hc.chromaticNumber_le
  have h2 : 2 * ((G.cliqueNum + G.maxDegree + 2) / 2) ≤ G.cliqueNum + G.maxDegree + 2 := by
    omega
  calc 2 * G.chromaticNumber
      ≤ 2 * (((G.cliqueNum + G.maxDegree + 2) / 2 : ℕ) : ℕ∞) := by
        exact mul_le_mul_right hle 2
    _ = ((2 * ((G.cliqueNum + G.maxDegree + 2) / 2) : ℕ) : ℕ∞) := by
        norm_cast
    _ ≤ ((G.cliqueNum + G.maxDegree + 2 : ℕ) : ℕ∞) := by
        exact_mod_cast h2
    _ = (G.cliqueNum : ℕ∞) + G.maxDegree + 2 := by
        push_cast; ring

private lemma colorable_of_reed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 2 * G.chromaticNumber ≤ (G.cliqueNum : ℕ∞) + G.maxDegree + 2) :
    G.Colorable ((G.cliqueNum + G.maxDegree + 2) / 2) := by
  have hfin : G.chromaticNumber ≠ ⊤ := by
    intro htop
    rw [htop] at h
    have h2top : (2 : ℕ∞) * ⊤ = ⊤ := ENat.mul_top (by decide)
    rw [h2top] at h
    have hne : ((G.cliqueNum : ℕ∞) + G.maxDegree + 2) ≠ ⊤ := by
      have : (G.cliqueNum : ℕ∞) + G.maxDegree + 2 = ((G.cliqueNum + G.maxDegree + 2 : ℕ) : ℕ∞) := by
        push_cast; ring
      rw [this]
      exact ENat.natCast_ne_top _
    exact hne (top_le_iff.mp h)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
  have hmle : m ≤ (G.cliqueNum + G.maxDegree + 2) / 2 := by
    rw [← hm] at h
    have hcast : ((2 * m : ℕ) : ℕ∞) ≤ ((G.cliqueNum + G.maxDegree + 2 : ℕ) : ℕ∞) := by
      simpa [Nat.cast_add, Nat.cast_mul, add_assoc] using h
    have hnat : 2 * m ≤ G.cliqueNum + G.maxDegree + 2 := Nat.cast_le.mp hcast
    omega
  exact G.chromaticNumber_le_iff_colorable.mp (by rw [← hm]; exact_mod_cast hmle)

private lemma induce_cliqueNum_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Set V) :
    (G.induce S).cliqueNum ≤ G.cliqueNum :=
  G.cliqueNum_induce_le S

private lemma induce_maxDegree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableEq S]
    [DecidableRel (G.induce S).Adj] :
    (G.induce S).maxDegree ≤ G.maxDegree := by
  refine (G.induce S).maxDegree_le_of_forall_degree_le G.maxDegree fun v => ?_
  calc (G.induce S).degree v
      = ((G.induce S).neighborFinset v).card := ((G.induce S).card_neighborFinset_eq_degree v).symm
    _ ≤ (G.neighborFinset v.val).card :=
        card_le_card_of_injOn Subtype.val
          (fun u hu => (G.mem_neighborFinset _ _).mpr (((G.induce S).mem_neighborFinset _ _).mp hu))
          Subtype.val_injective.injOn
    _ = G.degree v.val := G.card_neighborFinset_eq_degree v.val
    _ ≤ G.maxDegree := G.degree_le_maxDegree v.val

private lemma colorable_extend_low_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (v : V)
    (hdeg : G.degree v < k)
    (hsub : (G.induce ({v}ᶜ : Set V)).Colorable k) : G.Colorable k := by
  classical
  obtain ⟨c⟩ := hsub
  let used : Finset (Fin k) :=
    (G.neighborFinset v).attach.image fun u => c ⟨u.val, fun h => (G.ne_of_adj ((G.mem_neighborFinset _ _).mp u.property)).symm h⟩
  have hlt : used.card < (univ : Finset (Fin k)).card := by
    rw [card_univ, Fintype.card_fin]
    calc used.card
        ≤ (G.neighborFinset v).attach.card := card_image_le
      _ = (G.neighborFinset v).card := card_attach
      _ = G.degree v := G.card_neighborFinset_eq_degree v
      _ < k := hdeg
  obtain ⟨col, _, hcol⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨SimpleGraph.Coloring.mk (fun x => if hx : x = v then col else c ⟨x, hx⟩) ?_⟩
  intro x y hxy
  by_cases hx : x = v
  · subst hx
    have hy : y ≠ x := hxy.ne.symm
    simp only [dite_true, dif_neg hy]
    intro heq
    apply hcol
    exact mem_image.mpr ⟨⟨y, (G.mem_neighborFinset _ _).mpr hxy⟩, mem_attach _ _, heq.symm⟩
  · by_cases hy : y = v
    · subst hy
      simp only [dif_neg hx, dite_true]
      intro heq
      apply hcol
      exact mem_image.mpr ⟨⟨x, (G.mem_neighborFinset _ _).mpr hxy.symm⟩, mem_attach _ _, heq⟩
    · simp only [dif_neg hx, dif_neg hy]
      exact c.valid hxy

private lemma colorable_of_disconnected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hne : Nonempty V) (hdisc : ¬ G.Connected)
    (hsmall : ∀ (S : Set V) [Fintype S] [DecidableEq S] [DecidableRel (G.induce S).Adj],
      Fintype.card S < Fintype.card V → (G.induce S).Colorable k) :
    G.Colorable k := by
  classical
  obtain ⟨v₀⟩ := hne
  let S : Set V := {x | G.Reachable v₀ x}
  have hS_ne : S.Nonempty := ⟨v₀, SimpleGraph.Reachable.refl v₀⟩
  have hSc_ne : Sᶜ.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    apply hdisc
    have _ : Nonempty V := ⟨v₀⟩
    refine ⟨fun u w => ?_⟩
    have hu : G.Reachable v₀ u := by
      have : u ∈ S := by rw [h]; trivial
      exact this
    have hw : G.Reachable v₀ w := by
      have : w ∈ S := by rw [h]; trivial
      exact this
    exact hu.symm.trans hw
  have hcardS : Fintype.card S < Fintype.card V := by
    obtain ⟨w, hw⟩ := hSc_ne
    have hlt : (S.toFinset).card < (univ : Finset V).card :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun heq => by
        have : w ∈ S.toFinset := by rw [heq]; exact mem_univ w
        exact hw (Set.mem_toFinset.mp this)⟩)
    rw [Set.toFinset_card, card_univ] at hlt
    exact hlt
  have hcardSc : Fintype.card (Sᶜ : Set V) < Fintype.card V := by
    obtain ⟨w, hw⟩ := hS_ne
    have hlt : ((Sᶜ : Set V).toFinset).card < (univ : Finset V).card :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun heq => by
        have : w ∈ (Sᶜ : Set V).toFinset := by rw [heq]; exact mem_univ w
        exact (Set.mem_toFinset.mp this) hw⟩)
    rw [Set.toFinset_card, card_univ] at hlt
    exact hlt
  obtain ⟨c₁⟩ := hsmall S hcardS
  obtain ⟨c₂⟩ := hsmall (Sᶜ) hcardSc
  refine ⟨SimpleGraph.Coloring.mk (fun x => if hx : x ∈ S then c₁ ⟨x, hx⟩ else c₂ ⟨x, hx⟩) ?_⟩
  intro x y hxy
  by_cases hx : x ∈ S
  · have hy : y ∈ S := hx.trans hxy.reachable
    simp only [dif_pos hx, dif_pos hy]
    exact c₁.valid hxy
  · have hy : y ∉ S := fun hy => hx (hy.trans hxy.symm.reachable)
    simp only [dif_neg hx, dif_neg hy]
    exact c₂.valid hxy

private lemma reed_of_maxDegree_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 2) :
    2 * G.chromaticNumber ≤ (G.cliqueNum : ℕ∞) + G.maxDegree + 2 := by
  by_cases h0 : G.maxDegree = 0
  · apply reed_of_colorable
    have hc := colorable_maxDegree_add_one G
    rw [h0] at hc ⊢
    exact hc.mono (by omega)
  · have hedge : ∃ u v, G.Adj u v := by
      by_contra hno
      push Not at hno
      have hdeg0 : G.maxDegree = 0 := Nat.eq_zero_of_le_zero <|
        G.maxDegree_le_of_forall_degree_le 0 fun v => by
          rw [← G.card_neighborFinset_eq_degree]
          have : G.neighborFinset v = ∅ := by
            ext u; simp [SimpleGraph.mem_neighborFinset, hno]
          rw [this]; simp
      exact h0 hdeg0
    obtain ⟨u, v, huv⟩ := hedge
    have hω2 : 2 ≤ G.cliqueNum := by
      have hcl : G.IsClique ({u, v} : Finset V) := by
        intro x hx y hy hxy
        simp only [mem_coe, mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact False.elim (hxy rfl)
        · exact huv
        · exact huv.symm
        · exact False.elim (hxy rfl)
      have hcard2 : ({u, v} : Finset V).card = 2 := card_pair huv.ne
      exact hcard2 ▸ hcl.card_le_cliqueNum
    apply reed_of_colorable
    exact (colorable_maxDegree_add_one G).mono (by omega)

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ G.maxDegree → G.CliqueFree 3 → (G.cliqueNum : ℕ∞) < G.chromaticNumber → G.Connected →
    (∀ v : V, (G.cliqueNum + G.maxDegree + 2) / 2 ≤ G.degree v) →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).Colorable ((G.cliqueNum + G.maxDegree + 2) / 2)) →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).chromaticNumber < G.chromaticNumber) →
    2 * G.chromaticNumber ≤ (G.cliqueNum : ℕ∞) + G.maxDegree + 2

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ G.maxDegree → G.cliqueNum < G.maxDegree → 3 ≤ G.cliqueNum →
    (G.cliqueNum : ℕ∞) < G.chromaticNumber → G.Connected →
    (∀ v : V, (G.cliqueNum + G.maxDegree + 2) / 2 ≤ G.degree v) →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).Colorable ((G.cliqueNum + G.maxDegree + 2) / 2)) →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).chromaticNumber < G.chromaticNumber) →
    2 * G.chromaticNumber ≤ (G.cliqueNum : ℕ∞) + G.maxDegree + 2

theorem main : H1 → H2 →
    type_of% @ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture_for_finite_graphs := by
  intro h1 h2 V _ _ G _
  classical
  suffices ∀ (n : ℕ) {W : Type} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj], Fintype.card W = n →
      2 * H.chromaticNumber ≤ (H.cliqueNum : ℕ∞) + H.maxDegree + 2 by
    exact this (Fintype.card V) G rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ H _ hcard
    by_cases hΔ2 : H.maxDegree ≤ 2
    · exact reed_of_maxDegree_le_two H hΔ2
    by_cases hω : H.maxDegree ≤ H.cliqueNum
    · apply reed_of_colorable
      exact (colorable_maxDegree_add_one H).mono (by omega)
    have hΔ3 : 3 ≤ H.maxDegree := by omega
    have hωlt : H.cliqueNum < H.maxDegree := by omega
    have hne : Nonempty W := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h0 : H.maxDegree = 0 := by
        apply Nat.eq_zero_of_le_zero
        exact H.maxDegree_le_of_forall_degree_le 0 fun v => (IsEmpty.false v).elim
      omega
    have hsmall : ∀ (S : Set W) [Fintype S] [DecidableEq S] [DecidableRel (H.induce S).Adj],
        Fintype.card S < Fintype.card W →
        (H.induce S).Colorable ((H.cliqueNum + H.maxDegree + 2) / 2) := by
      intro S _ _ _ hlt
      have hreed := ih (Fintype.card S) (hcard ▸ hlt) (H.induce S) rfl
      have hcol := colorable_of_reed (H.induce S) hreed
      have hc1 := induce_cliqueNum_le H S
      have hc2 := induce_maxDegree_le H S
      exact hcol.mono (Nat.div_le_div_right (by omega))
    by_cases hconn : H.Connected
    · have hcrit : ∀ v : W,
          (H.induce ({v}ᶜ : Set W)).Colorable ((H.cliqueNum + H.maxDegree + 2) / 2) := by
        intro v
        apply hsmall ({v}ᶜ : Set W)
        have hcardc : Fintype.card ({v}ᶜ : Set W) < Fintype.card W := by
          have hlt : (({v}ᶜ : Set W).toFinset).card < (univ : Finset W).card :=
            card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun heq => by
              have : v ∈ ({v}ᶜ : Set W).toFinset := by rw [heq]; exact mem_univ v
              exact (Set.mem_toFinset.mp this) rfl⟩)
          rw [Set.toFinset_card, card_univ] at hlt
          exact hlt
        exact hcardc
      by_cases hmindeg : ∀ v : W, (H.cliqueNum + H.maxDegree + 2) / 2 ≤ H.degree v
      · by_contra hfail
        have hklt : (((H.cliqueNum + H.maxDegree + 2) / 2 : ℕ) : ℕ∞) < H.chromaticNumber := by
          by_contra hle
          push Not at hle
          exact hfail (reed_of_colorable H (H.chromaticNumber_le_iff_colorable.mp hle))
        have hωχ : (H.cliqueNum : ℕ∞) < H.chromaticNumber := by
          have hωk : H.cliqueNum ≤ (H.cliqueNum + H.maxDegree + 2) / 2 := by omega
          exact lt_of_le_of_lt (Nat.cast_le.mpr hωk) hklt
        have hstrict : ∀ v : W, (H.induce ({v}ᶜ : Set W)).chromaticNumber < H.chromaticNumber :=
          fun v => lt_of_le_of_lt (hcrit v).chromaticNumber_le hklt
        by_cases htf : H.CliqueFree 3
        · exact hfail (h1 H hΔ3 htf hωχ hconn hmindeg hcrit hstrict)
        · have hω3 : 3 ≤ H.cliqueNum := by
            unfold SimpleGraph.CliqueFree at htf
            push Not at htf
            obtain ⟨t, ht⟩ := htf
            exact ht.2 ▸ ht.1.card_le_cliqueNum
          exact hfail (h2 H hΔ3 hωlt hω3 hωχ hconn hmindeg hcrit hstrict)
      · push Not at hmindeg
        obtain ⟨v, hv⟩ := hmindeg
        exact reed_of_colorable H (colorable_extend_low_degree H v hv (hcrit v))
    · exact reed_of_colorable H (colorable_of_disconnected H hne hconn hsmall)

end OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R3
