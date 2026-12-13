import OMAStatements.S_opg_lovasz_path_removal_conjecture

/-!
# Reduction `opg-lovasz-path-removal-conjecture.R2`

Proves unconditionally the `k = 0` case of Lovász's path removal conjecture with `f(0) = 2`:
1. Proves that in any connected graph, every shortest path `p : G.Walk x y` (`p.length = G.dist x y`)
   is an induced path (`IsInducedPath p`), since any chord yields a strictly shorter walk via
   `takeUntil`/`dropUntil`.
2. Proves that in any `2`-connected graph (`IsKConnected G 2`), deleting the first step `x₁` of
   an induced path `p : G.Walk x y` leaves `G - {x₁}` connected with at least 2 vertices, yielding
   a neighbor `z ≠ x₁` of `x`; inducedness forces `z ∉ p.support`, proving
   `IsKConnected (G.induce {v | v ∉ p.support}) 0`.

Splits the remaining `1 ≤ k` conjecture at the classical Tutte / Thomassen / Chen-Gould-Yu
boundary:
- `H1`: `k = 1 ∨ k = 2` (resolved connectivity levels), and
- `H2`: `3 ≤ k` (open core).
-/

namespace OMA.R_opg_lovasz_path_removal_conjecture_R2

open OMA.S_opg_lovasz_path_removal_conjecture
open Classical

private lemma mem_support_of_edge_mem {V : Type*} {G : SimpleGraph V} {a b u v : V}
    {w : G.Walk a b} (h : s(u, v) ∈ w.edges) : u ∈ w.support := by
  induction w with
  | nil => simp at h
  | cons hadj rest ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at h
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hrest
    · exact Or.inl rfl
    · exact Or.inr rest.start_mem_support
    · exact Or.inr (ih hrest)

private lemma mem_support_take_or_drop {V : Type*} {G : SimpleGraph V} {x y u v : V}
    (p : G.Walk x y) (hu : u ∈ p.support) (hv : v ∈ p.support) :
    v ∈ (p.takeUntil u hu).support ∨ v ∈ (p.dropUntil u hu).support := by
  have hspec := p.take_spec hu
  rw [← hspec] at hv
  rw [SimpleGraph.Walk.mem_support_append_iff] at hv
  exact hv

private lemma shortest_walk_no_chord_order {V : Type*} {G : SimpleGraph V} {x y u v : V}
    (p : G.Walk x y) (hmin : ∀ q : G.Walk x y, p.length ≤ q.length)
    (hu : u ∈ p.support) (hv : v ∈ (p.dropUntil u hu).support)
    (hadj : G.Adj u v) : s(u, v) ∈ p.edges := by
  by_contra hnot
  let p₁ : G.Walk x u := p.takeUntil u hu
  let r : G.Walk u y := p.dropUntil u hu
  let r₁ : G.Walk u v := r.takeUntil v hv
  let r₂ : G.Walk v y := r.dropUntil v hv
  have hp_len : p₁.length + r.length = p.length := by
    have h := congrArg SimpleGraph.Walk.length (p.take_spec hu)
    simpa only [SimpleGraph.Walk.length_append] using h
  have hr_len : r₁.length + r₂.length = r.length := by
    have h := congrArg SimpleGraph.Walk.length (r.take_spec hv)
    simpa only [SimpleGraph.Walk.length_append] using h
  have hr1_ge2 : 2 ≤ r₁.length := by
    by_contra hlt
    have hle1 : r₁.length ≤ 1 := by omega
    cases hr1 : r₁ with
    | nil =>
      exact G.ne_of_adj hadj rfl
    | cons hadj' rest =>
      rw [hr1] at hle1
      simp only [SimpleGraph.Walk.length_cons] at hle1
      cases rest with
      | nil =>
        have hmem_r1 : s(u, v) ∈ r₁.edges := by
          rw [hr1]
          simp
        have hmem_r : s(u, v) ∈ r.edges := by
          rw [← r.take_spec hv, SimpleGraph.Walk.edges_append]
          exact List.mem_append_left _ hmem_r1
        have hmem_p : s(u, v) ∈ p.edges := by
          rw [← p.take_spec hu, SimpleGraph.Walk.edges_append]
          exact List.mem_append_right _ hmem_r
        exact hnot hmem_p
      | cons _ _ =>
        simp at hle1
  let q : G.Walk x y := p₁.append (.cons hadj r₂)
  have hq_len : q.length = p₁.length + (r₂.length + 1) := by
    simp [q, SimpleGraph.Walk.length_append]
  have hle := hmin q
  omega

private lemma exists_induced_path_of_connected {V : Type} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (x y : V) :
    ∃ p : G.Walk x y, IsInducedPath p := by
  obtain ⟨p₀, hp₀⟩ := hconn.exists_walk_length_eq_dist x y
  let p : G.Walk x y := p₀.bypass
  have hp_path : p.IsPath := p₀.bypass_isPath
  have hp_min : ∀ q : G.Walk x y, p.length ≤ q.length := by
    intro q
    have h1 : p.length ≤ p₀.length := p₀.length_bypass_le_length
    have h2 : G.dist x y ≤ q.length := SimpleGraph.dist_le q
    omega
  refine ⟨p, hp_path, ?_⟩
  intro u hu v hv hadj
  rcases mem_support_take_or_drop p hu hv with hv_take | hv_drop
  · have hu_drop : u ∈ (p.dropUntil v hv).support := by
      by_contra hnot_drop
      have hu_take : u ∈ (p.takeUntil v hv).support := by
        rcases mem_support_take_or_drop p hv hu with h | h
        · exact h
        · exact absurd h hnot_drop
      have hdisj : False := by
        have h1 := congrArg SimpleGraph.Walk.length ((p.takeUntil v hv).take_spec hu_take)
        simp only [SimpleGraph.Walk.length_append] at h1
        have h2 := congrArg SimpleGraph.Walk.length (p.take_spec hv)
        simp only [SimpleGraph.Walk.length_append] at h2
        have h3 := congrArg SimpleGraph.Walk.length ((p.takeUntil u hu).take_spec hv_take)
        simp only [SimpleGraph.Walk.length_append] at h3
        have h4 := congrArg SimpleGraph.Walk.length (p.take_spec hu)
        simp only [SimpleGraph.Walk.length_append] at h4
        have hlen_le1 : ((p.takeUntil u hu).takeUntil v hv_take).length + (p.dropUntil v hv).length ≥ p.length := by
          have := hp_min (((p.takeUntil u hu).takeUntil v hv_take).append (p.dropUntil v hv))
          simpa only [SimpleGraph.Walk.length_append] using this
        have hlen_le2 : ((p.takeUntil v hv).takeUntil u hu_take).length + (p.dropUntil u hu).length ≥ p.length := by
          have := hp_min (((p.takeUntil v hv).takeUntil u hu_take).append (p.dropUntil u hu))
          simpa only [SimpleGraph.Walk.length_append] using this
        have hdrop_pos1 : 0 < ((p.takeUntil v hv).dropUntil u hu_take).length := by
          cases h : (p.takeUntil v hv).dropUntil u hu_take with
          | nil => exact absurd rfl (G.ne_of_adj hadj)
          | cons _ _ => simp
        omega
      exact hdisj.elim
    have hvu := shortest_walk_no_chord_order p hp_min hv hu_drop hadj.symm
    rwa [Sym2.eq_swap] at hvu
  · exact shortest_walk_no_chord_order p hp_min hu hv_drop hadj

private lemma case_k_zero {V : Type} [Fintype V] (G : SimpleGraph V)
    (h2 : IsKConnected G 2) (x y : V) (hxy : x ≠ y) :
    ∃ p : G.Walk x y, IsInducedPath p ∧ IsKConnected (G.induce {v | v ∉ p.support}) 0 := by
  classical
  have hconn : G.Connected := by
    have : Nonempty V := ⟨x⟩
    have h0 := h2.2 ∅ (by simp)
    refine SimpleGraph.Connected.mk fun a b => ?_
    obtain ⟨w⟩ := h0 ⟨a, by simp⟩ ⟨b, by simp⟩
    exact ⟨w.map (SimpleGraph.Embedding.induce _).toHom⟩
  obtain ⟨p, hp⟩ := exists_induced_path_of_connected hconn x y
  refine ⟨p, hp, ?_, fun S hS => absurd hS (Nat.not_lt_zero _)⟩
  cases p with
  | nil => exact absurd rfl hxy
  | cons hadj rest =>
    rename_i x₁
    have hx_not_rest : x ∉ rest.support := by
      have hnodup := hp.1.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
      exact hnodup.1
    have hcard3 : 3 ≤ Fintype.card V := by
      have hlt := h2.1
      rw [Nat.card_eq_fintype_card] at hlt
      omega
    have hex_w : ∃ w : V, w ≠ x ∧ w ≠ x₁ := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ {x, x₁} := by
        intro w _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hwx : w = x
        · exact Or.inl hwx
        · exact Or.inr (hall w hwx)
      have hle := Finset.card_le_card hsub
      have hle2 : ({x, x₁} : Finset V).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ] at hle
      omega
    obtain ⟨w, hwx, hwx1⟩ := hex_w
    have hconn1 := h2.2 {x₁} (by simp)
    have hxx1 : x ≠ x₁ := G.ne_of_adj hadj
    obtain ⟨q⟩ := hconn1 ⟨x, by simp [hxx1]⟩ ⟨w, by simp [hwx1]⟩
    generalize hw_eq : (⟨w, by simp [hwx1]⟩ : ↑((({x₁} : Finset V) : Set V)ᶜ)) = wsub at q
    cases q with
    | nil =>
      have hxw := congrArg Subtype.val hw_eq
      exact absurd hxw hwx
    | @cons _ zsub _ hadj_z _ =>
      rcases zsub with ⟨z, hz_ne⟩
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_singleton] at hz_ne
      have hxz : G.Adj x z := hadj_z
      have hz_not_supp : z ∉ (SimpleGraph.Walk.cons hadj rest).support := by
        intro hz_in
        have hedge : s(x, z) ∈ (SimpleGraph.Walk.cons hadj rest).edges :=
          hp.2 x (SimpleGraph.Walk.start_mem_support _) z hz_in hxz
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at hedge
        rcases hedge with (⟨_, rfl⟩ | ⟨rfl, _⟩) | hrest
        · exact hz_ne rfl
        · exact hxx1 rfl
        · exact hx_not_rest (mem_support_of_edge_mem hrest)
      have : Nonempty ↑{v : V | v ∉ (SimpleGraph.Walk.cons hadj rest).support} :=
        ⟨⟨z, hz_not_supp⟩⟩
      exact Nat.card_pos

/-- Lovász's path removal conjecture for `k = 1` and `k = 2`. -/
def H1 : Prop :=
  ∃ f : ℕ → ℕ, ∀ (k : ℕ), (k = 1 ∨ k = 2) →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      IsKConnected G (f k) → ∀ x y : V, x ≠ y →
      ∃ p : G.Walk x y, IsInducedPath p ∧ IsKConnected (G.induce {v | v ∉ p.support}) k

/-- Lovász's path removal conjecture for `3 ≤ k`. -/
def H2 : Prop :=
  ∃ f : ℕ → ℕ, ∀ (k : ℕ), 3 ≤ k →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      IsKConnected G (f k) → ∀ x y : V, x ≠ y →
      ∃ p : G.Walk x y, IsInducedPath p ∧ IsKConnected (G.induce {v | v ∉ p.support}) k

theorem main : H1 → H2 → type_of% @OMA.S_opg_lovasz_path_removal_conjecture.main := by
  rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
  refine ⟨fun k => if k = 0 then 2 else if k ≤ 2 then f₁ k else f₂ k, ?_⟩
  intro k V _ G hconn x y hxy
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte] at hconn
    exact case_k_zero G hconn x y hxy
  · simp only [hk0, ↓reduceIte] at hconn
    by_cases hk2 : k ≤ 2
    · simp only [hk2, ↓reduceIte] at hconn
      exact hf₁ k (by omega) V G hconn x y hxy
    · simp only [hk2, ↓reduceIte] at hconn
      exact hf₂ k (by omega) V G hconn x y hxy

end OMA.R_opg_lovasz_path_removal_conjecture_R2
