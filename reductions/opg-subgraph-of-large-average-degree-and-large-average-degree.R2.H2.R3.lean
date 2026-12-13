import OMAReductions.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2

/-!
# Minimum-Degree and Girth-Split Reduction of Thomassen's Conjecture (`g ≥ 4`)

Reduces Thomassen's girth/average-degree conjecture for `g ≥ 4` by unconditionally proving the
classical minimum-degree extraction lemma: every finite graph of average degree at least `2 * m`
(`m ≥ 1`) contains a nonempty induced subgraph of minimum degree at least `m`, and lifting any
subgraph back preserves vertex count, edge count, and girth. This splits `g ≥ 4` under a
minimum-degree hypothesis into:
- `H1`: `g = 4` (Kühn–Osthus girth `> 4` regime), and
- `H2`: `5 ≤ g` (open Thomassen conjecture).
-/

namespace OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2_H2_R3

open Classical

private noncomputable def edgeFinsetOn {V : Type} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)

private lemma card_edgeFinsetOn_erase_add {V : Type} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (v : V) :
    (edgeFinsetOn G S).card ≤
      (edgeFinsetOn G (S.erase v)).card + (S ∩ G.neighborFinset v).card := by
  have hsub : edgeFinsetOn G S ⊆
      edgeFinsetOn G (S.erase v) ∪ (S ∩ G.neighborFinset v).image (fun w => s(v, w)) := by
    intro e he
    rw [edgeFinsetOn, Finset.mem_filter] at he
    rcases he with ⟨heG, heS⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp heG
      have haS : a ∈ S := heS a (Sym2.mem_mk_left a b)
      have hbS : b ∈ S := heS b (Sym2.mem_mk_right a b)
      rw [Finset.mem_union]
      by_cases hav : a = v
      · right
        subst hav
        refine Finset.mem_image.mpr ⟨b, Finset.mem_inter.mpr ⟨hbS, (G.mem_neighborFinset a b).mpr hadj⟩, rfl⟩
      · by_cases hbv : b = v
        · right
          subst hbv
          refine Finset.mem_image.mpr ⟨a, Finset.mem_inter.mpr ⟨haS, (G.mem_neighborFinset b a).mpr hadj.symm⟩, ?_⟩
          exact Sym2.eq_swap
        · left
          rw [edgeFinsetOn, Finset.mem_filter]
          refine ⟨heG, fun w hw => ?_⟩
          rcases Sym2.mem_iff.mp hw with rfl | rfl
          · exact Finset.mem_erase.mpr ⟨hav, haS⟩
          · exact Finset.mem_erase.mpr ⟨hbv, hbS⟩
  calc (edgeFinsetOn G S).card
      ≤ (edgeFinsetOn G (S.erase v) ∪ (S ∩ G.neighborFinset v).image (fun w => s(v, w))).card :=
        Finset.card_le_card hsub
    _ ≤ (edgeFinsetOn G (S.erase v)).card + ((S ∩ G.neighborFinset v).image (fun w => s(v, w))).card :=
        Finset.card_union_le _ _
    _ ≤ (edgeFinsetOn G (S.erase v)).card + (S ∩ G.neighborFinset v).card :=
        Nat.add_le_add_left Finset.card_image_le _

private lemma exists_min_degree_subset {V : Type} [Fintype V] (G : SimpleGraph V)
    {m : ℕ} (hm : 1 ≤ m)
    (havg : ((2 * m : ℕ) : ℝ) ≤ 2 * (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ)) :
    ∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S, m ≤ (S ∩ G.neighborFinset v).card := by
  have hn_pos : 0 < Fintype.card V := by
    by_contra h0
    have hcard0 : Fintype.card V = 0 := by omega
    rw [hcard0, Nat.cast_zero, div_zero] at havg
    have hpos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
    linarith
  have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hE : m * Fintype.card V ≤ G.edgeFinset.card := by
    have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn_pos
    rw [le_div_iff₀ hnR] at havg
    have havg' : (2 : ℝ) * (m : ℝ) * (Fintype.card V : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
      rw [← hncard]
      push_cast at havg ⊢
      linarith
    have hreal : ((m * Fintype.card V : ℕ) : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hreal
  let ℱ : Finset (Finset V) :=
    Finset.univ.filter (fun S : Finset V => S.Nonempty ∧ m * S.card ≤ (edgeFinsetOn G S).card)
  have huniv : Finset.univ ∈ ℱ := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hn_pos), ?_⟩
    have heq : edgeFinsetOn G Finset.univ = G.edgeFinset := by
      ext e
      simp [edgeFinsetOn]
    rw [heq, Finset.card_univ]
    exact hE
  obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image ℱ Finset.card ⟨Finset.univ, huniv⟩
  rw [Finset.mem_filter] at hSmem
  obtain ⟨_, hSne, hSedge⟩ := hSmem
  refine ⟨S, hSne, fun v hv => ?_⟩
  by_contra hlt
  push Not at hlt
  have herase_ne : (S.erase v).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : edgeFinsetOn G S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [edgeFinsetOn, Finset.mem_filter] at he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he.1
        have ha : a = v := by
          by_contra hne
          have hmem : a ∈ S.erase v := Finset.mem_erase.mpr ⟨hne, he.2 a (Sym2.mem_mk_left a b)⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty a hmem
        have hb : b = v := by
          by_contra hne
          have hmem : b ∈ S.erase v := Finset.mem_erase.mpr ⟨hne, he.2 b (Sym2.mem_mk_right a b)⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty b hmem
        exact hadj.ne (ha.trans hb.symm)
    rw [hzero, Finset.card_empty] at hSedge
    have hScard_pos : 0 < S.card := Finset.Nonempty.card_pos hSne
    have : 0 < m * S.card := Nat.mul_pos (by omega) hScard_pos
    omega
  have hbound := card_edgeFinsetOn_erase_add G S v
  have hcard_erase : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hv
  have hScard1 : 1 ≤ S.card := Finset.Nonempty.card_pos hSne
  have hS'edge : m * (S.erase v).card ≤ (edgeFinsetOn G (S.erase v)).card := by
    rw [hcard_erase, Nat.mul_sub_left_distrib, Nat.mul_one]
    omega
  have hS'mem : S.erase v ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, herase_ne, hS'edge⟩
  have hle := hSmin (S.erase v) hS'mem
  omega

private lemma induce_degree_ge {V : Type} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) (m : ℕ) (hdeg : ∀ v ∈ S, m ≤ (S ∩ G.neighborFinset v).card)
    (u : ↑(S : Set V)) : m ≤ (G.induce (S : Set V)).degree u := by
  have hsub : S ∩ G.neighborFinset u.val ⊆
      ((G.induce (S : Set V)).neighborFinset u).image Subtype.val := by
    intro w hw
    rw [Finset.mem_inter, G.mem_neighborFinset] at hw
    refine Finset.mem_image.mpr ⟨⟨w, hw.1⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hw.2
  have hle := Finset.card_le_card hsub
  have himg := Finset.card_image_le (f := (Subtype.val : ↑(S : Set V) → V))
    (s := (G.induce (S : Set V)).neighborFinset u)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at himg
  exact le_trans (hdeg u.val u.property) (le_trans hle himg)

private lemma lift_subgraph {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (H' : (G.induce (S : Set V)).Subgraph) (k g : ℕ)
    (hne : H'.verts.Nonempty)
    (havg : (k : ℝ) ≤ 2 * (H'.edgeSet.ncard : ℝ) / (H'.verts.ncard : ℝ))
    (hgirth : (g : ℕ∞) < H'.coe.egirth) :
    ∃ H : G.Subgraph, H.verts.Nonempty ∧
      (k : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ) ∧ (g : ℕ∞) < H.coe.egirth := by
  let ι := SimpleGraph.Embedding.induce (G := G) (S : Set V)
  let H : G.Subgraph := H'.map ι.toHom
  have hverts_eq : H.verts = Subtype.val '' H'.verts := rfl
  have hverts_ncard : H.verts.ncard = H'.verts.ncard := by
    rw [hverts_eq]
    exact (Subtype.val_injective.injOn).ncard_image
  have hedge_eq : H.edgeSet = Sym2.map Subtype.val '' H'.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      constructor
      · intro he
        rw [SimpleGraph.Subgraph.mem_edgeSet] at he
        rcases he with ⟨a, b, hab, rfl, rfl⟩
        exact ⟨s(a, b), hab, rfl⟩
      · rintro ⟨e', he', heq⟩
        induction e' using Sym2.ind with
        | _ a b =>
          rw [Sym2.map_mk, Sym2.eq_iff] at heq
          rw [SimpleGraph.Subgraph.mem_edgeSet]
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨a, b, he', rfl, rfl⟩
          · exact ⟨b, a, H'.adj_symm he', rfl, rfl⟩
  have hedge_ncard : H.edgeSet.ncard = H'.edgeSet.ncard := by
    rw [hedge_eq]
    exact ((Sym2.map.injective Subtype.val_injective).injOn).ncard_image
  have hbij : Function.Bijective (fun x : H'.verts => (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : H.verts)) := by
    constructor
    · intro x y hxy
      have hval : x.1.1 = y.1.1 := congrArg (Subtype.val : H.verts → V) hxy
      exact Subtype.ext (Subtype.ext hval)
    · rintro ⟨v, ⟨u, hu, rfl⟩⟩
      exact ⟨⟨u, hu⟩, rfl⟩
  let eV : H'.verts ≃ H.verts := Equiv.ofBijective _ hbij
  let φ : H'.coe ≃g H.coe :=
    { toEquiv := eV
      map_rel_iff' := by
        intro x y
        change H.Adj (eV x).1 (eV y).1 ↔ H'.Adj x.1 y.1
        change (∃ a b, H'.Adj a b ∧ a.1 = x.1.1 ∧ b.1 = y.1.1) ↔ H'.Adj x.1 y.1
        constructor
        · rintro ⟨a, b, hab, ha, hb⟩
          have ha' : a = x.1 := Subtype.ext ha
          have hb' : b = y.1 := Subtype.ext hb
          rwa [← ha', ← hb']
        · intro hxy
          exact ⟨x.1, y.1, hxy, rfl, rfl⟩ }
  have hegirth : H'.coe.egirth ≤ H.coe.egirth := by
    rw [SimpleGraph.le_egirth]
    intro v p hp
    have hq : (p.map φ.symm.toHom).IsCycle := hp.map φ.symm.injective
    have hle := SimpleGraph.egirth_le_length hq
    simpa [SimpleGraph.Walk.length_map] using hle
  refine ⟨H, hne.image Subtype.val, ?_, lt_of_lt_of_le hgirth hegirth⟩
  rw [hverts_ncard, hedge_ncard]
  exact havg

/-- Girth `g = 4` (Kühn–Osthus regime) under a minimum-degree hypothesis. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ m : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Nonempty V → (∀ v : V, m ≤ G.degree v) →
      ∃ H : G.Subgraph, H.verts.Nonempty ∧
        (k : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ) ∧ (4 : ℕ∞) < H.coe.egirth

/-- Girth `5 ≤ g` (open Thomassen conjecture) under a minimum-degree hypothesis. -/
def H2 : Prop :=
  ∀ g k : ℕ, 5 ≤ g → 0 < k → ∃ m : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Nonempty V → (∀ v : V, m ≤ G.degree v) →
      ∃ H : G.Subgraph, H.verts.Nonempty ∧
        (k : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ) ∧ (g : ℕ∞) < H.coe.egirth

theorem main :
    H1 → H2 → OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2.H2 := by
  intro h1 h2 g k hg hk
  have hmin : ∃ m : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      Nonempty V → (∀ v : V, m ≤ G.degree v) →
        ∃ H : G.Subgraph, H.verts.Nonempty ∧
          (k : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ) ∧ (g : ℕ∞) < H.coe.egirth := by
    by_cases hg4 : g = 4
    · subst hg4
      exact h1 k hk
    · exact h2 g k (by omega) hk
  obtain ⟨m, hm⟩ := hmin
  let m' : ℕ := max 1 m
  refine ⟨2 * m', fun V _ G havg => ?_⟩
  obtain ⟨S, hSne, hSdeg⟩ := exists_min_degree_subset G (le_max_left 1 m) havg
  have hneS : Nonempty ↑(S : Set V) := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
  have hdegS : ∀ u : ↑(S : Set V), m ≤ (G.induce (S : Set V)).degree u := fun u =>
    le_trans (le_max_right 1 m) (induce_degree_ge G S m' hSdeg u)
  obtain ⟨H', hH'ne, hH'avg, hH'girth⟩ := hm ↑(S : Set V) (G.induce (S : Set V)) hneS hdegS
  exact lift_subgraph G S H' k g hH'ne hH'avg hH'girth

end OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2_H2_R3
