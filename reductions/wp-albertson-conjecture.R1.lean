import OMAStatements.S_wp_albertson_conjecture

/-!
# Universe Descent to `Fin m`, Unconditional `n ≤ 2` Planarity, and `n ≤ 16` vs. `17 ≤ n` Split (`R1`)

Unconditionally proves:
1. Universe descent: every finite simple graph `G` on `V : Type u` is isomorphic via
   `Fintype.equivFin V` to a graph `G'` on `Fin (Fintype.card V) : Type 0` with identical
   `chromaticNumber` and `crossingNumber`.
2. Exact small-chromatic base case `n ≤ 2`: `⊤ : SimpleGraph (Fin n)` has at most one edge, so
   every drawing has empty `crossingPoints`, whence `crossingNumber (⊤ : SimpleGraph (Fin n)) = 0`.

Splits the remaining `3 ≤ n` regime on `Fin m` into `3 ≤ n ≤ 16` (`H1`) and `17 ≤ n` (`H2`).
-/

namespace OMA.R_wp_albertson_conjecture_R1

open OMA.S_wp_albertson_conjecture

private def transportDrawing {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (iso : G ≃g H) (d : Drawing G) : Drawing H where
  pos w := d.pos (iso.symm w)
  injective_pos := d.injective_pos.comp iso.symm.injective
  edgeCurve e := d.edgeCurve ⟨Sym2.map iso.symm e.1, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      change G.Adj (iso.symm u) (iso.symm v)
      exact iso.symm.map_rel_iff.mpr he⟩
  endpoints := by
    intro e u v he
    have he' : Sym2.map iso.symm e.1 = s(iso.symm u, iso.symm v) := by
      rw [he]; rfl
    exact d.endpoints _ (iso.symm u) (iso.symm v) he'
  no_vertex_interior := by
    intro e t ht0 ht1 w
    exact d.no_vertex_interior _ t ht0 ht1 (iso.symm w)

private lemma transportDrawing_crossingPoints {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (iso : G ≃g H) (d : Drawing G) :
    (transportDrawing iso d).crossingPoints = d.crossingPoints := by
  ext p
  constructor
  · rintro ⟨e₁, e₂, t₁, t₂, hne, h1, h2, hnv⟩
    refine ⟨⟨Sym2.map iso.symm e₁.1, _⟩, ⟨Sym2.map iso.symm e₂.1, _⟩, t₁, t₂, ?_, h1, h2, ?_⟩
    · intro heq
      apply hne
      apply Subtype.ext
      have hmap : Sym2.map iso.symm e₁.1 = Sym2.map iso.symm e₂.1 := congrArg Subtype.val heq
      have h1' : Sym2.map iso (Sym2.map iso.symm e₁.1) = e₁.1 := by
        rw [Sym2.map_map]; simp
      have h2' : Sym2.map iso (Sym2.map iso.symm e₂.1) = e₂.1 := by
        rw [Sym2.map_map]; simp
      rw [← h1', ← h2', hmap]
    · intro w
      simpa [transportDrawing] using hnv (iso w)
  · rintro ⟨e₁, e₂, t₁, t₂, hne, h1, h2, hnv⟩
    let f₁ : H.edgeSet := ⟨Sym2.map iso e₁.1, by
      rcases e₁ with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        change H.Adj (iso u) (iso v)
        exact iso.map_rel_iff.mpr he⟩
    let f₂ : H.edgeSet := ⟨Sym2.map iso e₂.1, by
      rcases e₂ with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        change H.Adj (iso u) (iso v)
        exact iso.map_rel_iff.mpr he⟩
    have hfne : f₁ ≠ f₂ := by
      intro heq
      apply hne
      apply Subtype.ext
      have hmap : Sym2.map iso e₁.1 = Sym2.map iso e₂.1 := congrArg Subtype.val heq
      have h1' : Sym2.map iso.symm (Sym2.map iso e₁.1) = e₁.1 := by
        rw [Sym2.map_map]; simp
      have h2' : Sym2.map iso.symm (Sym2.map iso e₂.1) = e₂.1 := by
        rw [Sym2.map_map]; simp
      rw [← h1', ← h2', hmap]
    have hf1mem : Sym2.map iso.symm f₁.1 ∈ G.edgeSet := by
      have heq : Sym2.map iso.symm f₁.1 = e₁.1 := by dsimp [f₁]; rw [Sym2.map_map]; simp
      rw [heq]; exact e₁.2
    have hf2mem : Sym2.map iso.symm f₂.1 ∈ G.edgeSet := by
      have heq : Sym2.map iso.symm f₂.1 = e₂.1 := by dsimp [f₂]; rw [Sym2.map_map]; simp
      rw [heq]; exact e₂.2
    have hback1 : (⟨Sym2.map iso.symm f₁.1, hf1mem⟩ : G.edgeSet) = e₁ := by
      apply Subtype.ext; dsimp [f₁]; rw [Sym2.map_map]; simp
    have hback2 : (⟨Sym2.map iso.symm f₂.1, hf2mem⟩ : G.edgeSet) = e₂ := by
      apply Subtype.ext; dsimp [f₂]; rw [Sym2.map_map]; simp
    refine ⟨f₁, f₂, t₁, t₂, hfne, ?_, ?_, ?_⟩
    · simpa [transportDrawing, hback1] using h1
    · simpa [transportDrawing, hback2] using h2
    · intro w; exact hnv (iso.symm w)

private lemma crossingNumber_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (iso : G ≃g H) : crossingNumber G = crossingNumber H := by
  unfold crossingNumber
  congr 1
  ext n
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨transportDrawing iso d, by rw [transportDrawing_crossingPoints]⟩
  · rintro ⟨d, rfl⟩
    exact ⟨transportDrawing iso.symm d, by rw [transportDrawing_crossingPoints]⟩

private noncomputable def lineDrawing (n : ℕ) (hn : n ≤ 2) :
    Drawing (⊤ : SimpleGraph (Fin n)) where
  pos i := ((i.val : ℝ), 0)
  injective_pos := by
    intro i j h
    have h1 : (i.val : ℝ) = (j.val : ℝ) := congrArg Prod.fst h
    exact Fin.ext (by exact_mod_cast h1)
  edgeCurve e :=
    { toFun := fun t => ((t : ℝ), 0)
      continuous_toFun := Continuous.prodMk continuous_subtype_val continuous_const }
  endpoints := by
    intro e u v he
    have huv : u ≠ v := by
      have hadj : (⊤ : SimpleGraph (Fin n)).Adj u v := by
        have hm := e.2
        rw [he] at hm
        exact hm
      exact hadj
    have hcases : (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) := by omega
    rcases hcases with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · left; simp [hu, hv]
    · right; simp [hu, hv]
  no_vertex_interior := by
    intro e t ht0 ht1 w hEq
    have h1 : (t : ℝ) = (w.val : ℝ) := congrArg Prod.fst hEq
    have ht0' : (t : ℝ) ≠ 0 := fun h => ht0 (Subtype.ext h)
    have ht1' : (t : ℝ) ≠ 1 := fun h => ht1 (Subtype.ext h)
    have h0 : w.val = 0 ∨ w.val = 1 := by omega
    rcases h0 with h | h <;> simp [h] at h1
    · exact ht0 h1
    · exact ht1 h1

private lemma crossingNumber_top_eq_zero_of_le_two {n : ℕ} (hn : n ≤ 2) :
    crossingNumber (⊤ : SimpleGraph (Fin n)) = 0 := by
  have hempty : (lineDrawing n hn).crossingPoints = ∅ := by
    ext p
    simp only [Drawing.crossingPoints, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨e₁, e₂, _, _, hne, _, _, _⟩
    apply hne
    apply Subtype.ext
    rcases e₁ with ⟨e₁, he₁⟩
    rcases e₂ with ⟨e₂, he₂⟩
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        change u₁ ≠ v₁ at he₁
        change u₂ ≠ v₂ at he₂
        have hu1 : (u₁.val = 0 ∧ v₁.val = 1) ∨ (u₁.val = 1 ∧ v₁.val = 0) := by omega
        have hu2 : (u₂.val = 0 ∧ v₂.val = 1) ∨ (u₂.val = 1 ∧ v₂.val = 0) := by omega
        rcases hu1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hu2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · have : u₁ = u₂ := Fin.ext (by omega)
          have : v₁ = v₂ := Fin.ext (by omega)
          simp [*]
        · have : u₁ = v₂ := Fin.ext (by omega)
          have : v₁ = u₂ := Fin.ext (by omega)
          simp [*, Sym2.eq_swap]
        · have : u₁ = v₂ := Fin.ext (by omega)
          have : v₁ = u₂ := Fin.ext (by omega)
          simp [*, Sym2.eq_swap]
        · have : u₁ = u₂ := Fin.ext (by omega)
          have : v₁ = v₂ := Fin.ext (by omega)
          simp [*]
  have hmem : (0 : ℕ∞) ∈ { k : ℕ∞ | ∃ d : Drawing (⊤ : SimpleGraph (Fin n)),
      (d.crossingPoints.encard : ℕ∞) = k } :=
    ⟨lineDrawing n hn, by simp [hempty]⟩
  exact le_antisymm (sInf_le hmem) bot_le

/-- Albertson conjecture on canonical vertex sets `Fin m` for `3 ≤ n ≤ 16`. -/
def H1 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (n : ℕ), 3 ≤ n → n ≤ 16 →
    G.chromaticNumber = (n : ℕ∞) →
    crossingNumber (⊤ : SimpleGraph (Fin n)) ≤ crossingNumber G

/-- Albertson conjecture on canonical vertex sets `Fin m` for `17 ≤ n`. -/
def H2 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (n : ℕ), 17 ≤ n →
    G.chromaticNumber = (n : ℕ∞) →
    crossingNumber (⊤ : SimpleGraph (Fin n)) ≤ crossingNumber G

theorem main : H1 → H2 → type_of% @OMA.S_wp_albertson_conjecture.main := by
  intro h1 h2 V _ _ G n hchi
  by_cases hn2 : n ≤ 2
  · rw [crossingNumber_top_eq_zero_of_le_two hn2]
    exact bot_le
  · let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
    let iso : G ≃g G' := SimpleGraph.Iso.map e G
    have hchi' : G'.chromaticNumber = (n : ℕ∞) := by
      have hcol_iff : ∀ k : ℕ, G.Colorable k ↔ G'.Colorable k := fun k =>
        ⟨fun ⟨c⟩ => ⟨SimpleGraph.Coloring.mk (fun w => c (iso.symm w)) fun h =>
          c.valid (iso.symm.map_rel_iff.mpr h)⟩,
         fun ⟨c⟩ => ⟨SimpleGraph.Coloring.mk (fun v => c (iso v)) fun h =>
          c.valid (iso.map_rel_iff.mpr h)⟩⟩
      have h1' : G'.chromaticNumber ≤ G.chromaticNumber := by
        rw [hchi]
        exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr
          ((hcol_iff n).mp (SimpleGraph.chromaticNumber_le_iff_colorable.mp (le_of_eq hchi)))
      have h2' : G.chromaticNumber ≤ G'.chromaticNumber := by
        cases h : G'.chromaticNumber with
        | top => exact le_top
        | coe k =>
          exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr
            ((hcol_iff k).mpr (SimpleGraph.chromaticNumber_le_iff_colorable.mp (le_of_eq h)))
      exact (le_antisymm h1' h2').trans hchi
    rw [crossingNumber_eq_of_iso iso]
    by_cases hn16 : n ≤ 16
    · exact h1 (Fintype.card V) G' n (by omega) hn16 hchi'
    · exact h2 (Fintype.card V) G' n (by omega) hchi'

end OMA.R_wp_albertson_conjecture_R1
