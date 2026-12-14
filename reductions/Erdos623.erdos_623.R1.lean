import FormalConjectures.ErdosProblems.«623»

/-!
# Canonical-Carrier & Continuum-Threshold Reduction for Erdős Problem 623

Transfers any set mapping `f : Finset X → X` on a carrier `X : Type u` of cardinality `ℵ_ ω`
across universes to the canonical `Type 0` carrier `(ℵ_ ω : Cardinal.{0}).out` via equivalence
transport in `main`, and splits the free-set existence problem across the continuum threshold:
- `H1`: existence of an infinite independent set on `(ℵ_ ω : Cardinal.{0}).out` when `𝔠 < ℵ_ ω`,
- `H2`: existence of an infinite independent set on `(ℵ_ ω : Cardinal.{0}).out` when `ℵ_ ω ≤ 𝔠`.
-/

open Cardinal Ordinal Erdos623
open scoped Cardinal Ordinal

namespace OMA.R_Erdos623_erdos_623_R1

universe u v

private lemma transport_free_set {X : Type u} {Y : Type v} (e : X ≃ Y)
    (f : Finset X → X) (hf : ∀ A : Finset X, f A ∉ A)
    (hY : ∀ g : Finset Y → Y, (∀ A : Finset Y, g A ∉ A) →
      ∃ Z : Set Y, Set.Infinite Z ∧ ∀ B : Finset Y, ↑B ⊆ Z → g B ∉ Z) :
    ∃ W : Set X, Set.Infinite W ∧ ∀ B : Finset X, ↑B ⊆ W → f B ∉ W := by
  let g : Finset Y → Y := fun A => e (f (A.map e.symm.toEmbedding))
  have hg : ∀ A : Finset Y, g A ∉ A := by
    intro A hmem
    have hmem' : f (A.map e.symm.toEmbedding) ∈ A.map e.symm.toEmbedding := by
      rw [Finset.mem_map]
      exact ⟨g A, hmem, by simp [g]⟩
    exact hf (A.map e.symm.toEmbedding) hmem'
  obtain ⟨Z, hZinf, hZind⟩ := hY g hg
  refine ⟨e.symm '' Z, hZinf.image e.symm.injective.injOn, ?_⟩
  intro B hB hfmem
  rcases hfmem with ⟨y, hyZ, hy_eq⟩
  let B' : Finset Y := B.map e.toEmbedding
  have hB'sub : (B' : Set Y) ⊆ Z := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_map] at hz
    rcases hz with ⟨x, hxB, rfl⟩
    rcases hB hxB with ⟨w, hwZ, hw_eq⟩
    have : e.toEmbedding x = w := by simp [← hw_eq]
    rwa [this]
  have hB'map : B'.map e.symm.toEmbedding = B := by
    ext x
    simp [B']
  have hgy : g B' = y := by
    dsimp only [g]
    rw [hB'map, ← hy_eq]
    exact e.apply_symm_apply y
  have : g B' ∈ Z := hgy ▸ hyZ
  exact hZind B' hB'sub this

/-- Canonical-carrier free-set existence when `𝔠 < ℵ_ ω`. -/
def H1 : Prop :=
  (𝔠 : Cardinal.{0}) < (ℵ_ ω : Cardinal.{0}) →
    ∀ (f : Finset (ℵ_ ω : Cardinal.{0}).out → (ℵ_ ω : Cardinal.{0}).out),
      (∀ A : Finset (ℵ_ ω : Cardinal.{0}).out, f A ∉ A) →
      ∃ Y : Set (ℵ_ ω : Cardinal.{0}).out, Set.Infinite Y ∧
        ∀ (B : Finset (ℵ_ ω : Cardinal.{0}).out), ↑B ⊆ Y → f B ∉ Y

/-- Canonical-carrier free-set existence when `ℵ_ ω ≤ 𝔠`. -/
def H2 : Prop :=
  (ℵ_ ω : Cardinal.{0}) ≤ (𝔠 : Cardinal.{0}) →
    ∀ (f : Finset (ℵ_ ω : Cardinal.{0}).out → (ℵ_ ω : Cardinal.{0}).out),
      (∀ A : Finset (ℵ_ ω : Cardinal.{0}).out, f A ∉ A) →
      ∃ Y : Set (ℵ_ ω : Cardinal.{0}).out, Set.Infinite Y ∧
        ∀ (B : Finset (ℵ_ ω : Cardinal.{0}).out), ↑B ⊆ Y → f B ∉ Y

theorem main : H1 → H2 → type_of% @Erdos623.erdos_623 := by
  intro h1 h2 X hX f hf
  have hlift : (ℵ_ ω : Cardinal.{_}) = Cardinal.lift (ℵ_ ω : Cardinal.{0}) := by
    rw [Cardinal.lift_aleph, Ordinal.lift_omega0]
  have hmk : #X = #(ULift ((ℵ_ ω : Cardinal.{0}).out)) := by
    rw [hX, hlift, Cardinal.mk_uLift, Cardinal.mk_out]
  obtain ⟨e1⟩ := Cardinal.eq.mp hmk
  let e : X ≃ (ℵ_ ω : Cardinal.{0}).out := e1.trans Equiv.ulift
  rcases lt_or_ge (𝔠 : Cardinal.{0}) (ℵ_ ω : Cardinal.{0}) with hlt | hge
  · exact transport_free_set e f hf (h1 hlt)
  · exact transport_free_set e f hf (h2 hge)

end OMA.R_Erdos623_erdos_623_R1
