import OMAReductions.R_opg_unfriendly_partitions_R1_H2_R1
import Mathlib

/-!
# Unfriendly Partitions: Canonical `ℕ`-Transport and Finite vs Infinite High-Degree Set Split

Refines `opg-unfriendly-partitions.R1.H2.R1.H3` by proving unconditionally that any countably
infinite graph `(V, G)` with both finite-degree and infinite-degree vertices transports along
an equivalence `V ≃ ℕ` to a graph on `ℕ` preserving:
- `G.edgeSet.Infinite`,
- the finiteness and infinitude of every vertex's neighbor set, and
- the cardinal unfriendly-partition property `IsUnfriendly`.

We then split the canonical `SimpleGraph ℕ` mixed-degree problem along the classical
Aharoni–Milner–Prikry boundary:
- `H1`: only finitely many vertices have infinite degree (`{v : ℕ | (G.neighborSet v).Infinite}.Finite`),
- `H2`: infinitely many vertices have infinite degree (`{v : ℕ | (G.neighborSet v).Infinite}.Infinite`).
-/

namespace OMA.R_opg_unfriendly_partitions_R1_H2_R1_H3_R2

open OMA.S_opg_unfriendly_partitions

private lemma map_adj_iff {V W : Type} (e : V ≃ W) (G : SimpleGraph V) (u v : V) :
    (G.map e.toEmbedding).Adj (e u) (e v) ↔ G.Adj u v := by
  rw [SimpleGraph.map_adj]
  simp [e.injective.eq_iff]

private lemma isUnfriendly_transport {V W : Type} (e : V ≃ W) (G : SimpleGraph V)
    (c : W → Bool) (hc : IsUnfriendly (G.map e.toEmbedding) c) :
    IsUnfriendly G (c ∘ e) := by
  intro v
  have hsame : Cardinal.mk {w : V // G.Adj v w ∧ c (e w) = c (e v)} =
      Cardinal.mk {w' : W // (G.map e.toEmbedding).Adj (e v) w' ∧ c w' = c (e v)} := by
    refine Cardinal.mk_congr
      { toFun := fun ⟨w, hadj, hcol⟩ =>
          ⟨e w, (map_adj_iff e G v w).mpr hadj, hcol⟩
        invFun := fun ⟨w', hadj', hcol⟩ =>
          ⟨e.symm w', (map_adj_iff e G v (e.symm w')).mp (by simpa using hadj'),
            by simpa using hcol⟩
        left_inv := fun ⟨w, _, _⟩ => Subtype.ext (e.symm_apply_apply w)
        right_inv := fun ⟨w', _, _⟩ => Subtype.ext (e.apply_symm_apply w') }
  have hdiff : Cardinal.mk {w : V // G.Adj v w ∧ c (e w) ≠ c (e v)} =
      Cardinal.mk {w' : W // (G.map e.toEmbedding).Adj (e v) w' ∧ c w' ≠ c (e v)} := by
    refine Cardinal.mk_congr
      { toFun := fun ⟨w, hadj, hcol⟩ =>
          ⟨e w, (map_adj_iff e G v w).mpr hadj, hcol⟩
        invFun := fun ⟨w', hadj', hcol⟩ =>
          ⟨e.symm w', (map_adj_iff e G v (e.symm w')).mp (by simpa using hadj'),
            by simpa using hcol⟩
        left_inv := fun ⟨w, _, _⟩ => Subtype.ext (e.symm_apply_apply w)
        right_inv := fun ⟨w', _, _⟩ => Subtype.ext (e.apply_symm_apply w') }
  simpa only [Function.comp_apply, hsame, hdiff] using hc (e v)

private lemma map_neighborSet_eq {V W : Type} (e : V ≃ W) (G : SimpleGraph V) (v : V) :
    (G.map e.toEmbedding).neighborSet (e v) = e '' G.neighborSet v := by
  ext w'
  simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
  constructor
  · intro hadj'
    refine ⟨e.symm w', (map_adj_iff e G v (e.symm w')).mp (by simpa using hadj'),
      e.apply_symm_apply w'⟩
  · rintro ⟨w, hvw, rfl⟩
    exact (map_adj_iff e G v w).mpr hvw

private lemma map_edgeSet_infinite {V W : Type} (e : V ≃ W) (G : SimpleGraph V)
    (hE : G.edgeSet.Infinite) : (G.map e.toEmbedding).edgeSet.Infinite := by
  have hsub : Sym2.map e '' G.edgeSet ⊆ (G.map e.toEmbedding).edgeSet := by
    rintro _ ⟨s, hs, rfl⟩
    induction s using Sym2.ind with
    | _ u v =>
      change (G.map e.toEmbedding).Adj (e u) (e v)
      exact (map_adj_iff e G u v).mpr hs
  exact (hE.image (Sym2.map.injective e.injective).injOn).mono hsub

/-- Mixed-degree graphs on `ℕ` with only finitely many vertices of infinite degree
(Aharoni–Milner–Prikry regime). -/
def H1 : Prop :=
  ∀ G : SimpleGraph ℕ, G.edgeSet.Infinite →
    (∃ v, (G.neighborSet v).Finite) → (∃ v, (G.neighborSet v).Infinite) →
    {v : ℕ | (G.neighborSet v).Infinite}.Finite →
    ∃ c : ℕ → Bool, IsUnfriendly G c

/-- Mixed-degree graphs on `ℕ` with infinitely many vertices of infinite degree. -/
def H2 : Prop :=
  ∀ G : SimpleGraph ℕ, G.edgeSet.Infinite →
    (∃ v, (G.neighborSet v).Finite) → (∃ v, (G.neighborSet v).Infinite) →
    {v : ℕ | (G.neighborSet v).Infinite}.Infinite →
    ∃ c : ℕ → Bool, IsUnfriendly G c

theorem main : H1 → H2 → OMA.R_opg_unfriendly_partitions_R1_H2_R1.H3 := by
  intro h1 h2 V _ _ G hE ⟨vf, hvf⟩ ⟨vi, hvi⟩
  have he_nonempty : Nonempty (V ≃ ℕ) := by
    have hcard : Cardinal.mk V = Cardinal.mk ℕ :=
      (Cardinal.mk_eq_aleph0 V).trans Cardinal.mk_nat.symm
    exact Cardinal.eq.mp hcard
  obtain ⟨e⟩ := he_nonempty
  let G' : SimpleGraph ℕ := G.map e.toEmbedding
  have hE' : G'.edgeSet.Infinite := map_edgeSet_infinite e G hE
  have hvf' : (G'.neighborSet (e vf)).Finite := by
    rw [map_neighborSet_eq]
    exact hvf.image e
  have hvi' : (G'.neighborSet (e vi)).Infinite := by
    rw [map_neighborSet_eq]
    exact hvi.image e.injective.injOn
  by_cases hfin : {v : ℕ | (G'.neighborSet v).Infinite}.Finite
  · obtain ⟨c, hc⟩ := h1 G' hE' ⟨e vf, hvf'⟩ ⟨e vi, hvi'⟩ hfin
    exact ⟨c ∘ e, isUnfriendly_transport e G c hc⟩
  · obtain ⟨c, hc⟩ := h2 G' hE' ⟨e vf, hvf'⟩ ⟨e vi, hvi'⟩ hfin
    exact ⟨c ∘ e, isUnfriendly_transport e G c hc⟩

end OMA.R_opg_unfriendly_partitions_R1_H2_R1_H3_R2
