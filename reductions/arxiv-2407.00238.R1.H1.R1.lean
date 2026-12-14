import OMAReductions.R_arxiv_2407_00238_R1
import Mathlib

/-!
# Parallel copies as obstructions to a smaller braid

Use copies separated vertically in the given projection. Their spacing
may have to depend on a competing diagram. A lower certificate need only
beat the cost of copying a diagram one circle below the proposed count.
The number of copies may depend on the original diagram.
-/

namespace OMA.R_arxiv_2407_00238_R1_H1_R1

open OMA.S_arxiv_2407_00238

/-- Construct a representative within the proposed circle budget. -/
def H1 : Prop :=
  ∀ (m : ℕ) (a : List ℕ), 1 < m → (∀ k ∈ a, 1 < k) → (∃ k ∈ a, k ≤ m) →
    ∀ (v c : ℕ) (D : Diagram v c),
      (IsPretzelDiagram D (largerFamily m a) ∨
        IsPretzelDiagram D (mirrorStrips (largerFamily m a))) →
      ∃ (j l : ℕ) (E : Diagram j l), OrientedIsotopic D.link E.link ∧
        E.seifertCircles ≤ 2 + a.sum

/-- A parallel with a strict lower certificate at arbitrarily small spacings.
The certificate may be weaker than the full index of the parallel. -/
def H2 : Prop :=
  ∀ (m : ℕ) (a : List ℕ), 1 < m → (∀ k ∈ a, 1 < k) → (∃ k ∈ a, k ≤ m) →
    ∀ (v c : ℕ) (D : Diagram v c),
      (IsPretzelDiagram D (largerFamily m a) ∨
        IsPretzelDiagram D (mirrorStrips (largerFamily m a))) →
      ∃ k : ℕ, 1 < k ∧ ∀ ε : ℝ, 0 < ε →
        ∃ (δ : ℝ) (P : PolygonalLink (k * v)) (e : Fin k × Fin v ≃ Fin (k * v)),
          0 < δ ∧ δ < ε ∧
          (∀ i j, P.vertex (e (i, j)) =
            D.link.vertex j + cart 0 0 ((i.val : ℝ) * δ)) ∧
          (∀ i j, P.next (e (i, j)) = e (i, D.link.next j)) ∧
          k * (1 + a.sum) < braidIndex P

/-- Copying a competing diagram costs at most a factor of k in circles.
Any change of framing must be absorbed by twists between the copies. -/
def H3 : Prop :=
  ∀ (v c : ℕ) (D : Diagram v c) (j l : ℕ) (E : Diagram j l),
    OrientedIsotopic D.link E.link → ∀ k : ℕ, 1 < k →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ (δ : ℝ) (P : PolygonalLink (k * v)) (e : Fin k × Fin v ≃ Fin (k * v)),
          0 < δ → δ < ε →
          (∀ i j, P.vertex (e (i, j)) =
            D.link.vertex j + cart 0 0 ((i.val : ℝ) * δ)) →
          (∀ i j, P.next (e (i, j)) = e (i, D.link.next j)) →
          ∃ (r s : ℕ) (Q : Diagram r s), OrientedIsotopic P Q.link ∧
            Q.seifertCircles ≤ k * E.seifertCircles

private theorem upper {v j l : ℕ} (P : PolygonalLink v) (E : Diagram j l)
    (h : OrientedIsotopic P E.link) : braidIndex P ≤ E.seifertCircles :=
  Nat.sInf_le (s := {b | ∃ (r s : ℕ) (Q : Diagram r s),
    OrientedIsotopic P Q.link ∧ Q.seifertCircles = b}) ⟨j, l, E, h, rfl⟩

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2407_00238_R1.H1 := by
  intro construct detect copy m a hm ha hw
  have exactCount (v c : ℕ) (D : Diagram v c)
      (hD : IsPretzelDiagram D (largerFamily m a) ∨
        IsPretzelDiagram D (mirrorStrips (largerFamily m a))) :
      braidIndex D.link = 2 + a.sum := by
    obtain ⟨j, l, E, hE, budget⟩ := construct m a hm ha hw v c D hD
    refine le_antisymm ((upper D.link E hE).trans budget) ?_
    obtain ⟨k, hk, witness⟩ := detect m a hm ha hw v c D hD
    unfold braidIndex
    apply le_csInf
    · exact ⟨_, j, l, E, hE, rfl⟩
    rintro _ ⟨r, s, B, hB, rfl⟩
    obtain ⟨ε, hε, lift⟩ := copy v c D r s B hB k hk
    obtain ⟨δ, P, e, hδ, small, verts, edges, cert⟩ := witness ε hε
    obtain ⟨x, y, Q, hQ, cost⟩ := lift δ P e hδ small verts edges
    by_contra! short
    have hb : B.seifertCircles ≤ 1 + a.sum := by omega
    exact cert.not_ge ((upper P Q hQ).trans (cost.trans (Nat.mul_le_mul_left k hb)))
  exact ⟨fun v c D h => exactCount v c D (.inl h),
    fun v c D h => exactCount v c D (.inr h)⟩

end OMA.R_arxiv_2407_00238_R1_H1_R1
