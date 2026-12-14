import OMAReductions.R_wp_connellys_blooming_conjecture_R1_H2_R1

/-!
# Tetrahedral (`vertices.card ≤ 4`) vs. General Polyhedral (`5 ≤ vertices.card`) Split for `wp-connellys-blooming-conjecture.R1.H2.R1.H2`

Splits the sole remaining open leaf `OMA.R_wp_connellys_blooming_conjecture_R1_H2_R1.H2` cleanly into:
- `H1`: 3-dimensional simplices / tetrahedra (`vertices.card ≤ 4`);
- `H2`: general convex polyhedra with at least `5` vertices (`5 ≤ vertices.card`).
-/

namespace OMA.R_wp_connellys_blooming_conjecture_R1_H2_R1_H2_R1

open Set Metric OMA.S_wp_connellys_blooming_conjecture

/-- Tetrahedral case (`vertices.card ≤ 4`). -/
def H1 : Prop :=
  ∀ (vertices : Finset Space), vertices.card ≤ 4 →
    let P := convexHull ℝ (vertices : Set Space)
    (interior P).Nonempty → ∀ (D : Set Paper) (folded flat : Paper → Space),
      IsNet P D folded flat →
      let S : Set C(D, Space) := {f | ∃ pos : Paper → Space,
        (∀ x : D, pos x = f x) ∧ RigidOnPlates P D folded pos ∧ WithoutOverlap D pos}
      ∀ (cells : Finset (Fin 3 → Paper)), D = ⋃ v ∈ cells, triangle v →
        (∀ v ∈ cells, (interior (triangle v)).Nonempty ∧
          (∃ A : Paper →ᵃ[ℝ] Space, EqOn folded A (triangle v)) ∧
          ∃ F : Set Space, IsExposed ℝ P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2 ∧
            MapsTo folded (interior (triangle v)) (intrinsicInterior ℝ F)) →
        ∀ anchors : ↥cells × Fin 3 → D, (∀ i, (anchors i).val = i.1.val i.2) →
          let V : S → (↥cells × Fin 3 → Space) := fun f i => f.val (anchors i)
          ∀ a b : S, (∀ x : D, a.val x = folded x) → (∀ x : D, b.val x = flat x) →
            connectedComponent (⟨V a, ⟨a, rfl⟩⟩ : Set.range V) =
              connectedComponent (⟨V b, ⟨b, rfl⟩⟩ : Set.range V)

/-- General polyhedral case (`5 ≤ vertices.card`). -/
def H2 : Prop :=
  ∀ (vertices : Finset Space), 5 ≤ vertices.card →
    let P := convexHull ℝ (vertices : Set Space)
    (interior P).Nonempty → ∀ (D : Set Paper) (folded flat : Paper → Space),
      IsNet P D folded flat →
      let S : Set C(D, Space) := {f | ∃ pos : Paper → Space,
        (∀ x : D, pos x = f x) ∧ RigidOnPlates P D folded pos ∧ WithoutOverlap D pos}
      ∀ (cells : Finset (Fin 3 → Paper)), D = ⋃ v ∈ cells, triangle v →
        (∀ v ∈ cells, (interior (triangle v)).Nonempty ∧
          (∃ A : Paper →ᵃ[ℝ] Space, EqOn folded A (triangle v)) ∧
          ∃ F : Set Space, IsExposed ℝ P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2 ∧
            MapsTo folded (interior (triangle v)) (intrinsicInterior ℝ F)) →
        ∀ anchors : ↥cells × Fin 3 → D, (∀ i, (anchors i).val = i.1.val i.2) →
          let V : S → (↥cells × Fin 3 → Space) := fun f i => f.val (anchors i)
          ∀ a b : S, (∀ x : D, a.val x = folded x) → (∀ x : D, b.val x = flat x) →
            connectedComponent (⟨V a, ⟨a, rfl⟩⟩ : Set.range V) =
              connectedComponent (⟨V b, ⟨b, rfl⟩⟩ : Set.range V)

theorem main : H1 → H2 → OMA.R_wp_connellys_blooming_conjecture_R1_H2_R1.H2 := by
  intro htet hgen vertices
  by_cases h4 : vertices.card ≤ 4
  · exact htet vertices h4
  · exact hgen vertices (by omega)

end OMA.R_wp_connellys_blooming_conjecture_R1_H2_R1_H2_R1
