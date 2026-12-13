import OMAStatements.S_wp_in_parallelohedron

/-!
# Dimension Split (`d ≤ 5` vs. `6 ≤ d`) for Voronoi's Parallelohedron Conjecture (`wp-in-parallelohedron.R2`)

Splits Voronoi's parallelohedron conjecture into:
- `H1`: low dimensions `d ≤ 5` (classical solved regime of Voronoi, Delone, Štogrin, Engel, and Garber–Magazinov),
- `H2`: higher dimensions `6 ≤ d` (open Voronoi conjecture in dimension at least `6`).
-/

open OMA.S_wp_in_parallelohedron

namespace OMA.R_wp_in_parallelohedron_R2

/-- Low-dimensional Voronoi parallelohedron conjecture (`d ≤ 5`). -/
def H1 : Prop :=
  ∀ (d : ℕ), d ≤ 5 → ∀ (P : Set (EuclideanSpace ℝ (Fin d))), IsParallelohedron P →
    ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      A '' P = voronoiCell b

/-- Higher-dimensional Voronoi parallelohedron conjecture (`6 ≤ d`). -/
def H2 : Prop :=
  ∀ (d : ℕ), 6 ≤ d → ∀ (P : Set (EuclideanSpace ℝ (Fin d))), IsParallelohedron P →
    ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      A '' P = voronoiCell b

theorem main : H1 → H2 → type_of% @OMA.S_wp_in_parallelohedron.main := by
  intro h1 h2 d P hP
  by_cases hd : d ≤ 5
  · exact h1 d hd P hP
  · exact h2 d (by omega) P hP

end OMA.R_wp_in_parallelohedron_R2
