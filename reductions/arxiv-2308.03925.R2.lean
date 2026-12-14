import OMAStatements.S_arxiv_2308_03925

namespace OMA.R_arxiv_2308_03925_R2

open OMA.S_arxiv_2308_03925

/-- Sphere-packing optimality in dimension 48 for radii at most sqrt(6)/2. -/
def H1 : Prop :=
  ∀ (L : Submodule ℤ Ambient) [DiscreteTopology L] [IsZLattice ℝ L],
    IsExtremal L → ∀ (X : Set Ambient) (r : ℝ), 0 < r → r ≤ Real.sqrt 6 / 2 →
    X.Pairwise (fun x y => 2 * r ≤ dist x y) →
    packingDensity X r ≤ packingDensity (L : Set Ambient) (Real.sqrt 6 / 2)

/-- Sphere-packing optimality in dimension 48 for radii strictly exceeding sqrt(6)/2. -/
def H2 : Prop :=
  ∀ (L : Submodule ℤ Ambient) [DiscreteTopology L] [IsZLattice ℝ L],
    IsExtremal L → ∀ (X : Set Ambient) (r : ℝ), Real.sqrt 6 / 2 < r →
    X.Pairwise (fun x y => 2 * r ≤ dist x y) →
    packingDensity X r ≤ packingDensity (L : Set Ambient) (Real.sqrt 6 / 2)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2308_03925.main := by
  intro h1 h2 L _ _ hL X r hr hpw
  rcases le_or_gt r (Real.sqrt 6 / 2) with hle | hgt
  · exact h1 L hL X r hr hle hpw
  · exact h2 L hL X r hgt hpw

end OMA.R_arxiv_2308_03925_R2
