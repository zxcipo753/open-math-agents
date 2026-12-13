import OMAReductions.R_burdzy_exit_directions_sphere_hemisphere_R1

/-!
# Dimension Split (`d = 4` vs. `5 ≤ d`) for `burdzy-exit-directions-sphere-hemisphere.R1.H2`

Splits the higher-dimensional bounded-domain Brownian exit-direction conjecture (`4 ≤ d`) cleanly
into:
- `H1`: the four-dimensional case `d = 4`;
- `H2`: all dimensions `5 ≤ d`.
-/

namespace OMA.R_burdzy_exit_directions_sphere_hemisphere_R1_H2_R1

open MeasureTheory ProbabilityTheory OMA.S_burdzy_exit_directions_sphere_hemisphere
open scoped NNReal

/-- Four-dimensional bounded-domain exit-direction conjecture (`d = 4`). -/
def H1 : Prop :=
  ∀ (D : Set (EuclideanSpace ℝ (Fin 4))), IsOpen D → 0 ∈ D → Bornology.IsBounded D →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin 4 → ℝ≥0 → Ω → ℝ), (∀ i, IsBrownianReal (X i) P) →
    iIndepFun (fun i ω t => X i t ω) P →
    ∀ᵐ ω ∂P, (exitTimes X D ω).Nonempty → IsSphereOrHemisphere (asymptoticDirections X D ω)

/-- Higher-dimensional bounded-domain exit-direction conjecture (`5 ≤ d`). -/
def H2 : Prop :=
  ∀ (d : ℕ), 5 ≤ d →
    ∀ (D : Set (EuclideanSpace ℝ (Fin d))), IsOpen D → 0 ∈ D → Bornology.IsBounded D →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin d → ℝ≥0 → Ω → ℝ), (∀ i, IsBrownianReal (X i) P) →
    iIndepFun (fun i ω t => X i t ω) P →
    ∀ᵐ ω ∂P, (exitTimes X D ω).Nonempty → IsSphereOrHemisphere (asymptoticDirections X D ω)

theorem main : H1 → H2 → OMA.R_burdzy_exit_directions_sphere_hemisphere_R1.H2 := by
  intro h1 h2 d hd
  by_cases hd4 : d = 4
  · subst hd4
    exact h1
  · exact h2 d (by omega)

end OMA.R_burdzy_exit_directions_sphere_hemisphere_R1_H2_R1
