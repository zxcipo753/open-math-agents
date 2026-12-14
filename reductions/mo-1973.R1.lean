import OMAStatements.S_mo_1973

/-!
# Reduction of Complex Structures on `S⁶` to Finite Holomorphic Atlases

Since `S⁶` is compact, a complex-analytic manifold structure on `S⁶` is equivalent to a
finite covering atlas of charts into `ℂ³` with complex-analytic (`ContDiffOn ℂ ω`)
transition maps on overlaps. This decouples `mo-1973` into:

- `H1`: Existence of a finite family `A` of `OpenPartialHomeomorph S6 (EuclideanSpace ℂ (Fin 3))`
  covering `S6` whose transition maps `ψ ∘ φ.symm` are `ContDiffOn ℂ ω` on every overlap.
- `H2`: Manifold assembly bridge: any finite covering holomorphic atlas on `S6` induces a
  `ChartedSpace (EuclideanSpace ℂ (Fin 3)) S6` making `S6` an `IsManifold 𝓘(ℂ, ℂ³) ω`.
-/

namespace OMA.R_mo_1973_R1

open OMA.S_mo_1973
open scoped Manifold ContDiff

/-- Subgoal 1: Existence of a finite holomorphic atlas on `S6` modeled on `ℂ³`. -/
def H1 : Prop :=
  ∃ A : Finset (OpenPartialHomeomorph S6 (EuclideanSpace ℂ (Fin 3))),
    (∀ x : S6, ∃ φ ∈ A, x ∈ φ.source) ∧
    ∀ φ ∈ A, ∀ ψ ∈ A,
      ContDiffOn ℂ ω (ψ ∘ φ.symm) (φ.symm ⁻¹' ψ.source ∩ φ.target)

/-- Subgoal 2: Any finite covering atlas of `S6` into `ℂ³` with `ContDiffOn ℂ ω` transition
maps equips `S6` with a `ChartedSpace` satisfying `IsManifold 𝓘(ℂ, ℂ³) ω`. -/
def H2 : Prop :=
  ∀ A : Finset (OpenPartialHomeomorph S6 (EuclideanSpace ℂ (Fin 3))),
    (∀ x : S6, ∃ φ ∈ A, x ∈ φ.source) →
    (∀ φ ∈ A, ∀ ψ ∈ A,
      ContDiffOn ℂ ω (ψ ∘ φ.symm) (φ.symm ⁻¹' ψ.source ∩ φ.target)) →
    ∃ _ : ChartedSpace (EuclideanSpace ℂ (Fin 3)) S6,
      IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) ω S6

theorem main : H1 → H2 → type_of% @OMA.S_mo_1973.main := by
  intro h1 h2
  rcases h1 with ⟨A, hcov, htrans⟩
  exact h2 A hcov htrans

end OMA.R_mo_1973_R1
