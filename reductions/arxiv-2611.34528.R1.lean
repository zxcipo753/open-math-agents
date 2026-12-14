import OMAStatements.S_arxiv_2611_34528
import Mathlib

namespace OMA.R_arxiv_2611_34528_R1

open AlgebraicGeometry CategoryTheory MonoidalCategory MeasureTheory OMA.S_arxiv_2611_34528
open scoped CategoryTheory.MonObj BigOperators

noncomputable local instance (K : Type) [Field K] : MeasurableSpace (Galois K) := borel (Galois K)

/-- Elliptic-curve case (`g = 1`) of the positive-characteristic Geyer–Jarden theorem with
trivial endomorphisms and connected monodromy. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Algebra (ZMod p) K],
    (∃ S : Finset K, IntermediateField.adjoin (ZMod p) (S : Set K) = ⊤) →
    ∀ (A : KGroup K),
    topologicalKrullDim A.X.left = (1 : WithBot ℕ∞) →
    Smooth A.X.hom → IsProper A.X.hom → GeometricallyConnected A.X.hom →
    HasTrivialEndomorphisms A → HasConnectedMonodromy A 1 p →
    ∀ (measure : Measure (Galois K)) [measure.IsHaarMeasure] [IsProbabilityMeasure measure],
      ∀ᵐ σ ∂measure, (torsionPrimes A σ).Infinite

/-- Higher-dimensional abelian variety case (`g ≥ 2`) of the positive-characteristic
Geyer–Jarden theorem with trivial endomorphisms and connected monodromy. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Algebra (ZMod p) K],
    (∃ S : Finset K, IntermediateField.adjoin (ZMod p) (S : Set K) = ⊤) →
    ∀ (A : KGroup K) (g : ℕ), 2 ≤ g →
    topologicalKrullDim A.X.left = (g : WithBot ℕ∞) →
    Smooth A.X.hom → IsProper A.X.hom → GeometricallyConnected A.X.hom →
    HasTrivialEndomorphisms A → HasConnectedMonodromy A g p →
    ∀ (measure : Measure (Galois K)) [measure.IsHaarMeasure] [IsProbabilityMeasure measure],
      ∀ᵐ σ ∂measure, (torsionPrimes A σ).Infinite

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_34528.main := by
  intro h1 h2 p _ K _ _ _ hfg A g hg hdim hsm hpr hgc hend hmon measure _ _
  by_cases hg1 : g = 1
  · subst hg1
    exact h1 p K hfg A (by simpa using hdim) hsm hpr hgc hend hmon measure
  · exact h2 p K hfg A g (by omega) hdim hsm hpr hgc hend hmon measure

end OMA.R_arxiv_2611_34528_R1
