import OMAStatements.S_burdzy_synchronous_coupling_bounded_domain
import Mathlib

namespace OMA.R_burdzy_synchronous_coupling_bounded_domain_R1

open MeasureTheory ProbabilityTheory Filter OMA.S_burdzy_synchronous_coupling_bounded_domain
open scoped Topology NNReal RealInnerProductSpace

/-- Geometric non-coalescence witness: there exists a bounded connected open planar domain `D`
with smooth inward normal `normal` and two starting points `x₀, y₀ ∈ closure D` such that
every synchronous Skorokhod reflection coupling driven by a planar Brownian motion fails to
coalesce (`dist (X t) (Y t) ↛ 0`) with positive probability. -/
def H1 : Prop :=
  ∃ (D : Set Plane) (normal : Plane → Plane) (x₀ y₀ : Plane),
    IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧
    HasSmoothInwardNormal D normal ∧ x₀ ∈ closure D ∧ y₀ ∈ closure D ∧
    ∀ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω),
      IsProbabilityMeasure μ →
      ∀ (B X Y : ℝ≥0 → Ω → Plane) (Lx Ly : Ω → StieltjesFunction ℝ),
        (∀ i : Fin 2, IsBrownianReal (fun t ω => B t ω i) μ) →
        IndepFun (fun ω t => B t ω 0) (fun ω t => B t ω 1) μ →
        (∀ t, Measurable (X t) ∧ Measurable (Y t)) →
        (∀ᵐ ω ∂μ,
          Reflects D normal x₀ (fun t => B t ω) (fun t => X t ω) (Lx ω) ∧
          Reflects D normal y₀ (fun t => B t ω) (fun t => Y t ω) (Ly ω)) →
        0 < μ {ω | ¬ Tendsto (fun t => dist (X t ω) (Y t ω)) atTop (𝓝 0)}

/-- Lions–Sznitman existence of synchronous Skorokhod reflections: for every bounded connected
open planar domain `D` with smooth inward normal `normal` and every pair `x₀, y₀ ∈ closure D`,
there exists a probability space supporting a planar Brownian driver `B` and measurable almost
surely reflecting synchronous paths `(X, Lx)` and `(Y, Ly)`. -/
def H2 : Prop :=
  ∀ (D : Set Plane) (normal : Plane → Plane) (x₀ y₀ : Plane),
    IsOpen D → IsConnected D → Bornology.IsBounded D →
    HasSmoothInwardNormal D normal → x₀ ∈ closure D → y₀ ∈ closure D →
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω),
      IsProbabilityMeasure μ ∧
      ∃ (B X Y : ℝ≥0 → Ω → Plane) (Lx Ly : Ω → StieltjesFunction ℝ),
        (∀ i : Fin 2, IsBrownianReal (fun t ω => B t ω i) μ) ∧
        IndepFun (fun ω t => B t ω 0) (fun ω t => B t ω 1) μ ∧
        (∀ t, Measurable (X t) ∧ Measurable (Y t)) ∧
        (∀ᵐ ω ∂μ,
          Reflects D normal x₀ (fun t => B t ω) (fun t => X t ω) (Lx ω) ∧
          Reflects D normal y₀ (fun t => B t ω) (fun t => Y t ω) (Ly ω))

theorem main : H1 → H2 → type_of% @OMA.S_burdzy_synchronous_coupling_bounded_domain.main := by
  rintro ⟨D, normal, x₀, y₀, hopen, hconn, hbdd, hnorm, hx₀, hy₀, hnoncoal⟩ h2
  rcases h2 D normal x₀ y₀ hopen hconn hbdd hnorm hx₀ hy₀ with
    ⟨Ω, mΩ, μ, hprob, B, X, Y, Lx, Ly, hB, hindep, hmeas, hrefl⟩
  exact ⟨D, normal, x₀, y₀, hopen, hconn, hbdd, hnorm, hx₀, hy₀,
    Ω, mΩ, μ, hprob, B, X, Y, Lx, Ly, hB, hindep, hmeas, hrefl,
    hnoncoal Ω mΩ μ hprob B X Y Lx Ly hB hindep hmeas hrefl⟩

end OMA.R_burdzy_synchronous_coupling_bounded_domain_R1
