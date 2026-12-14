import OMAStatements.S_arxiv_2611_17706
import Mathlib

namespace OMA.R_arxiv_2611_17706_R1

open Filter MeasureTheory OMA.S_arxiv_2611_17706
open scoped BigOperators Topology

noncomputable local instance (p : ℕ) [Fact p.Prime] : MeasurableSpace ℤ_[p] := borel ℤ_[p]

noncomputable local instance (p : ℕ) [Fact p.Prime] : MeasurableSpace (Distinguished p) :=
  borel (Distinguished p)

/-- Existence of the limiting `p`-adic random-matrix law `MatrixLimit p` for every odd prime `p`. -/
def H1 : Prop :=
  ∀ (p : ℕ) (hp : Fact p.Prime),
    let _ := hp
    2 < p → Nonempty (MatrixLimit p)

/-- Weak convergence to `M.law` and negligible-tail degree moments for even Teichmüller twists
(`Even i`, `i < p - 1`). -/
def H2 : Prop :=
  ∀ (p : ℕ) (hp : Fact p.Prime),
    let _ := hp
    2 < p → ∀ M : MatrixLimit p, ∀ i : ℕ, i < p - 1 → Even i →
      ∃ (F : ℕ → Finset QuadraticDatum) (P : QuadraticDatum → Distinguished p),
        (∀ D θ, θ ∈ F D ↔ InFamily p i θ ∧ θ.1 ≤ D) ∧
        (∀ θ, InFamily p i θ → IsCharacterPolynomial i θ (P θ)) ∧
        (∀ Φ : BoundedContinuousFunction (Distinguished p) ℝ,
          Tendsto (fun D => average (F D) (fun θ => Φ (P θ))) atTop
            (𝓝 (∫ Q, Φ Q ∂M.law))) ∧
        HasNegligibleTail {θ | InFamily p i θ} F P

/-- Weak convergence to `M.law` and negligible-tail degree moments for odd Teichmüller twists
(`Odd i`, `i < p - 1`). -/
def H3 : Prop :=
  ∀ (p : ℕ) (hp : Fact p.Prime),
    let _ := hp
    2 < p → ∀ M : MatrixLimit p, ∀ i : ℕ, i < p - 1 → Odd i →
      ∃ (F : ℕ → Finset QuadraticDatum) (P : QuadraticDatum → Distinguished p),
        (∀ D θ, θ ∈ F D ↔ InFamily p i θ ∧ θ.1 ≤ D) ∧
        (∀ θ, InFamily p i θ → IsCharacterPolynomial i θ (P θ)) ∧
        (∀ Φ : BoundedContinuousFunction (Distinguished p) ℝ,
          Tendsto (fun D => average (F D) (fun θ => Φ (P θ))) atTop
            (𝓝 (∫ Q, Φ Q ∂M.law))) ∧
        HasNegligibleTail {θ | InFamily p i θ} F P

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2611_17706.main := by
  intro h1 h2 h3 p hp hp2
  let _ := hp
  rcases h1 p hp hp2 with ⟨M⟩
  refine ⟨M, fun i hi => ?_⟩
  rcases Nat.even_or_odd i with he | ho
  · exact h2 p hp hp2 M i hi he
  · exact h3 p hp hp2 M i hi ho

end OMA.R_arxiv_2611_17706_R1
