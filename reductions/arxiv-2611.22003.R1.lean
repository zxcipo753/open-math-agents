import OMAStatements.S_arxiv_2611_22003
import Mathlib

namespace OMA.R_arxiv_2611_22003_R1

open Filter MeasureTheory Set OMA.S_arxiv_2611_22003
open scoped ENNReal FourierTransform SchwartzMap Topology

/-- Finite-time blow-up for negative-energy strong radial solutions (`H^{2s}`) of the
mass-supercritical fractional NLS for `n ≥ 2` and `1/2 < s < 1`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (s : ℝ), 2 ≤ n → 1 / 2 < s → s < 1 →
    ∀ (b f : ℝ≥0∞) (u : ℝ → L2 n), IsMaximalSolution s (2 * s) false b f u →
      energy s (u 0) < 0 → HasFiniteLifespan b f

/-- Finite-time blow-up and `H^s`-norm divergence for negative-energy radial energy-class
solutions above the Strichartz threshold `n / (2n - 1) ≤ s < 1`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (s : ℝ), 2 ≤ n → energyThreshold n ≤ s → s < 1 →
    ∀ (b f : ℝ≥0∞) (u : ℝ → L2 n), IsMaximalSolution s s true b f u →
      energy s (u 0) < 0 → HasFiniteLifespan b f ∧ SobolevDiverges s b f u

/-- Strong instability of positive radial ground-state standing waves in the energy class for
`n ≥ 2`, `n / (2n - 1) ≤ s < 1`, and `ω > 0`. -/
def H3 : Prop :=
  ∀ (n : ℕ) (s ω : ℝ), 2 ≤ n → energyThreshold n ≤ s → s < 1 → 0 < ω →
    ∀ Q : L2 n, IsPositiveGroundState s ω Q → ∀ ε : ℝ, 0 < ε →
      ∃ (b f : ℝ≥0∞) (u : ℝ → L2 n) (v : L2 n),
        IsMaximalSolution s s true b f u ∧ IsBesselLift s (u 0 - Q) v ∧
          ‖v‖ < ε ∧ HasFiniteLifespan b f ∧ SobolevDiverges s b f u

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2611_22003.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_arxiv_2611_22003_R1
