import OMAStatements.S_arxiv_2603_16658
import Mathlib

/-!
# Decoupling Velocity and Temperature Vanishing in Boussinesq Liouville (arxiv-2603.16658)

Separates the almost-everywhere vanishing of the velocity field (`H1`) from the
almost-everywhere vanishing of the temperature field (`H2`) for finite-energy Boussinesq
weak solutions with Gevrey gravity.
-/

namespace OMA.R_arxiv_2603_16658_R2

open MeasureTheory OMA.S_arxiv_2603_16658

/-- Almost-everywhere vanishing of the velocity field. -/
def H1 : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ (gravity velocity : Space → Space)
    (temperature pressure : Space → ℝ),
    GevreyGravity r gravity → (∀ i : Fin 3, FiniteEnergy (fun x => velocity x i)) →
    FiniteEnergy temperature → WeakSolution gravity velocity temperature pressure →
    ∀ᵐ x ∂volume, velocity x = 0

/-- Almost-everywhere vanishing of the temperature field. -/
def H2 : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ (gravity velocity : Space → Space)
    (temperature pressure : Space → ℝ),
    GevreyGravity r gravity → (∀ i : Fin 3, FiniteEnergy (fun x => velocity x i)) →
    FiniteEnergy temperature → WeakSolution gravity velocity temperature pressure →
    ∀ᵐ x ∂volume, temperature x = 0

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2603_16658.main := by
  intro h1 h2 r hr grav vel temp pres hgev hve hte hsol
  filter_upwards [h1 r hr grav vel temp pres hgev hve hte hsol,
    h2 r hr grav vel temp pres hgev hve hte hsol] with x hv ht
  exact ⟨hv, ht⟩

end OMA.R_arxiv_2603_16658_R2
