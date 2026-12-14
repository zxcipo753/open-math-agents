import OMAStatements.S_arxiv_2611_27863
import Mathlib

/-!
# Calibration and Two-Sided Moment Comparison Decomposition (arxiv-2611.27863)

Decouples the existence of the calibrated parameter `r ∈ (0, 1)` solving the one-point
integral equation (`H1`) from the lower Anderson-vs-sigma comparison (`H2`) and the upper
Anderson-vs-sigma comparison at `r = 1` (`H3`).
-/

namespace OMA.R_arxiv_2611_27863_R2

open OMA.S_arxiv_2611_27863

/-- Existence of the calibrated parameter `r ∈ (0, 1)` matching `onePointTarget p`. -/
def H1 : Prop :=
  ∀ p : ℝ, 0 < p → p ≤ 1 / 2 →
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ onePointIntegral p r = onePointTarget p

/-- Lower moment bound `sigmaMoment W η r p o ≤ andersonMoment H ε p o` at the calibrated `r`. -/
def H2 : Prop :=
  ∀ p r : ℝ, 0 < p → p ≤ 1 / 2 → 0 < r → r < 1 →
    onePointIntegral p r = onePointTarget p →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.Connected → (∀ i j : Fin n, ∃ e : G ≃g G, e i = j) →
      ∀ (E disorder ε : ℝ), 0 < disorder → 0 < ε → ∀ o : Fin n,
        let H := energyMatrix G E disorder
        let W := conductance H ε
        let η := pinning W ε
        sigmaMoment W η r p o ≤ andersonMoment H ε p o

/-- Upper moment bound `andersonMoment H ε p o ≤ sigmaMoment W η 1 p o`. -/
def H3 : Prop :=
  ∀ p : ℝ, 0 < p → p ≤ 1 / 2 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.Connected → (∀ i j : Fin n, ∃ e : G ≃g G, e i = j) →
      ∀ (E disorder ε : ℝ), 0 < disorder → 0 < ε → ∀ o : Fin n,
        let H := energyMatrix G E disorder
        let W := conductance H ε
        let η := pinning W ε
        andersonMoment H ε p o ≤ sigmaMoment W η 1 p o

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2611_27863.main := by
  intro h1 h2 h3 p hp0 hp1
  rcases h1 p hp0 hp1 with ⟨r, hr0, hr1, hcal⟩
  exact ⟨r, hr0, hr1, hcal, fun n G hconn hvt E dis ε hdis hε o =>
    ⟨h2 p r hp0 hp1 hr0 hr1 hcal n G hconn hvt E dis ε hdis hε o,
     h3 p hp0 hp1 n G hconn hvt E dis ε hdis hε o⟩⟩

end OMA.R_arxiv_2611_27863_R2
