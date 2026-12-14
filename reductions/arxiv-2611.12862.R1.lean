import OMAStatements.S_arxiv_2611_12862
import Mathlib

namespace OMA.R_arxiv_2611_12862_R1

open OMA.S_arxiv_2611_12862

/-- Quantitative fixed-force odd-viscosity threshold bound (which also implies `UniformThreshold`
directly by instantiating `ε = 1`). -/
def H1 : Prop := FixedForceBound

/-- Quantitative large-force odd-viscosity threshold bound. -/
def H2 : Prop := LargeForceBound

/-- Global regularity and weighted dissipation bound on the unforced ball of radius `97 / 40`. -/
def H3 : Prop := UnforcedBall

/-- Global regularity and unit-window weighted dissipation bounds on the seven forced rectangles. -/
def H4 : Prop := ForcedRectangles

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2611_12862.main := by
  intro h1 h2 h3 h4
  have hunif : UniformThreshold := by
    intro M F
    rcases h1 F 1 zero_lt_one with ⟨_, _, hM⟩
    rcases hM M with ⟨R, hR, _⟩
    exact ⟨R, hR⟩
  exact ⟨hunif, h1, h2, h3, h4⟩

end OMA.R_arxiv_2611_12862_R1
