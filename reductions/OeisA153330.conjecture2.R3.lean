import FormalConjectures.OEIS.«153330»
import Mathlib

/-!
# Four-Way Separation of Index-Set Characterizations (OeisA153330.conjecture2)

Separates the four conjectured exact preimage-set identities for `OeisA153330.indices` at
values `1`, `6`, `16`, and `3`.
-/

namespace OMA.R_OeisA153330_conjecture2_R3

open OeisA153330

/-- Exact index set for value `1`. -/
def H1 : Prop := indices 1 = {1}

/-- Exact index set for value `6`. -/
def H2 : Prop := indices 6 = {2}

/-- Exact index set for value `16`. -/
def H3 : Prop := indices 16 = {8}

/-- Exact index set for value `3`. -/
def H4 : Prop := indices 3 = {4, 5}

theorem main : H1 → H2 → H3 → H4 → type_of% @OeisA153330.conjecture2 := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_OeisA153330_conjecture2_R3
