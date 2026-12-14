import FormalConjectures.ErdosProblems.«342»

/-!
# Uniqueness and Single-Witness Zero-Density Decomposition for Erdős 342 Part (iii) (`R2`)

Reduces the universal statement `Erdos342.erdos_342.parts.iii` over all `IsUlamSequence a` into:
- `H1`: Uniqueness of the Ulam sequence: any two sequences satisfying `IsUlamSequence` coincide.
- `H2`: Existence of a witness Ulam sequence whose range has upper asymptotic density `0`.
-/

namespace OMA.R_Erdos342_erdos_342_parts_iii_R2

open Erdos342

/-- Uniqueness of the Ulam sequence (`IsUlamSequence`). -/
def H1 : Prop :=
  ∀ a b : ℕ → ℕ, IsUlamSequence a → IsUlamSequence b → a = b

/-- Existence of an Ulam sequence whose range has upper density `0`. -/
def H2 : Prop :=
  ∃ a : ℕ → ℕ, IsUlamSequence a ∧ Set.upperDensity (Set.range a) = 0

theorem main : H1 → H2 → type_of% @Erdos342.erdos_342.parts.iii := by
  intro h1 h2 a ha
  rcases h2 with ⟨b, hb, hdens⟩
  have hab : a = b := h1 a b ha hb
  subst hab
  exact hdens

end OMA.R_Erdos342_erdos_342_parts_iii_R2
